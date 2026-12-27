import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s35541 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 9002857874867945439268) (lf 57349)) (node (lf 88858040197222780681601030) (lf 117657408552976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9445602264933595545760) (lf 1116998268757835840) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13208400242012120989734) (lf 1098976173398679602) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 9740061028098951421956) (lf 3244369) (lf 1098976173398310960) (lf 9740061028098951421956)) (node (lf 1351139265865924644) (lf 963883575726948376) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 59929625469003) (lf 107764958093380) (lf 59929625469003) (lf 59929625469003)) (node (lf 1990771) (lf 1098987173548294214) (lf 1990771) (lf 1990771))) (node (node (lf 12013756563) (lf 107212048302096) (lf 8117450199120411656248) (lf 12013756563)) (node (lf 64324987297813) (lf 9297978760649094119464) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241820693) (lf 909808494965243924) (lf 6241820693) (lf 6241820693)) (node (lf 17249018041) (lf 8707628889501600137224) (lf 17249018041) (lf 17249018041))) (node (node (lf 121508719730843) (lf 14362894422) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916399648939) (lf 100063074762804) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605853) (lf 1004413778718703654) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 7748515297854340235284) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597575) (lf 3309875) (lf 765703199339659302) (lf 1597575)) (node (lf 8486322024707295297670) (lf 954855485616750616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943859833552900) (lf 13825065036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2039977) (lf 1004423675531460664) (lf 2039977) (lf 2039977))) (node (node (lf 13624270987) (lf 3539291) (lf 1062952873400696880) (lf 13624270987)) (node (lf 4362477615) (lf 7822176177757792567324) (lf 4362477615) (lf 4362477615)) (node (lf 131405532717199) (lf 860285394489851912) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528306159669) (lf 1099000918181838922) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 85771907383428) (lf 837765199141748782) (lf 9002893916859104002108) (lf 85771907383428)) (node (lf 100617327796375) (lf 7822347321140702724136) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206549) (lf 860278799299035172) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298289549712696230074) (lf 8707709954294892953608) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778263) (lf 79172353589264) (lf 778263) (lf 778263)) (node (lf 4362575931) (lf 622644) (lf 4362575931) (lf 4362575931)) (node (lf 1826911) (lf 936842187357421610) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 6936723459416915230756) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11074084997) (lf 3522875) (lf 9003074048749571244070) (lf 11074084997)) (node (lf 11342766217) (lf 102258474123288) (lf 11342766217) (lf 11342766217)) (node (lf 14027382981) (lf 1135043453861691468) (lf 14027382981) (lf 14027382981)) (node (lf 1941613) (lf 1062952873400983612) (lf 1941613) (lf 1941613))) (node (node (lf 9731956871) (lf 3482023) (lf 1062963868517138480) (lf 9731956871)) (node (lf 62126769446929) (lf 9297996768450533867548) (lf 62126769446929) (lf 62126769446929)) (node (lf 14027440272) (lf 1004418174752014344) (lf 14027440272) (lf 14027440272)) (node (lf 139104933028069) (lf 1062972122370768988) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 963870385950048390) (lf 1597492) (lf 9003074065242245660740) (lf 963870385950048390)) (node (lf 66524279136297) (lf 954858784151732270) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108007568553951382) (lf 891802892548751396) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067180221) (lf 6789149498030877360148) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1826959) (lf 6715398548333900709904) (lf 1826959) (lf 1826959)) (node (lf 8389107765) (lf 16912449588) (lf 8389107765) (lf 8389107765)) (node (lf 1876163) (lf 122608834625584) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 801730896981262372) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 7231970447087142141994) (lf 13355786375)) (node (lf 1053944579064422562) (lf 1135007169977434136) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 99740291179273090748661770) (lf 1135023662652325972) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210991) (lf 1062957271447494724) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715081) (lf 3391869) (lf 9002857882564526833714) (lf 10805715081)) (node (lf 64325255864371) (lf 7822203205952626606120) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929188018558074372242) (lf 81370236190740) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130743) (lf 6789140484234552836104) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627475) (lf 105564055928896) (lf 12550627475) (lf 12550627475)) (node (lf 136901614297257) (lf 11677564974) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733439131) (lf 1098983323445657636) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056891) (lf 1098959680723877908) (lf 1056891) (lf 1056891))) (node (node (lf 1368227) (lf 102264245534736) (lf 1368227) (lf 1368227)) (node (lf 516143) (lf 136351656640566) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 1004403883919212594) (lf 7315693605) (lf 7315693605)) (node (lf 3293461) (lf 8117369123332002562084) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 90119) (lf 3211559) (lf 9002893903664964468772) (lf 90119)) (node (lf 88859811120685952352403462) (lf 138548129792016) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 9150512907644345892928) (lf 581699) (lf 581699)) (node (lf 1892519) (lf 882810542673657912) (lf 1892519) (lf 1892519))) (node (node (lf 92918464454789) (lf 3227987) (lf 909828284765110320) (lf 92918464454789)) (node (lf 91277957943850287122169870) (lf 1135023662652096536) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59929625468997) (lf 860268901815189512) (lf 59929625468997) (lf 59929625468997)) (node (lf 7718199347) (lf 1004417079669555274) (lf 7718199347) (lf 7718199347))) (node (node (lf 1220629) (lf 10939662360) (lf 8707773031077955321912) (lf 1220629)) (node (lf 31339772796967) (lf 7600923341861002149928) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327672045637) (lf 945860935041040404) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615707) (lf 882780298319101960) (lf 8389615707) (lf 8389615707))) (node (node (lf 12684861589) (lf 1597552) (lf 12684861589) (lf 12684861589)) (node (lf 138001394393259) (lf 12482723892) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718491165) (lf 1098983323579875366) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023647) (lf 9002902902068126203924) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335443) (lf 3506485) (lf 828753594659766310) (lf 1335443)) (node (lf 22542605918217) (lf 1116985074618007576) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736550504854511682) (lf 116555749425228) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742763) (lf 1098979471933562936) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537279627) (lf 3318163) (lf 945863679390810160) (lf 10537279627)) (node (lf 62125695688745) (lf 95667980976156) (lf 62125695688745) (lf 62125695688745)) (node (lf 8781650092566125297806) (lf 1004403881100640264) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528305913909) (lf 1062963868517261392) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 954848892909928580) (lf 11678277678) (lf 8707773033276978577468) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 116559507521576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364884) (lf 105014366699556) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329235005) (lf 8707854069482969071624) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319063) (lf 7084252365015470014480) (lf 1319063) (lf 1319063)) (node (lf 33539064504349) (lf 13825065012) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827035) (lf 1062954526829281322) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 8707610890496253411364) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1613957) (lf 3440961) (lf 891806189405732906) (lf 1613957)) (node (lf 12416524425) (lf 116553870114840) (lf 12416524425) (lf 12416524425)) (node (lf 14027382921) (lf 119860592590926) (lf 14027382921) (lf 14027382921)) (node (lf 8389533805) (lf 1004411581708681284) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892706443) (lf 3277173) (lf 1098993765584617520) (lf 13892706443)) (node (lf 92487031319405306755432466) (lf 10469605404) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102158438002440724053245970) (lf 1062924286098661384) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298276040563618513108) (lf 1099008066416705644) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3825410069) (lf 13087719478) (lf 8707809069770579001418) (lf 3825410069)) (node (lf 66524816023605) (lf 7822239238048180518958) (lf 66524816023605) (lf 66524816023605)) (node (lf 5839167513) (lf 1004413778584485924) (lf 5839167513) (lf 5839167513)) (node (lf 141304224653533) (lf 765693303735009300) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 4362346525) (lf 783705507516235792) (lf 4362346525) (lf 4362346525)) (node (lf 139101174472891) (lf 7600923349557583544374) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892547) (lf 114355585286192) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 891802890870849572) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355901063) (lf 3342663) (lf 8707709972986590625834) (lf 13355901063)) (node (lf 3288686629) (lf 927847081589604376) (lf 3288686629) (lf 3288686629)) (node (lf 129206509461643) (lf 138552827412566) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911055) (lf 1099000917779185732) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 3539325) (lf 8707773027779420438578) (lf 1204243)) (node (lf 29140480991253) (lf 837761893560385576) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241820755) (lf 860288693830090772) (lf 6241820755) (lf 6241820755)) (node (lf 16577781943) (lf 8117306057544056471560) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698373275) (lf 1335372) (lf 14698373275) (lf 14698373275)) (node (lf 136351858475176) (lf 8043735274921919152174) (lf 136351858475176) (lf 136351858475176)) (node (lf 120410684874907) (lf 105014500917286) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007727) (lf 7305712375291212873748) (lf 1007727) (lf 1007727))) (node (node (lf 3557105701) (lf 7896071233846752313360) (lf 3557105701) (lf 3557105701)) (node (lf 1564847) (lf 105565599039546) (lf 1564847) (lf 1564847)) (node (lf 1941733) (lf 882803389875388466) (lf 1941733) (lf 1941733)) (node (lf 3391773) (lf 7231952429390097743908) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3375405) (lf 8707773020082839044132) (lf 1106053)) (node (lf 100616656707719) (lf 85767007469592) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630403) (lf 9298113881832055013440) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 909832140437930040) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 3424599) (lf 1062950674377408560) (lf 2885804043)) (node (lf 131403384971407) (lf 917528) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523139655) (lf 738665112055087112) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662515) (lf 990902981514461258) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 878307491728326696) (lf 9002956965054864048184) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 9150449844055423057960) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330785989) (lf 990873288258060308) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980599019) (lf 1098953083654111240) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414157133615939732) (lf 1135043458626453624) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138001260109979) (lf 954868679756480564) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733455517) (lf 860285396771553322) (lf 121510733455517) (lf 121510733455517)) (node (lf 1827007) (lf 8117513229723985657876) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 936839987327270950) (lf 1409359877)) (node (lf 31339370061861) (lf 837765192095219736) (lf 31339370061861) (lf 31339370061861)) (node (lf 98531217821735768159698950) (lf 14362001484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726091) (lf 1004410481660166204) (lf 15906726091) (lf 15906726091))) (node (node (lf 9664807044) (lf 3309923) (lf 936857579513495600) (lf 9664807044)) (node (lf 4362477609) (lf 954848888547082268) (lf 4362477609) (lf 4362477609)) (node (lf 62127843434573) (lf 1004410478170505224) (lf 62127843434573) (lf 62127843434573)) (node (lf 112434676557187077582389332) (lf 990907373118521426) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838675991) (lf 1135002774548742190) (lf 8707809062073997606972) (lf 5838675991)) (node (lf 35737953558581) (lf 11275206696) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 860288694903832612) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658288700) (lf 6789140490831622602772) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269911) (lf 756683905725431824) (lf 1269911) (lf 1269911)) (node (lf 68723570860061) (lf 14227767348) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 105015708942384) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 6936741473815424745508) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3547567) (lf 6936777505910978658346) (lf 1105927)) (node (lf 7181033515) (lf 136347495333912) (lf 7181033515) (lf 7181033515)) (node (lf 1613961) (lf 1135020364117442638) (lf 1613961) (lf 1613961)) (node (lf 138554371817700) (lf 1004417079266902084) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1187857) (lf 3375481) (lf 6936804531906789441586) (lf 1187857)) (node (lf 837769598262853778) (lf 954848890426392604) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 133605092925651) (lf 860277698713649172) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135041812513980628) (lf 6789068426640514777096) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1269787) (lf 13087752250) (lf 1269787) (lf 1269787)) (node (lf 35737953443865) (lf 102266258800686) (lf 35737953443865) (lf 35737953443865)) (node (lf 189121772027928) (lf 945860936114782244) (lf 189121772027928) (lf 189121772027928)) (node (lf 139104664395965) (lf 828743699055116308) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10805813393) (lf 864770297587728400) (lf 10805813393) (lf 10805813393)) (node (lf 138551351550138) (lf 9150449851752004452406) (lf 138551351550138) (lf 138551351550138)) (node (lf 1925283) (lf 120959097602096) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 990882084149395492) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541129293831) (lf 3260747) (lf 8707800044979138199594) (lf 22541129293831)) (node (lf 7315218469) (lf 1116998268757737496) (lf 7315218469) (lf 7315218469)) (node (lf 1053955576127045770) (lf 16643981424) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856716849) (lf 936857580520210502) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5570453523) (lf 3506559) (lf 9003074055346641010738) (lf 5570453523)) (node (lf 33538930286613) (lf 11274715176) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995625029) (lf 1004406080929234964) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131065) (lf 6789149491433807593480) (lf 8121131065) (lf 8121131065))) (node (node (lf 10478020867438799962132) (lf 13825761358) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 33539064487979) (lf 136351119769646) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029609626) (lf 828753597277077542) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 909407) (lf 6936804515414115024916) (lf 909407) (lf 909407))) (node (node (lf 88255274414891845003001860) (lf 9298023783451228373008) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 96718788228421268288241712) (lf 113262180548666) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443613413) (lf 936846585403932722) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 9002839860469435924516) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 8707809048879858073636) (lf 1597573)) (node (lf 6715398561535624495238) (lf 92362466721816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11953940565911115702338) (lf 136352327729216) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1892521) (lf 1004417078461595704) (lf 1892521) (lf 1892521))) (node (node (lf 1269899) (lf 3293529) (lf 909830483788398640) (lf 1269899)) (node (lf 1071961176664260750) (lf 138546787516440) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912858300559) (lf 1004393985495842824) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846315699) (lf 1062960569982378058) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980840616371454885892) (lf 13087604776) (lf 7453367414664683094076) (lf 83418980840616371454885892)) (node (lf 135802102669491) (lf 11274911784) (lf 135802102669491) (lf 135802102669491)) (node (lf 117112149942421) (lf 1062972117538930708) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315707) (lf 7674674271766769500168) (lf 16846315707) (lf 16846315707))) (node (node (lf 778273) (lf 837748699420622864) (lf 778273) (lf 778273)) (node (lf 9224227824150619963546) (lf 1116998268757737524) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510666338460) (lf 882798991828877354) (lf 121510666338460) (lf 121510666338460)) (node (lf 8658067521) (lf 9003074038853966594068) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 8707664934791293583398) (lf 4630683653)) (node (lf 10920724719606218145800) (lf 95665028186136) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 15503909063) (lf 917580) (lf 15503909063) (lf 15503909063)) (node (lf 16846250187) (lf 1004417078730031164) (lf 16846250187) (lf 16846250187))) (node (node (lf 1171471) (lf 3375473) (lf 1062960569982206000) (lf 1171471)) (node (lf 7583834161) (lf 7084387479601361141788) (lf 7583834161) (lf 7583834161)) (node (lf 1513271052884099148) (lf 909801897895477256) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 112434676557187076642734132) (lf 1098993770618060882) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14429642899) (lf 116559171977268) (lf 8117504248913009967172) (lf 14429642899)) (node (lf 35737953558569) (lf 1134999473396514856) (lf 35737953558569) (lf 35737953558569)) (node (lf 118211661586583) (lf 882810541331480612) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245805) (lf 7674584206371291693076) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1237135) (lf 92368640737296) (lf 1237135) (lf 1237135)) (node (lf 4362575901) (lf 14362001460) (lf 4362575901) (lf 4362575901)) (node (lf 106994141370981130044981282) (lf 107758515421232) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 7674611236765148987428) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 7231952432688632627242) (lf 4765048839)) (node (lf 129205167055019) (lf 954863182198259736) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033081294923) (lf 14227996756) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 990899682979577924) (lf 1957999) (lf 1957999))) (node (node (lf 10035389090458612408334) (lf 3506553) (lf 7231970451485188653106) (lf 10035389090458612408334)) (node (lf 8929061901273685835922) (lf 136349911810076) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605361377491) (lf 1004393986301149204) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 6125057697579801018376) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361555) (lf 954870336271843392) (lf 10537361555) (lf 10537361555)) (node (lf 94298575369917379513745432) (lf 105564793733166) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 51133398278219) (lf 1004423674189283364) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345000124) (lf 936830091722620948) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 319523) (lf 7084369458605781860368) (lf 319523) (lf 319523)) (node (lf 138551351550108) (lf 113261912113206) (lf 138551351550108) (lf 138551351550108)) (node (lf 8929278100447367282850) (lf 129749620613168) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522835) (lf 6936777502612443775012) (lf 3522835) (lf 3522835)))) (node (node (node (lf 9739988966106397196292) (lf 3408207) (lf 846774590507466800) (lf 9739988966106397196292)) (node (lf 7315365937) (lf 622616) (lf 7315365937) (lf 7315365937)) (node (lf 51132727140427) (lf 122604673818632) (lf 51132727140427) (lf 51132727140427)) (node (lf 13577312605488510795824) (lf 990900782491205702) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013707411) (lf 878307490117713936) (lf 8707709980683172020280) (lf 12013707411)) (node (lf 64325255864341) (lf 819747496258879528) (lf 64325255864341) (lf 64325255864341)) (node (lf 46734814781461) (lf 891817739512496148) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130745) (lf 8707610875103090622472) (lf 16712130745) (lf 16712130745))) (node (node (lf 10478164998020239958036) (lf 14228676692) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 94902964506261946789871642) (lf 837769590141796404) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718605909) (lf 882796792805621798) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105583) (lf 7674692292762348781588) (lf 2105583) (lf 2105583))) (node (node (lf 30239724216359) (lf 113259361976336) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115557171361) (lf 12483166266) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443547813) (lf 1004423675128807474) (lf 16443547813) (lf 16443547813)) (node (lf 3490079) (lf 7674692301558441803812) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90117) (lf 3309861) (lf 7453367401470543560740) (lf 90117)) (node (lf 88859811120685952419553314) (lf 119856431841296) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1153027620231151776) (lf 1135012667535753280) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1958119) (lf 1099000916571226162) (lf 1958119) (lf 1958119))) (node (node (lf 92918464454791) (lf 3342673) (lf 846777889042399280) (lf 92918464454791)) (node (lf 1433647) (lf 13825064984) (lf 1433647) (lf 1433647)) (node (lf 51132727140421) (lf 122608834625599) (lf 51132727140421) (lf 51132727140421)) (node (lf 7852679251) (lf 1098987168514957382) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161240211) (lf 95668450738200) (lf 8707746009480191049784) (lf 14161240211)) (node (lf 93089501971846011145191444) (lf 102265856147496) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7852433477) (lf 1004413777510744084) (lf 7852433477) (lf 7852433477)) (node (lf 1153058410315284664) (lf 801715503818473480) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805813397) (lf 14631067738) (lf 10805813397) (lf 10805813397)) (node (lf 103916399648923) (lf 1116992771199516724) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718556749) (lf 1004418176765280294) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056415) (lf 8117450179329202356244) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1204363) (lf 3375413) (lf 6936741474914936373286) (lf 1204363)) (node (lf 1384489) (lf 963862685005709336) (lf 1384489) (lf 1384489)) (node (lf 14295801989) (lf 963886874261880908) (lf 14295801989) (lf 14295801989)) (node (lf 136354878750888) (lf 1062954527768805432) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 11476885643) (lf 3178845) (lf 1098981670956531760) (lf 11476885643)) (node (lf 3288719377) (lf 92369446043676) (lf 3288719377) (lf 3288719377)) (node (lf 131405532684431) (lf 1004400582565707784) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727329415221) (lf 945870277333106768) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 954848892909928580) (lf 864786796906020910) (lf 8707755018878469062716) (lf 954848892909928580)) (node (lf 135801968418983) (lf 113260972589096) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 1004393987374891044) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072701) (lf 7674728314962298044424) (lf 2072701) (lf 2072701))) (node (node (lf 778255) (lf 1116971880478343184) (lf 778255) (lf 778255)) (node (lf 35738222026781) (lf 7516815412) (lf 35738222026781) (lf 35738222026781)) (node (lf 778331) (lf 945849386612178986) (lf 778331) (lf 778331)) (node (lf 17249050817) (lf 7231871364596804927524) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 828755793683021866) (lf 13221568645)) (node (lf 101716168319113) (lf 105557411659800) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630405) (lf 116562057658446) (lf 1630405) (lf 1630405)) (node (lf 7584194667) (lf 1062972120223285308) (lf 7584194667) (lf 7584194667))) (node (node (lf 11745239183) (lf 3506545) (lf 1098992666072973360) (lf 11745239183)) (node (lf 1466419) (lf 864776895462899740) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 990896930509520904) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 1098999263142862940) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1677910025) (lf 138551552344116) (lf 8707773038774536716358) (lf 1677910025)) (node (lf 66524279136281) (lf 11677368366) (lf 66524279136281) (lf 66524279136281)) (node (lf 1108007568553853078) (lf 1004411579561197604) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224719085) (lf 7231871355800711905300) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8191210140627507527822) (lf 6862972500923845558288) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 68723570810909) (lf 138546787516468) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876131) (lf 111063492804656) (lf 1876131) (lf 1876131)) (node (lf 3391755) (lf 828752495148138532) (lf 3391755) (lf 3391755)))) (node (node (node (lf 11208351879) (lf 3227975) (lf 7305757423382114566186) (lf 11208351879)) (node (lf 1053937981793255562) (lf 12482723864) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 99740291233317385788735498) (lf 119861129461846) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 1062972120760156228) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940553) (lf 3416479) (lf 8707746006181656166450) (lf 14026940553)) (node (lf 33538661834789) (lf 95668786282536) (lf 33538661834789) (lf 33538661834789)) (node (lf 8929206032956583854226) (lf 122605479002132) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880279) (lf 6936714436824497684488) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111123) (lf 107215269527616) (lf 14698111123) (lf 14698111123)) (node (lf 136902151184553) (lf 95665028431918) (lf 136902151184553) (lf 136902151184553)) (node (lf 138003542139083) (lf 1098968476817285156) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056879) (lf 6789203541226405904404) (lf 1056879) (lf 1056879))) (node (node (lf 1400995) (lf 837748703044780048) (lf 1400995) (lf 1400995)) (node (lf 1581247) (lf 1116992771199991862) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 860290894866645042) (lf 7852564549) (lf 7852564549)) (node (lf 3326229) (lf 8707664933691781955620) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155655) (lf 3309863) (lf 8707755005684329529380) (lf 155655)) (node (lf 100617059377319) (lf 1116971880479064080) (lf 100617059377319) (lf 100617059377319)) (node (lf 614467) (lf 116561118134336) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 1004410481391730744) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731907717) (lf 3277139) (lf 936849882931986480) (lf 9731907717)) (node (lf 91277957943850287122137102) (lf 14362001432) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12249124504285802504266) (lf 666607518017028104) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16577896691) (lf 945866985240674378) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004497941) (lf 783715955829489692) (lf 8707800052675719594040) (lf 29139004497941)) (node (lf 30239992635415) (lf 8043645199630836695080) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995510293) (lf 945837291984273428) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615675) (lf 936823494652854280) (lf 8389615675) (lf 8389615675))) (node (node (lf 14832345237) (lf 16644333688) (lf 14832345237) (lf 14832345237)) (node (lf 138001394393243) (lf 102262098051124) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492372788973043788) (lf 1098969576328912934) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2023615) (lf 8117477200926966628372) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597587) (lf 3359031) (lf 846767993437683750) (lf 1597587)) (node (lf 31339370061863) (lf 1134999473395925016) (lf 31339370061863) (lf 31339370061863)) (node (lf 12027664488512300269574) (lf 1117009263874179148) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7181262891) (lf 1099000916973879352) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537279621) (lf 3514795) (lf 990899676335603760) (lf 10537279621)) (node (lf 35737416622097) (lf 783712104586002460) (lf 35737416622097) (lf 35737416622097)) (node (lf 8781650092566125265038) (lf 1004406080123928584) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329300565) (lf 1062972121565462608) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 116558702747780) (lf 13087653934) (lf 8117504244514963456060) (lf 116558702747780)) (node (lf 9076653869361651826838) (lf 954855487496159272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 90166329212964) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68726792364093) (lf 6272631656766815633428) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319055) (lf 85771570872336) (lf 1319055) (lf 1319055)) (node (lf 68723570860085) (lf 113257214492724) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827031) (lf 1062942977796333610) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 765702099828031524) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3473729) (lf 936842186350526506) (lf 11074183301)) (node (lf 828755251310133384) (lf 117653515960344) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1630345) (lf 13825343566) (lf 1630345) (lf 1630345)) (node (lf 7584194637) (lf 909834883244310596) (lf 7584194637) (lf 7584194637))) (node (node (lf 11745222791) (lf 3309941) (lf 1062970465587003440) (lf 11745222791)) (node (lf 102816619585683) (lf 85769423781916) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438020455122562727954) (lf 1098983321566609416) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863588) (lf 6051198663690790535176) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 2214797321) (lf 864793393975787578) (lf 8707854105766852788298) (lf 2214797321)) (node (lf 31339638497305) (lf 100067235512366) (lf 31339638497305) (lf 31339638497305)) (node (lf 8120885273) (lf 936853736860024868) (lf 8120885273) (lf 8120885273)) (node (lf 141304224653501) (lf 6789167512429386874900) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2214797329) (lf 9150368766067990708240) (lf 2214797329) (lf 2214797329)) (node (lf 139100906021021) (lf 7822284278442500816950) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892515) (lf 122609505796144) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 909817289648767012) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13356032135) (lf 3162443) (lf 9002857878166480322602) (lf 13356032135)) (node (lf 4094042155) (lf 963875879145439256) (lf 4094042155) (lf 4094042155)) (node (lf 129207314768011) (lf 14630649946) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911023) (lf 909835989198389318) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422724115) (lf 3359103) (lf 9002947954557074407474) (lf 3422724115)) (node (lf 64324987412517) (lf 864783491727261736) (lf 64324987412517) (lf 64324987412517)) (node (lf 5704933445) (lf 828743701672427540) (lf 5704933445) (lf 5704933445)) (node (lf 16577650871) (lf 8707601867903835865096) (lf 16577650871) (lf 16577650871))) (node (node (lf 8043618171440365453450) (lf 1597516) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1116998273120780456) (lf 116559910174766) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9224371956933029675210) (lf 860285396503117862) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007711) (lf 7674647256766074994708) (lf 1007711) (lf 1007711))) (node (node (lf 6778331173) (lf 105562780467216) (lf 6778331173) (lf 6778331173)) (node (lf 1581121) (lf 9298023806540972556346) (lf 1581121) (lf 1581121)) (node (lf 2007269) (lf 1004410480989077554) (lf 2007269) (lf 2007269)) (node (lf 3440925) (lf 7453313358275015016484) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 8117504231320823922724) (lf 1138821)) (node (lf 100617059360903) (lf 10469212184) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 117660629778496) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 909828286174543928) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033517067) (lf 3178841) (lf 1098979471933243440) (lf 5033517067)) (node (lf 131403384938639) (lf 16643981336) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465358) (lf 1004392885984198664) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880275) (lf 990902975072010314) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980732527781374738436) (lf 11274616867) (lf 8707854095871248138296) (lf 83418980732527781374738436)) (node (lf 93696104730989123407757334) (lf 9298023796645367906344) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206611) (lf 1004423673115541524) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980599003) (lf 6789203534629336137736) (lf 16980599003) (lf 16980599003))) (node (node (lf 270363) (lf 783705503086870544) (lf 270363) (lf 270363)) (node (lf 7010609527555859234970) (lf 963875879145439284) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766813) (lf 1004400584847409194) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 9002956945263654748180) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483101701) (lf 3522871) (lf 990883183661023270) (lf 2483101701)) (node (lf 26940786647049) (lf 864786790262095896) (lf 26940786647049) (lf 26940786647049)) (node (lf 14430101703) (lf 1117010363385823308) (lf 14430101703) (lf 14430101703)) (node (lf 15906726059) (lf 891816086688284732) (lf 15906726059) (lf 15906726059))) (node (node (lf 10470162570) (lf 3506535) (lf 1062958370958917680) (lf 10470162570)) (node (lf 3288670225) (lf 10469408796) (lf 3288670225) (lf 3288670225)) (node (lf 44535523155985) (lf 891787499385962504) (lf 44535523155985) (lf 44535523155985)) (node (lf 112434676557187077582258228) (lf 1004423677276291154) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 3691175955) (lf 102265520603188) (lf 8707854098070271393852) (lf 3691175955)) (node (lf 31339772813353) (lf 136350717116456) (lf 31339772813353) (lf 31339772813353)) (node (lf 5839151175) (lf 1004403882979688484) (lf 5839151175) (lf 5839151175)) (node (lf 114852675792889672121417788) (lf 6936714443421567451156) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269903) (lf 6862945479326081286160) (lf 1269903) (lf 1269903)) (node (lf 4362575925) (lf 116555749425204) (lf 4362575925) (lf 4362575925)) (node (lf 827427) (lf 105015977410608) (lf 827427) (lf 827427)) (node (lf 3326211) (lf 7231889378995314442276) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 7674647268860702900266) (lf 2617319431)) (node (lf 3959775243) (lf 138546787024920) (lf 3959775243) (lf 3959775243)) (node (lf 1712265) (lf 8043744303011894837332) (lf 1712265) (lf 1712265)) (node (lf 15906717924) (lf 945863686705791044) (lf 15906717924) (lf 15906717924))) (node (node (lf 26939175854089) (lf 3408249) (lf 7674674294856513683506) (lf 26939175854089)) (node (lf 1089973376620322978) (lf 117658213859356) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 118211795902611) (lf 738671709124853780) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982748884) (lf 8117233999950018412552) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 3959660571) (lf 105564055633984) (lf 3959660571) (lf 3959660571)) (node (lf 66524816023593) (lf 837765195719196718) (lf 66524816023593) (lf 66524816023593)) (node (lf 1549304248285167640) (lf 945846088077295652) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 139104127525053) (lf 846758097833033748) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12953329821) (lf 954842291477315600) (lf 12953329821) (lf 12953329821)) (node (lf 1135012671898730652) (lf 9298023804341949300790) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990851) (lf 120952655151152) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 1062939679261065252) (lf 3522833) (lf 3522833)))) (node (node (node (lf 22541666164741) (lf 3375437) (lf 8707854088174666743850) (lf 22541666164741)) (node (lf 7315365931) (lf 1135012667535654936) (lf 7315365931) (lf 7315365931)) (node (lf 1053962173196812426) (lf 16912449648) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722499121) (lf 1004417079401119814) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 82814444134824463330082835) (lf 3539327) (lf 7231970454783723536440) (lf 82814444134824463330082835)) (node (lf 64325524332597) (lf 92366493351976) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327672045651) (lf 882810540257738772) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259515448) (lf 7231871349203642138632) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85837127663781805736280084) (lf 13826023502) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 32439015923739) (lf 138550143057966) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956382669815962) (lf 1004403883113906214) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 8117396136133673811988) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1026913085091496068) (lf 9664299024) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 96718788228421268288241696) (lf 8043735281518988918842) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676933) (lf 1004417078058942514) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 7231970443788607258660) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3440943) (lf 8707854084876131860516) (lf 1138823)) (node (lf 8486322024707362447522) (lf 819747494782369816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11953868503918561476612) (lf 138551351017536) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 2040037) (lf 945860937456959544) (lf 2040037) (lf 2040037))) (node (node (lf 1400971) (lf 3391835) (lf 936852081955274800) (lf 1400971)) (node (lf 1071961176664227982) (lf 756690502795198492) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912858267791) (lf 105012487651336) (lf 114912858267791) (lf 114912858267791)) (node (lf 16309182643) (lf 1062972121162809418) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840616371656237060) (lf 107213658914856) (lf 7674728343549600366652) (lf 83418980840616371656237060)) (node (lf 101717107859607) (lf 92366493548584) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319253) (lf 1098983322371915796) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846250203) (lf 8707691939896383438856) (lf 16846250203) (lf 16846250203))) (node (node (lf 221207) (lf 864770297587499024) (lf 221207) (lf 221207)) (node (lf 9224227823600260169882) (lf 1135012667535654964) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135028616763703452) (lf 1004410480452206634) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658034801) (lf 6272640672762163413028) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 7674674288259443916838) (lf 4630814725)) (node (lf 101716168335525) (lf 1116988373152940056) (lf 101716168335525) (lf 101716168335525)) (node (lf 14430036103) (lf 16643981388) (lf 14430036103) (lf 14430036103)) (node (lf 16846250155) (lf 1004418178241675324) (lf 16846250155) (lf 16846250155))) (node (node (lf 3154255887) (lf 3408241) (lf 1098989367538040880) (lf 3154255887)) (node (lf 7583703057) (lf 837755297698627612) (lf 7583703057) (lf 7583703057)) (node (lf 1513254010252525584) (lf 1004413776705437704) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 139104933028083) (lf 1098993765584724050) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159239) (lf 116561319460916) (lf 8117513256112264724548) (lf 12282159239)) (node (lf 35737953558553) (lf 819750793317351470) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164759) (lf 882795693293994020) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067245789) (lf 8707601874500905631764) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1564823) (lf 756683909751963664) (lf 1564823) (lf 1564823)) (node (lf 8389140541) (lf 14630469684) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 122608700391472) (lf 1892581) (lf 1892581)) (node (lf 3227913) (lf 8117333094534983532580) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 7453313361573549899818) (lf 9597689991)) (node (lf 129204361715851) (lf 12214255640) (lf 129204361715851) (lf 129204361715851)) (node (lf 50032947060747) (lf 136353669906516) (lf 50032947060747) (lf 50032947060747)) (node (lf 7584211051) (lf 990899676537126980) (lf 7584211051) (lf 7584211051))) (node (node (lf 82209907429036952849072136) (lf 3187075) (lf 7674692309255023198258) (lf 82209907429036952849072136)) (node (lf 33538930286643) (lf 138548935098396) (lf 33538930286643) (lf 33538930286643)) (node (lf 120410953375891) (lf 860280997248581652) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130803) (lf 6272631650169745866760) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537361547) (lf 981891934036115520) (lf 10537361547) (lf 10537361547)) (node (lf 94300641405253634983526424) (lf 864786793483468846) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 104576584825608357357961242) (lf 1062954526426628132) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513899808129212) (lf 945837291111579668) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 352291) (lf 100065222246416) (lf 352291) (lf 352291)) (node (lf 532543) (lf 9150539923744552026166) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 134153237332016) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 7231925407792333471780) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740061023700435124228) (lf 3490127) (lf 882803388063301680) (lf 9740061023700435124228)) (node (lf 7315365925) (lf 7516815384) (lf 7315365925) (lf 7315365925)) (node (lf 59928820162635) (lf 105013293342740) (lf 59928820162635) (lf 59928820162635)) (node (lf 111225898279995991998988336) (lf 990900776048754758) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14161191059) (lf 10939924496) (lf 9002857885863061717048) (lf 14161191059)) (node (lf 33538661720085) (lf 100066832859176) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135158293) (lf 891794096455729172) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249018101) (lf 765686706665242632) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537361557) (lf 1117009268907638868) (lf 10537361557) (lf 10537361557)) (node (lf 94905178124558541550665770) (lf 864791188308672564) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398294557) (lf 1004410480183771174) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105567) (lf 8707709960891962720276) (lf 2105567) (lf 2105567))) (node (node (lf 30239321546759) (lf 116557896908816) (lf 30239321546759) (lf 30239321546759)) (node (lf 141300197728441) (lf 136351925076026) (lf 141300197728441) (lf 141300197728441)) (node (lf 15369543845) (lf 1062954527366152242) (lf 15369543845) (lf 15369543845)) (node (lf 3522847) (lf 7748479277853414228004) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 8117450188125295378468) (lf 155653)) (node (lf 88859811084653856798556166) (lf 9664593936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1153027620231119008) (lf 113262583201856) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2023655) (lf 860290895269298232) (lf 2023655) (lf 2023655))) (node (node (lf 9731907719) (lf 3162451) (lf 882806686598234160) (lf 9731907719)) (node (lf 26941189349415) (lf 14227767320) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162629) (lf 129755190755423) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852679219) (lf 1099000917913403462) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161436819) (lf 1335320) (lf 9002893914660080746552) (lf 14161436819)) (node (lf 93091568025198314593337364) (lf 837761897184313384) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704818709) (lf 936830092729516052) (lf 5704818709) (lf 5704818709)) (node (lf 2056315) (lf 828737101985349640) (lf 2056315) (lf 2056315))) (node (node (lf 12684894365) (lf 14631329882) (lf 12684894365) (lf 12684894365)) (node (lf 138001394393267) (lf 864793387331960884) (lf 138001394393267) (lf 138001394393267)) (node (lf 51132995575837) (lf 990883183862710310) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056383) (lf 8707745989688981749780) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1335435) (lf 3391797) (lf 8707628905994274553894) (lf 1335435)) (node (lf 26940786663461) (lf 11274616856) (lf 26940786663461) (lf 26940786663461)) (node (lf 1026937276495052932) (lf 981901273039798348) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 1062972119954849848) (lf 1925227) (lf 1925227))) (node (node (lf 13624369291) (lf 3244381) (lf 909834881834975280) (lf 13624369291)) (node (lf 7583703087) (lf 9297915703657241051164) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297862) (lf 860288693024784392) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727597867093) (lf 1004418179583852624) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 116558702747794) (lf 95668450983982) (lf 7674755365147364638780) (lf 116558702747794)) (node (lf 7010591510958326464662) (lf 927833889731887144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364932) (lf 860280998322323492) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329366109) (lf 7674755336560062316552) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86441664369572614215221262) (lf 6198808649475800924176) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723839311931) (lf 138546787221556) (lf 68723839311931) (lf 68723839311931)) (node (lf 778327) (lf 1004418177033715754) (lf 778327) (lf 778327)) (node (lf 17249018049) (lf 7674593222366639472676) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1220741) (lf 3375425) (lf 846770192460939306) (lf 1220741)) (node (lf 12416524453) (lf 5100699672) (lf 12416524453) (lf 12416524453)) (node (lf 13356277897) (lf 117661569302606) (lf 13356277897) (lf 13356277897)) (node (lf 7584194661) (lf 1099000917242314812) (lf 7584194661) (lf 7584194661))) (node (node (lf 13892722831) (lf 3539313) (lf 990907372917112880) (lf 13892722831)) (node (lf 32439284441139) (lf 105563585773596) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020456222141603906) (lf 990866691188293640) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905641205973) (lf 1099000919389798492) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 31337759285257) (lf 878307492667850806) (lf 9003074066341757288518) (lf 31337759285257)) (node (lf 35737953542185) (lf 95665028235310) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798001593970114710) (lf 909832139095752740) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719069) (lf 8117315071340380995604) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 2214830105) (lf 7084333429808762830864) (lf 2214830105) (lf 2214830105)) (node (lf 8389107741) (lf 7822257256844736544822) (lf 8389107741) (lf 8389107741)) (node (lf 1925351) (lf 122609103093808) (lf 1925351) (lf 1925351)) (node (lf 3440907) (lf 846766893926055972) (lf 3440907) (lf 3440907)))) (node (node (node (lf 13355835527) (lf 3260743) (lf 7453331375972059414570) (lf 13355835527)) (node (lf 1053944578863022218) (lf 102262098051096) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 129207314800843) (lf 14362214486) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 1098986074036666436) (lf 16040943823) (lf 16040943823))) (node (node (lf 14027071633) (lf 3441021) (lf 9002893911361545863218) (lf 14027071633)) (node (lf 33538661834773) (lf 783718701655769128) (lf 33538661834773) (lf 33538661834773)) (node (lf 8929206034056095482002) (lf 860285395295158292) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 7231862342004387381256) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627467) (lf 1116999922857476160) (lf 12550627467) (lf 12550627467)) (node (lf 105565532897448) (lf 113261375242286) (lf 105565532897448) (lf 105565532897448)) (node (lf 121510733373595) (lf 1099000915631702052) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056863) (lf 6936777493816350752788) (lf 1056863) (lf 1056863))) (node (node (lf 1466531) (lf 864770298393133072) (lf 1466531) (lf 1466531)) (node (lf 1564859) (lf 864793388137316410) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 1004406082942500914) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 9002812838871671652388) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155659) (lf 3326247) (lf 9002902910864219226148) (lf 155659)) (node (lf 96218610196615) (lf 1134986279256981520) (lf 96218610196615) (lf 96218610196615)) (node (lf 680003) (lf 954868681635692608) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 891817741928415288) (lf 16040911015) (lf 16040911015))) (node (node (lf 11342585993) (lf 3293523) (lf 945857082320945200) (lf 11342585993)) (node (lf 96218744414351) (lf 1117010363385823256) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124504285601153092) (lf 1004384089891045384) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16846332147) (lf 945866978798223434) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190542357) (lf 783718705078321192) (lf 9002947957855609290808) (lf 46731190542357)) (node (lf 65424633258023) (lf 105564391079976) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327672045589) (lf 1004418175557320724) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255135803) (lf 990866690986606600) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730837) (lf 16644595832) (lf 121508719730837) (lf 121508719730837)) (node (lf 102816351084699) (lf 1135009369000722484) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839492372788973043740) (lf 1099000915765919782) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1958111) (lf 8707773011286746021908) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 882796790993518630) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 95661001654296) (lf 26940786663433) (lf 26940786663433)) (node (lf 12027736546106338197510) (lf 1135023662652096588) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040960235) (lf 882810542942093372) (lf 16040960235) (lf 16040960235))) (node (node (lf 85771571773572) (lf 3162467) (lf 1062957271447273520) (lf 85771571773572)) (node (lf 62126769446959) (lf 837755296490618908) (lf 62126769446959) (lf 62126769446959)) (node (lf 8781650092016033906830) (lf 882810539452432392) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329300533) (lf 1099000918584492112) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1237015) (lf 95668451278894) (lf 8707800054874742849596) (lf 1237015)) (node (lf 9076653868811560468630) (lf 117659019165736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 860285396368900132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852675792889672658419804) (lf 738671705970737172) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564833) (lf 702640714223419408) (lf 1564833) (lf 1564833)) (node (lf 4094124061) (lf 963886874261880884) (lf 4094124061) (lf 4094124061)) (node (lf 1827023) (lf 105015306240048) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 6567806592340562624548) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 990885382684278826) (lf 13221666949)) (node (lf 1400875) (lf 426008) (lf 1400875) (lf 1400875)) (node (lf 1712325) (lf 136353267253326) (lf 1712325) (lf 1712325)) (node (lf 8389501005) (lf 1004413780731969604) (lf 8389501005) (lf 8389501005))) (node (node (lf 13892706439) (lf 3342709) (lf 1098999263142838320) (lf 13892706439)) (node (lf 133603213631667) (lf 113260167282716) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438020456222074355730) (lf 1098953083654496264) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982863572) (lf 666607514862911496) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 3825410057) (lf 878307492936286266) (lf 8707854109065387671632) (lf 3825410057)) (node (lf 66524279119913) (lf 819750797209681966) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120868889) (lf 936838888822538276) (lf 8120868889) (lf 8120868889)) (node (lf 139104664527069) (lf 8707628896098669903892) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4362346521) (lf 9297942718657935556624) (lf 4362346521) (lf 4362346521)) (node (lf 139101174472861) (lf 105565330604086) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990891) (lf 115461539381296) (lf 1990891) (lf 1990891)) (node (lf 3440913) (lf 936838887815643172) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7305658333200028598407) (lf 3195211) (lf 8707746001783609655338) (lf 7305658333200028598407)) (node (lf 7315267627) (lf 12885426200) (lf 7315267627) (lf 7315267627)) (node (lf 1053962173398212802) (lf 136354072559706) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040714415) (lf 909835982755938374) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570207763) (lf 3383707) (lf 8707854092572713254962) (lf 5570207763)) (node (lf 64324987412501) (lf 92364077432872) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852433491) (lf 1004403881905946644) (lf 7852433491) (lf 7852433491)) (node (lf 9150697582724241866934) (lf 9002749773083725561864) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1286173) (lf 10939662412) (lf 1286173) (lf 1286173)) (node (lf 136352328261800) (lf 117659421818926) (lf 136352328261800) (lf 136352328261800)) (node (lf 8191345281055680184474) (lf 1004400584578973734) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974959) (lf 8707664924895688933396) (lf 974959) (lf 974959))) (node (node (lf 55528894308389) (lf 864770300809052176) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738222010417) (lf 954865381221695546) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876165) (lf 1004411580500721714) (lf 1876165) (lf 1876165)) (node (lf 3473693) (lf 7674674287159932289060) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 8707800041680603316260) (lf 1204357)) (node (lf 127005875364007) (lf 85769423388696) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 119859653066816) (lf 1728707) (lf 1728707)) (node (lf 2040039) (lf 1004413779926663224) (lf 2040039) (lf 2040039))) (node (node (lf 9814001136677396004875) (lf 3211609) (lf 882808885621522480) (lf 9814001136677396004875)) (node (lf 855780147877691534) (lf 16912449560) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912858300615) (lf 860278797419986952) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880243) (lf 1004423676739420234) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840616371656237074) (lf 11275624488) (lf 9003002001051137835064) (lf 83418980840616371656237074)) (node (lf 101717107957927) (lf 927833887450169384) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330785941) (lf 1062954525352886292) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980598971) (lf 8707664918298619166728) (lf 16980598971) (lf 16980598971))) (node (node (lf 270359) (lf 79168327057424) (lf 270359) (lf 270359)) (node (lf 9224227824150620029098) (lf 12885426228) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053717661) (lf 860288695306485802) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067577) (lf 8707854076080038838292) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630585349) (lf 3277113) (lf 1062940778772693030) (lf 4630585349)) (node (lf 31338833158153) (lf 927837185984806936) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503843527) (lf 14630469708) (lf 15503843527) (lf 15503843527)) (node (lf 16040943819) (lf 1004411581171810364) (lf 16040943819) (lf 16040943819))) (node (node (lf 10470113412) (lf 3539303) (lf 936859778536783920) (lf 10470113412)) (node (lf 7583703081) (lf 85769423585308) (lf 7583703081) (lf 7583703081)) (node (lf 62127843434513) (lf 1004411577682149384) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434528969722038816768052) (lf 1062964968028889170) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5838921751) (lf 105564055535668) (lf 9003002003250161090620) (lf 5838921751)) (node (lf 31339772813337) (lf 138549740404776) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038389123694614) (lf 860290893927120932) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 114852565098911132447113276) (lf 7231862348601457147924) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1564827) (lf 7084306408210998558736) (lf 1564827) (lf 1564827)) (node (lf 35738221977629) (lf 1135023662652096564) (lf 35738221977629) (lf 35738221977629)) (node (lf 942183) (lf 122608163455024) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 7305676355290286866468) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 8707664936990316838954) (lf 4764803079)) (node (lf 7181131819) (lf 864791188308672536) (lf 7181131819) (lf 7181131819)) (node (lf 114362498449544) (lf 117661971955796) (lf 114362498449544) (lf 114362498449544)) (node (lf 16913375466) (lf 945863680263340100) (lf 16913375466) (lf 16913375466))) (node (node (lf 44533509398537) (lf 3424633) (lf 8707691962986127622194) (lf 44533509398537)) (node (lf 1089971177395601554) (lf 119857237147676) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 133605361361107) (lf 1004392886789505044) (lf 133605361361107) (lf 133605361361107)) (node (lf 2023543) (lf 8707529810309797806088) (lf 2023543) (lf 2023543))) (node (node (lf 6107144219) (lf 107215269232704) (lf 6107144219) (lf 6107144219)) (node (lf 66524816023577) (lf 864786791067549742) (lf 66524816023577) (lf 66524816023577)) (node (lf 189124053729304) (lf 1004418176631062564) (lf 189124053729304) (lf 189124053729304)) (node (lf 9445872513900345131228) (lf 882786895388868628) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12953329809) (lf 9664102416) (lf 12953329809) (lf 12953329809)) (node (lf 1135012671898730652) (lf 12214435894) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990819) (lf 122610311200816) (lf 1990819) (lf 1990819)) (node (lf 3424531) (lf 1098968476816900132) (lf 3424531) (lf 3424531)))) (node (node (node (lf 22541666230281) (lf 3457357) (lf 9003074050948594499626) (lf 22541666230281)) (node (lf 4094042149) (lf 116553870311448) (lf 4094042149) (lf 4094042149)) (node (lf 8634058124478159274122) (lf 138555109113976) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242064) (lf 945864779774967878) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10134659219) (lf 783715955024183312) (lf 7453331383668640809016) (lf 10134659219)) (node (lf 31339638464533) (lf 1134999473396023336) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995624981) (lf 882786897200971796) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130805) (lf 7674593206973476683784) (lf 16712130805) (lf 16712130805))) (node (node (lf 10478164998020239958042) (lf 981901280086278228) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 67623924949035) (lf 1116988373153480750) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810525) (lf 1004406082137194534) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 8707691946493453205524) (lf 2105595) (lf 2105595))) (node (node (lf 125355399856260) (lf 79172354015248) (lf 125355399856260) (lf 125355399856260)) (node (lf 96718788228421268288176160) (lf 116560715481146) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15906676901) (lf 1004418177570586674) (lf 15906676901) (lf 15906676901)) (node (lf 3440927) (lf 7305757420083579682852) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3162419) (lf 9003001990056021557284) (lf 1204359)) (node (lf 8486285992611741450374) (lf 864783491727163416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940561512599404548) (lf 1116998268758130752) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16711983273) (lf 1004418177973239864) (lf 16711983273) (lf 16711983273))) (node (node (lf 1663115) (lf 3440987) (lf 945859281344233520) (lf 1663115)) (node (lf 8781505959233624260750) (lf 7084306414808068325404) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532717255) (lf 74773166424072) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224480056519836713138) (lf 1098989372571549770) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670547) (lf 95668450787374) (lf 8117450201319434911804) (lf 117108525670547)) (node (lf 135802102669479) (lf 1116985074618302504) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206597) (lf 1098959680724262932) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846250171) (lf 9002839845076273135624) (lf 16846250171) (lf 16846250171))) (node (node (lf 221199) (lf 927820693310210064) (lf 221199) (lf 221199)) (node (lf 1548349) (lf 116553870311476) (lf 1548349) (lf 1548349)) (node (lf 138553297944732) (lf 891806191083634730) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034753) (lf 747687701318516772) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1122437) (lf 3440955) (lf 8707709970787567370278) (lf 1122437)) (node (lf 11342766245) (lf 1135002771930857496) (lf 11342766245) (lf 11342766245)) (node (lf 127008023109831) (lf 16912449612) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 990895278490615868) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301985295) (lf 3441009) (lf 945870276460675120) (lf 5301985295)) (node (lf 62126769446953) (lf 102265050841116) (lf 62126769446953) (lf 62126769446953)) (node (lf 12396716465226540220432) (lf 936823495659749384) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 136905641320661) (lf 1099000918718709842) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14429642887) (lf 1335348) (lf 9002956971651933814852) (lf 14429642887)) (node (lf 66524816023607) (lf 837765192095268910) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108007568553951430) (lf 1004410480049553444) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067245757) (lf 9002749779680795328532) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1826967) (lf 9297915697060171284496) (lf 1826967) (lf 1826967)) (node (lf 68723839311901) (lf 917556) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 108864469516336) (lf 1925349) (lf 1925349)) (node (lf 3260681) (lf 8707628904894762926116) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 8117396148228301717546) (lf 10134560903)) (node (lf 129205167022219) (lf 100063074762776) (lf 129205167022219) (lf 129205167022219)) (node (lf 99740291233317385855918146) (lf 138552693194836) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211047) (lf 1004423676336767044) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956873) (lf 3219847) (lf 8117414167024857743410) (lf 9731956873)) (node (lf 31339638579237) (lf 1134992876326748188) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929206034056162730178) (lf 1004396185324437524) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130791) (lf 738665108900970504) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550643867) (lf 12886237248) (lf 12550643867) (lf 12550643867)) (node (lf 106115288719529) (lf 9150449847353957941294) (lf 106115288719529) (lf 106115288719529)) (node (lf 104576584825608357357895706) (lf 1062939679261450276) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9335178535360133824700) (lf 990873288056373268) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 417827) (lf 819734304535265296) (lf 417827) (lf 417827)) (node (lf 516155) (lf 117659958689846) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 134148203995184) (lf 7852630117) (lf 7852630117)) (node (lf 3195157) (lf 7305712384087305895972) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740061028098481635332) (lf 3178833) (lf 936846584397054000) (lf 9740061028098481635332)) (node (lf 1351112876781551652) (lf 136347495530520) (lf 1351112876781551652) (lf 1351112876781551652)) (node (lf 51132458688581) (lf 105015709261880) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132323012656) (lf 1004423676470984774) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 12013723795) (lf 13087408144) (lf 7453367412465659838520) (lf 12013723795)) (node (lf 64325524299813) (lf 819747498674798632) (lf 64325524299813) (lf 64325524299813)) (node (lf 6241820741) (lf 1004411578487455764) (lf 6241820741) (lf 6241820741)) (node (lf 141303956283577) (lf 6789167505832317108232) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12684861595) (lf 1135023667417153620) (lf 12684861595) (lf 12684861595)) (node (lf 94905178124558541550665754) (lf 954863182198259764) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605901) (lf 1004411579695415334) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105535) (lf 9002857866071852417044) (lf 2105535) (lf 2105535))) (node (node (lf 56628540153895) (lf 954842293356625936) (lf 56628540153895) (lf 56628540153895)) (node (lf 869299194305118368) (lf 12885524544) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892455) (lf 1062972119552196658) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 8117414159328276348964) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 8707745998485074772004) (lf 286725)) (node (lf 88859811120682653817520134) (lf 136349106503696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 927847083871420480) (lf 565315) (lf 565315)) (node (lf 1892551) (lf 1004406083345154104) (lf 1892551) (lf 1892551))) (node (node (lf 11342520455) (lf 3195219) (lf 891813885987192880) (lf 11342520455)) (node (lf 91276186993368266130636814) (lf 1117009263874179096) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59929625501773) (lf 134153237332063) (lf 59929625501773) (lf 59929625501773)) (node (lf 8255332403) (lf 936859779543466058) (lf 8255332403) (lf 8255332403))) (node (node (lf 7748434236364146507923) (lf 1597464) (lf 8117477220718175928376) (lf 7748434236364146507923)) (node (lf 1499191) (lf 864783492532666408) (lf 1499191) (lf 1499191)) (node (lf 7852433429) (lf 1004417076045676564) (lf 7852433429) (lf 7852433429)) (node (lf 8389615731) (lf 846751500763267080) (lf 8389615731) (lf 8389615731))) (node (node (lf 14832378013) (lf 1335408) (lf 14832378013) (lf 14832378013)) (node (lf 103916399583387) (lf 954865381221548084) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718556701) (lf 1004423674323501094) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 9002893894868871446548) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597579) (lf 3424565) (lf 801731996492890150) (lf 1597579)) (node (lf 31338833174565) (lf 92366493253656) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 14227767372) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 1098983324787834936) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624500363) (lf 3277149) (lf 936856480001851440) (lf 13624500363)) (node (lf 35737416622121) (lf 783712100559470620) (lf 35737416622121) (lf 35737416622121)) (node (lf 8191291231262545068174) (lf 828737104602660872) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867061) (lf 990906273606893648) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 116558232961156) (lf 963865988708352046) (lf 8117477222917199183932) (lf 116558232961156)) (node (lf 9076653869361651925158) (lf 7896161319033439420456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990909030104334484) (lf 1004396186398179364) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329366077) (lf 8707800026287440527368) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319067) (lf 6420169578360718196752) (lf 1319067) (lf 1319067)) (node (lf 4094124085) (lf 963883575726948404) (lf 4094124085) (lf 4094124085)) (node (lf 778319) (lf 1004423674591936554) (lf 778319) (lf 778319)) (node (lf 141304157634752) (lf 8117315080136474017828) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 1351813) (lf 3408193) (lf 882798990016774186) (lf 1351813)) (node (lf 11342749833) (lf 113254932578328) (lf 11342749833) (lf 11342749833)) (node (lf 1712327) (lf 963883577471844430) (lf 1712327) (lf 1712327)) (node (lf 68727060930637) (lf 891820484734795844) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745222795) (lf 3178869) (lf 1062964968028782640) (lf 11745222795)) (node (lf 92487031301390908245950482) (lf 9298023790048298139676) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102157552558725185994768402) (lf 1004423672310235144) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104664461525) (lf 1099008059235991647) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1677893641) (lf 12215148598) (lf 8117504252211544850506) (lf 1677893641)) (node (lf 35737953542169) (lf 1135002771930906670) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120885333) (lf 909817291058266148) (lf 8120885333) (lf 8120885333)) (node (lf 141304224719037) (lf 8707610881700160389140) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2214830097) (lf 95667175669776) (lf 2214830097) (lf 2214830097)) (node (lf 106115557187741) (lf 864791189114060854) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990887) (lf 114362027737136) (lf 1990887) (lf 1990887)) (node (lf 3490059) (lf 882795691481890852) (lf 3490059) (lf 3490059)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 7674692304856976687146) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 105558217064472) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410416439435) (lf 136353804124246) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 1098986069003329604) (lf 16040943791) (lf 16040943791))) (node (node (lf 936836693155233928) (lf 3506557) (lf 9002902918560800620594) (lf 936836693155233928)) (node (lf 64325524299827) (lf 819747494782468136) (lf 64325524299827) (lf 64325524299827)) (node (lf 1744981) (lf 1004400583371014164) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 7674584199774221926408) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111115) (lf 1135014321366990912) (lf 14698111115) (lf 14698111115)) (node (lf 136352328261814) (lf 9150512897748741242926) (lf 136352328261814) (lf 136352328261814)) (node (lf 138003407855819) (lf 1004396186532397094) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007735) (lf 7231925398996240449556) (lf 1007735) (lf 1007735))) (node (node (lf 1351717) (lf 7822284257551779889168) (lf 1351717) (lf 1351717)) (node (lf 1564855) (lf 7822284280641524072506) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 882810542271004722) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 6936804524210208047140) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424553) (lf 8117477209723059650596) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 756690501989793816) (lf 127005338443943) (lf 127005338443943)) (node (lf 1614019) (lf 9150539929242110165056) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 1004411580903374904) (lf 16577781959) (lf 16577781959))) (node (node (lf 756683911430455428) (lf 3342675) (lf 990893079265738800) (lf 756683911430455428)) (node (lf 131403384971431) (lf 14630469656) (lf 131403384971431) (lf 131403384971431)) (node (lf 1695823) (lf 860277697908342792) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 1004418179181199434) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801155093) (lf 864783498371137576) (lf 8707809059874974351416) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 864783494948585512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 990896931314827284) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599027) (lf 1062924286098276360) (lf 16980599027) (lf 16980599027))) (node (node (lf 14832607389) (lf 16913031292) (lf 14832607389) (lf 14832607389)) (node (lf 138001260109995) (lf 105558217064500) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766869) (lf 105014769352746) (lf 139103053766869) (lf 139103053766869)) (node (lf 1958079) (lf 9002947938064399990804) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1089541) (lf 3424567) (lf 891803990382477350) (lf 1089541)) (node (lf 31338833174537) (lf 819750793317302296) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027736550504384708614) (lf 981902372551442508) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846266603) (lf 882808887433527356) (lf 16846266603) (lf 16846266603))) (node (node (lf 85771571773572) (lf 3260771) (lf 1098986069003108400) (lf 85771571773572)) (node (lf 62125695688721) (lf 864776894657495068) (lf 62125695688721) (lf 62125695688721)) (node (lf 1712209) (lf 882780300131205128) (lf 1712209) (lf 1712209)) (node (lf 68727329169461) (lf 990907379560972370) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3691192343) (lf 1116988376039227438) (lf 9002947960054632546364) (lf 3691192343)) (node (lf 1515577) (lf 119858042454056) (lf 1515577) (lf 1515577)) (node (lf 1098999269653250196) (lf 1004400584444756004) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 114852675792889672658419772) (lf 6567779561946705330196) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1826977) (lf 6420223621556246741008) (lf 1826977) (lf 1826977)) (node (lf 8389107771) (lf 981901273039798324) (lf 8389107771) (lf 8389107771)) (node (lf 843877) (lf 122607492284464) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 6789167521225479897124) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 1062942977795948586) (lf 13221798021)) (node (lf 3959808043) (lf 7516618776) (lf 3959808043) (lf 3959808043)) (node (lf 14027366537) (lf 138552290541646) (lf 14027366537) (lf 14027366537)) (node (lf 138554371817700) (lf 936856481008582724) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13892968591) (lf 3252619) (lf 1099008059235991600) (lf 13892968591)) (node (lf 133603213598867) (lf 116558702215196) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410953392339) (lf 1099000913752653832) (lf 120410953392339) (lf 120410953392339)) (node (lf 1117027414004498644) (lf 6567707497755597504520) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 84626873552489231146975240) (lf 12483584058) (lf 9003002015344788996178) (lf 84626873552489231146975240)) (node (lf 66524279119897) (lf 7822257252446690033710) (lf 66524279119897) (lf 66524279119897)) (node (lf 189124053745748) (lf 1004417077119418404) (lf 189124053745748) (lf 189124053745748)) (node (lf 139104664527037) (lf 801722100888240148) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 4362346513) (lf 819734300642934800) (lf 4362346513) (lf 4362346513)) (node (lf 105565801365660) (lf 864791191529979958) (lf 105565801365660) (lf 105565801365660)) (node (lf 1925315) (lf 122609640030256) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 945846087204601892) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122313) (lf 3244363) (lf 8707773023381373927466) (lf 1122313)) (node (lf 4093992997) (lf 105560632983576) (lf 4093992997) (lf 4093992997)) (node (lf 981897982089117834) (lf 138553095848026) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1076488969238724782) (lf 1004413780866187334) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5570256915) (lf 3408255) (lf 9003001997752602951730) (lf 5570256915)) (node (lf 33538930286629) (lf 954855485616848936) (lf 33538930286629) (lf 33538930286629)) (node (lf 5704933397) (lf 860290892853379092) (lf 5704933397) (lf 5704933397)) (node (lf 2039929) (lf 747672308155727880) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569877) (lf 138549404860492) (lf 51131384569877) (lf 51131384569877)) (node (lf 1531963) (lf 11677859886) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 860288695038050342) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974943) (lf 9002812830075578630164) (lf 974943) (lf 974943))) (node (node (lf 6778429477) (lf 9150449830861283524624) (lf 6778429477) (lf 6778429477)) (node (lf 96716463925156082222497824) (lf 12482871354) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876133) (lf 1004413779524010034) (lf 1876133) (lf 1876133)) (node (lf 3490077) (lf 8707691955289546227748) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 9002947946860493013028) (lf 1335429)) (node (lf 127005875298439) (lf 783718697226534936) (lf 127005875298439) (lf 127005875298439)) (node (lf 1613893) (lf 12885819456) (lf 1613893) (lf 1613893)) (node (lf 16711999657) (lf 936853738202202168) (lf 16711999657) (lf 16711999657))) (node (node (lf 1171595) (lf 3277145) (lf 891816085010481200) (lf 1171595)) (node (lf 1071961176664260774) (lf 136347495825432) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131405666967755) (lf 747672311309844488) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315731) (lf 1062960575552520266) (lf 16846315731) (lf 16846315731))) (node (node (lf 83418980840614172431630340) (lf 11274838056) (lf 9003074058645175894072) (lf 83418980840614172431630340)) (node (lf 101717107957911) (lf 954855485617045544) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470319301) (lf 1062930883168428052) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315739) (lf 9002812823478508863496) (lf 16846315739) (lf 16846315739))) (node (node (lf 270351) (lf 819734300642705424) (lf 270351) (lf 270351)) (node (lf 9224227824150620029082) (lf 105560632983604) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553297944788) (lf 882810541734133802) (lf 138553297944788) (lf 138553297944788)) (node (lf 8658067569) (lf 9003001981259928535060) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483200005) (lf 3309881) (lf 1098969576328527910) (lf 2483200005)) (node (lf 31339370061833) (lf 11677319192) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893165191) (lf 119854284357708) (lf 13893165191) (lf 13893165191)) (node (lf 16040943787) (lf 1004413780195098684) (lf 16040943787) (lf 16040943787))) (node (node (lf 10470162564) (lf 3285391) (lf 990902974870536240) (lf 10470162564)) (node (lf 4362477585) (lf 1134992876326256668) (lf 4362477585) (lf 4362477585)) (node (lf 62127843418129) (lf 909832137216704520) (lf 62127843418129) (lf 62127843418129)) (node (lf 112434676543674628493180980) (lf 1062972121699680338) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12282159251) (lf 107215269134388) (lf 9003074060844199149628) (lf 12282159251)) (node (lf 66524279136309) (lf 1116985074618597416) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116164807) (lf 1004406082002976804) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792886373586534460) (lf 7305649324896429572116) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1826971) (lf 756683907336044560) (lf 1826971) (lf 1826971)) (node (lf 68723839311925) (lf 981902372551442484) (lf 68723839311925) (lf 68723839311925)) (node (lf 942187) (lf 107764957872176) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 7453250307880231714852) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 6936804527508742930474) (lf 2617368583)) (node (lf 102816082649227) (lf 100060658843672) (lf 102816082649227) (lf 102816082649227)) (node (lf 1663051) (lf 119860995244116) (lf 1663051) (lf 1663051)) (node (lf 16913375460) (lf 1004418178778546244) (lf 16913375460) (lf 16913375460))) (node (node (lf 10035244966473436872712) (lf 3449251) (lf 9002839868166017318962) (lf 10035244966473436872712)) (node (lf 1089973376418857106) (lf 10469900316) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 120410819158163) (lf 860278798225293332) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147447) (lf 9002677715489687502856) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107389979) (lf 927848738507571264) (lf 6107389979) (lf 6107389979)) (node (lf 66524279021593) (lf 7600923345159537033262) (lf 66524279021593) (lf 66524279021593)) (node (lf 1794139) (lf 990896932388569124) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131196) (lf 909808493555744788) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 303139) (lf 79172353818640) (lf 303139) (lf 303139)) (node (lf 138551150198940) (lf 100063074943030) (lf 138551150198940) (lf 138551150198940)) (node (lf 1597603) (lf 129755190755376) (lf 1597603) (lf 1597603)) (node (lf 3490067) (lf 6789203550022498926628) (lf 3490067) (lf 3490067)))) (node (node (node (lf 79790579942186610048679940) (lf 3490125) (lf 828760191729549360) (lf 79790579942186610048679940)) (node (lf 7315267621) (lf 117653516156952) (lf 7315267621) (lf 7315267621)) (node (lf 44535388921925) (lf 1135043453861691504) (lf 44535388921925) (lf 44535388921925)) (node (lf 13577380161132323242032) (lf 1004418178912763974) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10403094675) (lf 864780748316999696) (lf 7674692312553558081592) (lf 10403094675)) (node (lf 64325255864357) (lf 7084369471799921393704) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135158341) (lf 1004410478975811604) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554745) (lf 8117315064743311228936) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10478164998020038606868) (lf 14228414548) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 67623924883483) (lf 1135002771931398190) (lf 67623924883483) (lf 67623924883483)) (node (lf 51133398294605) (lf 882810541465698342) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105591) (lf 9002839851673342902292) (lf 2105591) (lf 2105591))) (node (node (lf 1368103) (lf 7896134284241535614992) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268019740704) (lf 117660227125306) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443547845) (lf 990889780932476978) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 7453331372673524531236) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335431) (lf 3195187) (lf 9003074047650059616292) (lf 1335431)) (node (lf 8486322021408760414342) (lf 92364077334552) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11953940565910645915652) (lf 1135012667536048192) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876137) (lf 990893079467360312) (lf 1876137) (lf 1876137))) (node (node (lf 11476787339) (lf 3490139) (lf 990895278289027120) (lf 11476787339)) (node (lf 3288719401) (lf 756690504405811228) (lf 3288719401) (lf 3288719401)) (node (lf 113813078204559) (lf 122604673695752) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 1098989367538212938) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670533) (lf 819750800632234030) (lf 8707746011679214305340) (lf 117108525670533)) (node (lf 135802102669463) (lf 1134999473396219944) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330671253) (lf 1099000914557960212) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846119099) (lf 7674692286165279014920) (lf 16846119099) (lf 16846119099))) (node (node (lf 778267) (lf 9663873040) (lf 778267) (lf 778267)) (node (lf 35738222026805) (lf 117653516156980) (lf 35738222026805) (lf 35738222026805)) (node (lf 138553297895580) (lf 909820589593149482) (lf 138553297895580) (lf 138553297895580)) (node (lf 8657969217) (lf 6789149506826970382372) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 8707755006783841157158) (lf 10000343173)) (node (lf 12416524455) (lf 100059182432280) (lf 12416524455) (lf 12416524455)) (node (lf 8486466157489704943750) (lf 136347495825484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023324234301610) (lf 1004423675799896124) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956875) (lf 3457393) (lf 990906273405468720) (lf 9731956875)) (node (lf 62125695639569) (lf 837755300114546716) (lf 62125695639569) (lf 62125695639569)) (node (lf 14027448465) (lf 945830694914506760) (lf 14027448465) (lf 14027448465)) (node (lf 139104664576213) (lf 1062970465587028060) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429905047) (lf 548916) (lf 9003002007648207601732) (lf 14429905047)) (node (lf 31339772715033) (lf 864786790262145070) (lf 31339772715033) (lf 31339772715033)) (node (lf 999917328870719638) (lf 891817740586237988) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139105067180253) (lf 747678905225494548) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1564815) (lf 783705503489703952) (lf 1564815) (lf 1564815)) (node (lf 4094074909) (lf 16643981364) (lf 4094074909) (lf 4094074909)) (node (lf 1990885) (lf 108858027065392) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 9002776810074652622884) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 8707691958588081111082) (lf 11208302727)) (node (lf 837765199679471754) (lf 1116992771199516696) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 99739700883462732043010058) (lf 1117009263874408532) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211023) (lf 1062957277017636932) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940559) (lf 3375485) (lf 8707709977384637136946) (lf 14026940559)) (node (lf 31339638579221) (lf 7084333443002902364200) (lf 31339638579221) (lf 31339638579221)) (node (lf 8043744303020015894674) (lf 105013292957716) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130775) (lf 6567779555349635563528) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698127515) (lf 13087801408) (lf 14698127515) (lf 14698127515)) (node (lf 136902151184567) (lf 954858784151928878) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733439179) (lf 1062972118612672548) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872510601273245884) (lf 1062930883168043028) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1351843) (lf 9150404794865009737744) (lf 1351843) (lf 1351843)) (node (lf 516151) (lf 12214730806) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 134155384815664) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 7674647265562168016932) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740061028098951421958) (lf 3211601) (lf 1062947375842476080) (lf 9740061028098951421958)) (node (lf 1351139265865973802) (lf 138546787221528) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 59928551710789) (lf 105015977697340) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577380161132188794928) (lf 1062958370959122502) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 14161207443) (lf 89619862257680) (lf 7748515317645549535288) (lf 14161207443)) (node (lf 64325524299797) (lf 9150404808059149271080) (lf 64325524299797) (lf 64325524299797)) (node (lf 7852499029) (lf 909832138022010900) (lf 7852499029) (lf 7852499029)) (node (lf 16712114361) (lf 6936741458422261956616) (lf 16712114361) (lf 16712114361))) (node (node (lf 14832345243) (lf 14362632278) (lf 14832345243) (lf 14832345243)) (node (lf 94905178124558541550600218) (lf 12214255668) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398229021) (lf 909818390569893926) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056439) (lf 7453367392674450538516) (lf 2056439) (lf 2056439))) (node (node (lf 30239724199943) (lf 9298113855443775946768) (lf 30239724199943) (lf 30239724199943)) (node (lf 1153027620231151800) (lf 105560633081920) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 1098983324385181746) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 8707709969688055742500) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p35541 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10fe208843e88e3104c2384473882611ca271c41509c514f62d5853c8a7f16ac29f43ff87c60ffa200c3e308010ff61f183fc8ae716a42b9456f8b5215ba2b6c5a90ad915c62d48570a2cb104c8b2526b882249aa925c5f523d548fe20a923ea45f078c91745d78bae492a94ac5f903e548360e9920ca32316ac8c851c383ca470a8ccc3e7233146160f09184a527013443652918bd61b2a947cfd50a1e3f1a3f2c0e700c60872306c8d70fc90a6610c821f0c1a0a62946c609043d4a2e07d8128a5130a5406580c3011d4a1e01c841ea50b0464941d21d083d4a062f5862324ff171c365480f91ae203a417c8d7105d49f693b86b4a4f71ad493cc41f24ef216c465527581d6494a939c1d3080549c63f088caa4df17cc212526d82ce04aa149c7930526070a935c06b0c2610fa934c0cb018e00b220fc407083d499e15982b513d9499627685070a063e02270c41509c13d0e28385031e85498e27d913a8fe321443f852618e2a0e5292fc54d0a8e2a2a46ac8d711a949763048622a43717ec90d525b903a214a92ccf8709de44f292bcf97227e13e48a752558eee1dfc3aa5253880e00e408b921d083d138634d84e0a4a316ac37384390a85493e8578f6109f24322270c10509c14936209863d0bb1492e2e48021043d0e5e1f28396a493017c0475247809e1092922c0fb09c5490e00c8021011d490602f821ea47f16a42d584dca47b18443068792858f0774163523b882a03ec27052398e2a0e5a91bc7a3080148d620a84e08f7f22a43df523383c2182410d428b81760a2a1ccc3e5073148c61f28715073148be31e80a704c948b63ca86a70e610a6e1f4829aa4570f8c0e983fc83eb077c2fc81f4a4530a5c77ec66b0cce17622a9c5330aa5106e203841a97333d440a38f0497073bf40a38f4a94a32f445288b9916f60d545c14b9986760d0c5cc4a5197a2294451f833d1485489e0258120a443077c91052258d9a1a3c29352238bbe108242dc8a910b51f8645487e0a443011c0fa521f8be21d3c365521d90ba1f8e42187e2a437013c44547218b8a171c3904f278c263c9a90cc11102e5485e2f4860923c148563d1875aa42719841f082af01760a22908c7970e12191c2be87330cf6483e47088e3117548361e6920b8f46100a904c6610c9219ea903c1d50805481620384850bbe1072901c5ef0bd2401a900d1e10f421e4a8ffc6f90e021e4a8fec1470a0e045a40ec8db103947ee324864b187907ce0ef804b03e545068fd85e50bc245028fdd0070bba40227d1c233045a3e8a816cfc7045240b28fcc10509c90c461ef8310a3ef1ee442a51f58bde222a8f9c035083947c62088065019e10fa8f7c3151e4d47b62f791eb808e222a8f4c09d08dd479e2d58657005a05640e1481791da205a8f2c14723c73cb41148f3e8fd3238c3f451e18e221c3c2ec51df83aa477606180e6816f3f3481882291e1502ce0598013016d08760f0821ca2db02742384f2783c245b2792d0c108fe42d2202c3e30f4a0d7c2024f239e463c9c23f8f24a3b70f8c20251d98bd61b0c31151d78bd61bfc31144a98b5a033c25451d5813a11ca8e9c71709aa15ba8e8c5e9239f18c432951cd83aa039a8e5c045230200b28e4c70d02ae0df28e3c5a907ca1c7c3c951c58d861d628e1c69b020a0b528e0c68b0bb21b7436751bf85da143c0758118978f0d4419f8bc6a37b17fc02c842ea37701ec8dcc7ff0f7323743dc51b7808a04828dac0f9236701148d8c189024146be2618524a35b034405851ab8f56214a8d4c7530ca9469e8cf81892302037405651a5815a05ec0c181c2a347017402d8011233e46861c381c2a33f061407080aca33b0bf48cdc7270d6d4666375813f065121ae43588db10a5465e2f180390a1e10828cac6990e3e0b5a8c9c4fb01da04628c8c6eb027e15028c7c119231b20043efc8b70fbd462e37a86fb0f2546260d581a905361e1c195412b8e2615ba092c12b002a04928c3c09b015945ee209917aa30b182411f831b00ce087a8c1d181024145ee31e80a708e1001e003800522f5460607b80f5038512a633684a8a2ff0fa414c517d8b5a19b4256475f84e63eea3aec75d0eea1d7a8b3c1e522cd45ee34282c6a2f3195c0e1480d8b5a12a23dac7b51019219e4548866a2eb1dcc33e88eb11da22e242fc8db10d51eae3d5885e9117077c0f948758fda230443a486d881e45d2430c7ad10d9207e24090aa8f5f1ebc44547ad8f5a2182404c80911ba207a8bbc443216145d62fb852308490a561f48294900f236c403517383be07d23e7c8c10f9d195e09c813d0059195632b85bd0ca945c609d81370059100e1f18402a2df1c4c0af856ea2db01ac10f516b878e074c2015169907223b446f43f587b60fd2369c0f905a90226041808900591b3636985bf0d992f468b48bd1069e0cdc52a4bd1a2d22f4419a8a70a2d30d24198834714bd2f9e1d38be6a2cf03e434882d4a2cb056c0af8472a2c3078401085c90441457618a8366a1af435c8ae916120020b7487050d7a1ae0bcc16d82ef1fc9458e3be877502ba0e5a8b0c2e105ee3f628afcfc505d641e28aed15d21af435c17382fd1fad435e7f882e321ad45767f390d105d643ea8adc06300ce070a8acc0490849455e0228128a2ab13ac27e8f90a2a7101c282841aa2a309cc13c827b1f55) (ReplayFast.packedGroup 6 0x16941ee86d9058a0c4498bc8330ee54c56934829aa6271054209856ca5f7033c14d5213849e484c97d837ea6231b64188530f895248bc8f9530d803a0482985c6af02223e5a984c16303854c1e3f78172a60b15c4981c1b310194c061ae91db25ff1ddc3bc92f2a5fb1fbc41f52fb9076206297cc045230d4bde3f88730a5eb06cc2b852f184160a5c14a878725e14bce105829b25e306e419552ef899e46428f9c0cf23e54bb6042802ca5d7012493751a3807e468c01652e9a346023a973c1b301cd4b9631e880ca5c703e40934f259e4a429a970c5bd0b9a1b3a8f5c5f923d54a7e131825f0c7a4a7a96fc3f502ea4b763f7884ca5b74acc20f52d9a18209ec7e652c78c8e4b1a905c213059600b28f3c0ab23cd056e0ac815b0059226e0b081c28fe7075490547cf8f9e1fca43cc89b10f14b5e0ae9230a5ab056408e8190a5a71ddc3bf875aa5a31b8c3c9466388b2198c24946958d2a1e4a967c633259b17a432952cb809645ca964c63b04cd4b1e05d86610fa54b1634586cea5871e041cc52c182a61c2c1bf52bf8c66098295ec79907ea4aee39992b99166211a95bc84b116a19e295ac2950536199c13252b3900a2172958c8170f914abe38684590ab94ab68b8832aa5571c7c2b952a98ae615c4267859ea54f011405752a38e324a8a952c0c101cd4a8e0b082cf07354a86427867aa49f191c3cb858902aa1c2422c8733249e157294fc1690ae11fc63f888e8a53b0314073529b886a1762946c05f043940861389020a4f712ac22580e6a4cf182410e525982be15c2927c84311cd04ae267812aa3fb1d3c29748b98e162324330824f1172205c41c91fd05111d8e0b4871f0ae119fe08681728cf319fc3b18678a4531e7c1fa52238b56133c8b75217818645fa904c0411115231604e80b4909f213c46251fd833a0dfa33ec65f0cf947ce336917ea38b499492751bf8f5e21628d3c04b23e946960e991daa347016c02e81c28f631ec43fa48ad8bd2188a0d2c1a511591f4e06c867b0fa623128cfc01b011d46762f1927a8b7322c42dc51898bd249728a9c4430a8540b621985429f473f1c2f18fd491e701048fa48f1820a1a6c16b48ef80220074094429387d20a4a476c045234923ae00d91a291c701148d3429983c20a62470c1e1251923761f4922891b7499492c48d79f4640b2467c03123f923263cb9208918317948ce48bf8562499a145c3e1051522de0f092169157101c91148a9880e47ca44fc1ad2311118e01e919e88c300e48df43f78f4247121edc3db07ed0a261f082888817102c2314429881210a2217c409085d0c4e1ef8312840f0764103420383b2080a102c1d9040908060ec820084130764104428787c20a1a1bdc40b08c10c3e1ef830e85930f741bd41f183ae07c20eec1dd05910fce1ed83f287e30f6c1f843ef87b60fba20ec4070839214601c91528833101c20c4421880e1082264c40d099110ae204842a885b10242164431881210c2262c40d0989133620684cc898f1034263455d8b461572249c5a709251f6642887d88f8b21443e2484f90a2213a420c851108120ce42888328fa721443e941a591560692079c8ab01e5025645580948fdf22ac3f74877915621da43dc8ab10f5210e455889e8fa322ac3e8400f9086003a402c84310091f0642187c08f6322a43d8489991522262446c8a9111922d646088be902b230440a47c791ae1f1a413c8d7104d224646b88908f67238c3d948b391c6238244dc8e3113520ee471883a904b238c412481391c6204a3fdc8ed0ff51f5647687d4907323b441c482b91da20aa458c8b71191229e45b88a6912f22dc44b4835916e20d2452c8cf11492206467888090df233c437489591ba225243fc8dd10fd1fde46d87f68f53236c3d4488591b622123b9c8f30ee522be4778772915b23c43b947fb91d61dca300c8b50c011fe645986008b7322bc2dc47f7915a16e23fac8b10b7106963fc81a48fe71fdc0d247d98ff606923ebc7f503491f563f981a481e71f5c07947c78faa03ca3e2c7d901e502563e380948f871f1404a47b38f860252007c7b3001d1ec63d8800e8f531ea40075299809a147c212437987ba0de21bec3dd06f90dfe1ee837e8ab7168c2ad45358b4a14d222fc40b08bd1176205845c8997103426551558a0a4552937c40f24dd49b62d4926ca4c30f94930412b8b5204aa91bc3e3246d49060f09240a2b3103c8ac5247881e491a926c1e3249948e61f29238a48b105492252038bda480a8f7c61323dd47a620991e8a3f31a6c8fc51d5882647528cbc407232d46560f29194a3930f748e4516d882645b28dec4092379474e2d491d2a2df164c8b7429787d20a5a14ec3e9053912b62d684ac84bf078c12f426383c6098a130c1e304c14a5e20991588ad716a42b54425881e109223ac41308e911be209846e88db104c23646d383ca1b4a253c5ad094d12962d684a4895716b4255432787ce0c9a195c3e706550cb61f3832c89bb105426e439b87ca0e6a1cac3e507290e4e1f28392843f078410f421b83c2086a110c1e1044109960f1826485a3079416842d583ca0b52272c41509c9137e20a84de8433078410c45458b5615122a1c5ab0a8515062d58540864b0f9c192432987ce0ca28b5c3e522d50b660f282d885a7079416942d783ca0b5a133c1e304cd)) (q (ReplayFast.packedGroup 6 0x193a9ecc63122d94f5e2f8874d0d914dfe9bf8ae6a4eb143c93a53d580aa01f29e9c037028a08d49b553d18c9e4f3e2e686caa79b1a3c07d851b24694f2e9c28d34a793139c20f53c78022007409353c5a5b607c29e1c055028a01f29e0c3e507ce0fa49dfc2d305a2171c00e8220a3730f941f38e652732379a757c80310b61072745c63d014e099a4cec5ed13393a067408c309c2318ac1bd499d933a07b47458e109d3b34242998cf89d231ea43fe81f09d170f9c1f492330c423a0661d854b14f138464ce878b03da32dc0dd8543186126760f6899d089a384273cc3e507ce4e62735c4c91c471ebc4324e178bca0bac0f84e1187ce0fa491983e707c608fc3108a511c2d38368dc807c99ff152c5004cc38a662a32540c14700f927de3db807c933b0f9c1f4899d084a004410c86190441267625783e707d20f8c7458e6b133a4efc4fb923308a208f4304823f0c42088400d84710c6229446528e271b6233a46988e23028e0c043398a4e93ef1e140da85170a3a15ba4cece6b13ee267423c8a80996f0f9c1f4861300d60882540ccff095e06fc0d68451196e039c6e1814701aa267a4fbce6b095e3a2c0dd81bf035a0f9c3c583e90a3a14442a0926b2466114411f862101ce4cd44fb86f11c3632947088e0d19d214cc0a38491150127de0d684af037e039c6ed8eb91d3a3a0466580d50a6612444fb499d9d22343c2578e8b037e06b42288443198639e40738dd1028e124406a899c9cd712bc74581bb0f0a06d43c59293253214642b7854124d64efc7358eaf1cf23a442998491188939ae735848708f23a5a9dfc3e707d211b423793bd8b8a006c1104e8b8f1e06fc1f383e9095610d421b82209cd711e40dd878b0a8206d43c2856f0efa12bc3c781bf27763a2c406926b1cd614cc631857f0afa2b4c63481890eb14eee31891d4a773006c05753b7829a01f29dac5ed25314ece2af91d4a7631d4c0c783d4a75b17dc9d653af8d1e1b229d6c51d22b14eae1f283e7020a1a6c16c53a98c62193a9d3c5ed22b14e96391864ea74730741a18bcea7430f941f49376a73f0f941f492bea73b045c93886b4a73706241e753998d220b4a9cbc5f524412e361d18b8ca72b012c0fa53938a424e460c58124a71f008c0934d6f87ce0f8c1b341ed9ade07b49c6c3e727170f8c3108366a7131a3c9c1c5eb0d9d4dee0c59156a6f31d343664aad955e2ab41d28ab6a6ef026c12f537580aa10ba8c6c037022e46340f852098d1203c42644d6f9ade07b46c4c3e707c618845284d778a3635ae07d81269ad3141408b42a78efa1e2c38141ed83da35ac9ba82a69a431ad466bc8b1100107b60f68d2107ce0f8c9bc82a787ce4dec1f18b7b15ce0fa41534c958e4605b41e941eda6f60f9c1f483e3192a4ddc6b5921b1aee07b49bd83e707c636248d38cd7270600e4287920916f61a141638821103a1f8446381170d6a0d546b4537787ca0f9c16982d10b7e00544455209a6ea0bb46b541ed83da36242f285e3271107b69048d210bce07b46bb929319ad48269bd83e707d20f8c64ad37716f62b9c153c2a7167507b69048c9526f60f9c0a38a1b03da28fa904c5db241234842f384511aed4e26690921b1aed4dee1f383e306ca4dea9c3c6850d694e163a783d0a7070f941f380e901d60b446b553818d1e49129bdd37b07c635bc9bfd37f06720cfc521537f94320cec575537d87ce0f8c1b2537ba6ea35ac9bd8d2126ee362417691a719ad4dee9ba8d6b07ce0f8c9bcc2dd1ad14dde9ba8d6b07ce0f8c94a8cd705be35a61b28d6e854f0a9c6b44041808217e4445537587ca0f9c16982d1263a16fc348801519ae222c6c483011a414dce1f383e900be08629b8c3dd0e161fea422c82b10891a660f181e1052d1a5634c8694861f1b5c1628337061d1cce3858732a6df1afc3638efca6db18cc327529b901a12ac232929aa6d701f48dc81f0a6d3014c01a807d23ee106a9b3c1690e3e15ba9b2c7a10d861c0a9b1c0bf018200b29b0c1530e160df29afc6e9065904d636c813506254d760ea935b86c64d4a9acc29b256a1de48b55357905e20f2457cfff1e4208cc850483b907622ba9a7c609269d4d562f3841ea6a71e948ed47cf82a60ec43e792c0a6a3195c2a1534f843e004405a51cb8136078c8e5534d813602d29a5c6d706861bca9a4cf1b028e3dd29a3c343025e1b5c18951fba3f631cc3268c38a68b152c2a68c54a687192439b5341827e151299fc10301fe070a99dd33b0c962a6299ec4cf0a794cee326864914f54ce6008801b01694cde0e683b70f320d1c1f95335940e12cc626533387ca05740e1533182ba0e62972c2630cca4b92997cc71140e12d462652778cda033c25546b1a4ee1ac2988c13526214bf60a081c2a5af026c3198262832f19841d0824f04fe204440a881710960a240cb9228a58f0f2c96b521982ba48e2909c6910d9d1f9e0aa857b24311f5638692128f9f4bf40ba41c7838e1e5c96340d98f9e0362306c03d0159053e267854081a7054c1ee81c702e21fac3f3860d0faa034c0a75325a64a058c168532d80a6081a97dc66d25f54cae14a81b906594c968e1932505a54ca631d8264a64f4bf40b953258d3215ba991c29504ae45c2990c2cb24d14c7e1629076a3930b148e45319826a4c6298ec0f905a14c6e09f8542a633) (q (ReplayFast.packedGroup 6 0x7c41128db287ab0aac1d283d516792da69d08d96967b0e946f382e300ee0f941f48b691b2e0dc48d68b3c96d34e7c13d8e5e954f17c49d4479180ee07c4112826f2742363a1eac3e507aa2a9c67282e3170e0dc43c84aa787ca0f8c17d8b8707422e421eac3d50a0a33921eac3d50a0a1e469d08cda87ab0b8c1b883e507ce2de403b83e9167a0c241428db107ca0f9c5bc807707d22cf40fc938b15d10aae1d28d3905560f546988d2d0f2234d41738d6107ce0f8c37f83668f230f941ea8d35074a34b49d08d2506e201dc1f48aa716790f561d28d2d1a720f941f183d5273633421eac79101d62da44658bf31ac21a1417683d497e70f941f193a107a234943a78d5b04da34a25b4c03907ca0f8c3f0885b16d235841e887510e9e355c6ad8bd7891222aa5b4c3e507c611840b683ce87ab178c01c83e507c61adc39183d502da4a12048c495013a157c237405783b2024402b800e85570aac69687911a6a0b6c03b830907ce0f8c5bd83ed1a511e461f283e309fa355c0c783ce889316f42e686c8855734b403b83090556177c2f18d5b1ac2112416f8bd719a111269cf8d2507ca0f8c2248371279511261f283e716f10aae696807706120f9c1558cd117ae2df469682ab19a22f5c3c8832f0efa0f9c3c583e308921c0c528444980ee0c2428d8d510d1203c40a682c716d2323c4108d4b111a132429984491a7d2f5e1f283e305b64e6c69a4b698a3614846a88d570d12120c163925b08311e4603b830907ce28fa155cd2d0f2201dc1848d2902920f9c1f483e314aa28bc15589968f2334b403b8309065e07dc1f3879101c634a4647824b0456051450d4b4784062cee2da82c68f2334a46a58d2d00ee0c241f387911ab612143398bd68f2334b416f807706120f9c1f4939f1a4a0a1459d43a599123a749d583e507ce0fa41f182d1263a0b4c01185cd0d22099c69283a507a2354469c8cd109f21e141f287910efa0fa41f183cf031e45bc6ab852d0eaa4eec6a2855917e6093c5b443a587ca17341f482671a4a35846a88d3919a213e403b8d3505fe0e94553c2851a510e961f283e907c62d0459e8b3f0a5a0e941d18b470b2a2a9a74ec3e507ce0b4c2df92209ca7201c1024c89858632242f385e52371322664483e507ce389e1688e1b802a008c0584d09803602c2674c0151997008c0574ca1883e46fc2644c899ca600ec9e093ab00ee3224197822719d2342473c8d1b194213dc34181f1100222c46654ce99912394c28280770076089c17a93c499971ad437793de9913394c9e093e7007632246748ccb0a1e0c049e24ccb9cf203449d580771d72332c27c93f299d3322401d93ab07ca0f9c6748e1b1d3a4e647134ce9a75639e4124852b19d13a7618093ef03e133a62828b2899134eac0dd878b1a1233a473c8d1b09ee4fd464482490a8214ac593844b1d394fd69d58d091cf2346c27b80d100ee4fce02993eaa7cf01dc112822327930f9c1f183651b61394e9e093ab058601dc7298cf3006e4f9c9e493ef03e24fc61128db6a7df1a0c27d80ed0ffa200c40088850fc222c426481170a961ad29f3c3012371466e27d868323354f862a584c8a7930b0c8dc53c187ca0f9c98e51b19b2e46b61428db6a2c309dc1388d8e9d5f052408b4cf985460adc5ad486190c20dea65bc68f2469328617b830119d12676291812683db3abc0f8407783da0f9c1f4899d246608f412093e100ee328465b8cf9007600d46474cf987ce0fa43048221003a0044919823d19f234a46b091b11a6a0fb41f383e9246608f43048221002200748d88d3522ce34b41f283e322c22f941b893bd1a4945861f383e9246617ac11e86090442007400891ad22c21484091516187ce0fa48b081e10f0a06d46ab848908fa356c6a293bb0c6215bc34785d8a35b062c6ab848908fa356c8e88d4499f30f9c1f48609044200740088cf905de0b749e091b11bc533e62f383e707d248cc1118cf903e135a60c480b499f3200c42d83e707d21824110801d00224f240934cb787ce0fa4919823d196d328603b93e107ce0fa4919823d194232de69c8db704d24ef46cb4ca187ce0fa491982410c12088400e8051044632dc6b485e7007632846448cf9235a07c440187bf27c705349ea51ad85ba4f046724ca18076179c17a81f110061f843df85050292045c07580ed235a01f465051ad87ca0f9c9d582d90d223ae26b4c3e707d248cc1208223047a32dc69f8c8f19a200d40a293d50f7a1f7c8d68d6905be4f0469651ad81d603b469693ab1aa101de9f083e707d21824110801b00a200449198223048208f465b91ad00ee178c9f18d3f191e334401a81450a1e4f548fb841ea7c74f8c0a6814919114f8e2f1803b05ee07c4401885b0f7e01f4644850f083d01de69c8cad19e6179417b8033028a07c440187bf00ed46b69f083e707d2182411092330446090411e93e31a721794656803305ee07c440187bf00360144008814d00ef46b403b53e387ce0fa43048221003a006c02880112466088c120823d27c6178c9f391ad27d54f9e2f193e7191d4fb60c580b4a7d700d420f91f700f54fa62f193e785ee4f9601d93c4a7c7139c09353e187ce0fa4919823f047a34c46d88269277a36529efc3e707c629429dec3e507ce0fa413093bd04bd1f5e41787d6a7bb171432753db8b9a) (ReplayFast.packedGroup 6 0x1644a2f54678dae0c42a32c5ef0495518e04d9461812e45faa2fc4cf28b15176011801501ca061c057545b88fe1062a2cc15f0add515e31685e90bb1515603281c2a31f084419550e783a203040e14f8f81d6463a7c4cf8905d20c048754f899f1e0bac7b54f699ed20bac1748f889ed33da418090e6a8a7091c479545180ee08a41128c9aa89f1a5416b544d8b5a03140e1544ba896122423f9126a89744742409118a89316946335447952615246335445858a0c12a21c63d014e164c23954418cca1762a1fc781101950f632487970cf51b2634886c8a877026c13254398ef21e043aa53098b524c22a1bc1d3080134fe27785070a0a39a469f8e568fb300dc18087d8a86b1a14163543386020bb469754318b562b4a623c533188d314e29984e918a5328601d8ca0a85f2214264542d8a664822a15c18925f150a607582e924a5509e34784e4a84b1a4459e54238d221b2a8c7c037231e07c2a10d21d0231507e17a81f0a83b507469782fb1bc9507617482e51a6d506e000841ea48b4bac9225419870245faa0bc4b116454f0e01893c2a76316ac2d693b0a82b0f2c3ac538b8b5616b49c554138bee4562a08c2fb1ae9503e0c492a69d5f03b42778eaea81b13ec35a4cd799ae07c2a05c037022d50260c58598a80f16ac2d68d8324d639da6b9c5ab0b5a383c9358d72a80b081440387b6a807026c13154018312455a9ffd3ff05ba0bbc6f253ff9c0e0b8c6f053fd8f8221a2668c4f108fa33429b5c05326d54fee2d58d4b9a9629329fcc31505a54fde13b8ce2a7eb17ec91053f185aa0e6a9f7c22324354f9e2898d3ea7c31aa463053df804604a29eec02302414f2e07c8120a48f17ec92353c58ea6167244ec4911139166e0b687230b353b3e0c685a90a423b3a9e0c63304c9137e28a84dea763348c9358d42a7331d44368538b9af649ac724526f8b5616b46c6926b1d0935462d585a91aa139f6026926e9b0f361c9358e7c8af716a42bd8c34a70b15645bc53418d224c7607c82d6a5bf156461a52db8e9e4db25a7c691169d4b062d485ad23d13a5e2d4874d0b3922863bd81af08060d9244ec0590bfe10b23ecc6831c12464a343c40306d9156e0b68e9680af1a143f185e3080e0bb423080eb0d6e1ad40e281550d0e077416385810ab60ec4097889d114220bc42087d9268e015c96052718b5616a42a58c62a48b1e0c3bd85a90b2e16640c78756a3f316ec9ee4d458b5235128dcc5f325312a9e553885ca3631c8c36551ad8b52165a8b0c5a90b5a3b7e053863d08e93b3e3a8859a9d731a4416b4e9d8b523a5e391859c9d2317e49104e658b5616a469a4e5987020f3a716c40306cd382693886b69bff2a5452686a7152537ee5098a8f0b022a526f3d1db17a1378e90e81129b53154444a8854907716ac50085ab0b5a31142598c308e1b1c3441d91c89b231e7c1f84d61813618cc32a83c904c9355e95c87309aa303ec2724d4b8a962ee26a2c74d0b2d137e2d585a909bd34fe347923e89bf03ec26f4d35882a47e2696c30103e117d62fa92ca9a4b18c42364d1b8e3e05a41cc40078bc6231c465881d10b6001c20f46878d0e1c2c0ee4d1599fe281a687c7e1111a4f8408b4cf380b20812677c6091691339667282eb05da3b2a672cecf06023b7a66dc7130ad533462ac8c24995b18cc3294c958c6211c2644c63d08e52fce2cb815f0b3d2f160af8572969f0e0416b4b49862a087a5a3c7150ead2cf618a82d4954f1f8c08b47b18dd64d023c8c02301690f568df842084a7157c922420380764d520fdc2ab074a07ec10182530f220f5417182e919dd0f562f3803b09ce0f5496d8b3c87ab179c01d84e707a91e462f3803b09ce33946f182fb07ab4b6c3c84253855607ec1298cd10a5e0f941f193b084a7094c9d08c891b51094e9d09160840707ec27382ab074a379c67982032742365c12982711cbd0956361836684a703ac174807719a2399434293f104a5080e6f3807719e6080c1848e0905d200dc71682550f22178472f939f04de365a12acde719e603ac174803709ce200c3f0811726fa051c1248cac840701dc9f8803705d203ac03b87b1040507ee15583d503f60952404c5e50d0a07c4163881d0ff9080e55387fd03e216c42d782c71012080a553c807103a2d1a3d8d3a1236109561d28de719e60ba41f4825516824e846cb91ad00ed094e01b85e504a607c212accf30a0e14047328bf31cb107ee1ea82ab074a07ec27e81fb0a0a343c5f985031a3507fe0e492de83f74e840fd8cdb2742364417481fe84a70f941f1880310021f844588119192a1ada0ffc3e907c62e445a082a11b1d07ee0fd81ff19ca37fc1808dad00ee0fa41428b4083f707fc5e28aa703f607fc1348dda83f703ac2f3803b080e01dc0ec83e507d21a1496d81f1169207ec0fe81f9169e094c12a87b0978b09a466f4aa785d60ba468d41ff87ca0f8c55381ff04e20f443a78d1483ff024c03b83e904e2349417480eb16922d042f3803b080e07640fc81ff1d212d261f283e707d22f141278b489a4b0f941f193851bf52a9e5538cd104e23a5a668c3e507c64e12553c271154e32261348dd6954f1d3c5534b7981e22de25f9c3e507c6063c3a883d296f31a2426543d585560e941ea8de31c5a33bc01d85e705d22cf4401885b083e14146774b3d80ee)))) (q (q (ReplayFast.packedGroup 6 0x214a4efc03d23b6526c8cf8462939f2dd41518a0a9347268c4e78995066e265a4e7c343069e273a4d1c9df177e0cd44d14c1d983a0adc19889dc983b307419b8bce9f6b238c3bc8fb523b6526ca5049a7934e264c08589be9fd73fac5df8b810686293a7f5cfeb069e0cdc52e4feb97c60cd454b4fb58c3e3ed24f6c9ed05720aec15289c49f6b238c4d285bd117e2b9433685eb0bda17bc30d88f3201a111ca5a8fb522da2c3c7f48b311fd60ac423f8bfea01b23cc45f80d1201a2c3c901c2b9056a2c32806c5db1fde3fa47708fed04da12147d78a9d1f3e08b4a6c4fdd95ee287419a8aea961f2c3c158835714dd2c3e5138355161d3eb6033821e95fb289c587833b15f93b6611b822b1db123cea4682b1056a3072471c9a5201a0fe490182490bda17ac47985c10b7a16ec3c7878d0f0e00f422584530c36496c06e80851f5a19bc253809d005a238c99f853d0a56507ca4882a5056a2b827d6c3f90b8216f41b4949d060e53147d68a9d287652ac9904fad84da16ec56e8f2b1f7e2d247ee82ed1f59496e90189a50492531c4dd500da4060924a5c4fdd84da16f454e94d3295e3cac7d68fbf090a465c075925b28692d8e5ff82a116c53cde8068f3705da3f72a57d4af200d2dde5bb82a31419530604c94c0a9b702740585491a99e317a4ddc9bb05760a9415a89ae917f524445f82b9057626d2a63c03d2492531aa6bc0c7016123ce12188f2a40726942f794db0c3e480aa57c26d1f654d3e61486491859480e2f685eb0b7a176c2dd861b29d212fc223866f24060fe48b6934f15ba523ca1d804507020f241b4830723f652ba9a7c3f90bda17ac2ed8787230a2a74a70854302fa0264a5b934f008a0c1c18a94af1d0209b47d9847f1f6d480e30d94e9088e3ed459882b1182d3ed62f680d10b7a176c15c82b5240609b4324864b163e2c1c1e4943b1f6a535a901c5eb0bb6480c775901f2016140c9a354e98b7a16eca74866f018a039c0ea8ae595ca0ae415282b515bd53a68ef836ca933533c6384fb59f6652647da500382d20e6a5add0032022401c23e901a95cb2d6c58782a115c9539e035821ca9cb47dc04054bb80ce52eaa71c0490169537e324864b163d536ea6f94db140953863c0878d0ef21e1c8c28292a9bf187ca6d82b3166153763628a27021e2caaa6dc2b50576187c4dc54d980a62c2aa53c0c7294d535e77594d584da3b6a776cce51dd9534ea68828f280521163ce81cd1089534680a826d1f71533e548854d18b14f8635393e0a95706cca558294939305a40af83d69377533c4dd829f1391533e15182b315c953364d082a314712d164eb82a316894c8e1c182d6a6434c840dc9322a6431e3c3c6878703864c8419654cb972e0adc4eb54c9982e0a845b74cf9904e1faa4f6ccf913da0a844e44b5b85620a7c5ad5491a92222fc4dd54058bfe501403d54c78f1e1e3401e808f00b64a229dcc011277153161fc85bd0bb616ec061949d295e2d2456e94c3870250eaa57cf3b203e3f8c17694aea98305f405654bf88fe22a2665c045199552f64058867237952ee18d821ea973186c1b654b7813205f405a54b59fde1bc480f534780aa4faa422d347108a0fcaa59c8530f5610baa58c0d527d552be803901f1e763f8c01c850f0d0a03ac16394ada4b6107aa55c38701464ad2a54c18d0249529e04d8294a94b063c29754a387920b5aa50c1d30165527e0c48124a93b1e3c3c681892305526e0ea91daa933015458554978cda1302a47c5bd0b76523c3379495818a524e25f80e6a91f16f456e943b01360f1c05a4ccb8312332c090514b831e02ca807d33f09c9307e2be8459229526964d285eb183d401624b917aa007403c80284812005403e23f8489201d307e3c087790eae187c60f4b0b806a2c2a60fc779183e100c93981d50165307e3bc948f29262ce41588c1ea9271de4a47864d17fe0ac4a415491856e0acc587548f85720aec32482b5137a481c5894b0b80f62c268fb88a8934b17ac30f89a495bb030c14a49a58f021de43ab948f0b8216f413585ef203e3ef404d943b04c619b41488add04d63ef404d878f0f021e343bc82b905760ad44d2927302ba2c1c8bd89b516262c241cb90110156074439484590386406c58586570ae61644270548f8bde3ffa5aec2b9054a2d72a46cb3705722c42a45c0c303a2039aa44c09b0161521e25f866ea90b00f405854839636193459c5481892e45b2a3fc81d03b92b7656e83c107760f1455a9273172d2b765e183bf07662b749398c1e953b16f42dd947e934b0ae415d8a9d080607544de83c513492a7658983c5153951fe147821d0036098a905c1e52415238e01188e2a3370bfc8cd480985d620229e9c2f527a54d0e3cb9342832f0ab40cb41c7896e071a45cc3af11714c2e2c3930aa8b7140ca3854578bbe516aa23c60328ad507e92f94468cc700dca0f40bd817a198a957c157255d232615288c8a8fb179ca3e518f8276463a69fc4e71a7d15ee2c2857aa6c30ec49b053818a364e028b7c5a922dd51f601d841ca8f709d41349066921f0a8414f890ea8f307940f1947787a20f640ae839aa8eb012446247d989f61f62a39c505083d51c62f1841e91d7157c239405b8136016c02f88eb28df4ad412f546da30204a2a35c0c9094d4c6e375931aa8d3180c3028792a8bf) (ReplayFast.packedGroup 6 0x3e2498089a30cda1e6c15d87790cb21e1c4fc89db13aa26ac2d381c502160efc2a68cff13f613442a081b10352100c3f58a0323a6163c50489f30d4e4dc2a94c2bb00b623f477e4f89856a3e22992c58f09aa4c9434e54fd808e461aa69c26d1f613d361e4943b047e2b724b0c27704d23d3248dc4d529a524062c894fc91ff1a742a0813905a123de47b88ff056e258247bc2b9057623da47cc8f912c60adc48048f985720aec47c49119222258c158891a92230ad415c8910a657078c0f081e526551f9e1da87e6aa4f1d3c3684ef59dea08cc7d2552583920ed41f9552383c2077c12555219a361662a8fc5c70b9a19baa8ec1a90a81546e2c791d2aa3306e4073551789a21502a8ac1a7080545e63c7878d015605f40549178aa271e043bc85950d7e1d52a88c62d0ca1543e0f081e5064d543631b9402aa171e043bc9506aa13540c9b0c6030c454c9e9b083b102a64c9aa83c7572a0b18b4329550386ba526aa80c43329b951063349440a9ff006401380b4a8db1e3c3c6946ca9fb1354a2c54fb841604fc8c8869b065953e620a84110a7953de09f832d232253d60f284150d36176297ec77903aa100c06193010f1e1e347f494ab0022005497e530186ba4c04105889e9fd32b7404d8fe8a9e753742688447089615040d480e6a9e3078c0f08adca9df0b0c34e54ed8d1e1b3aa75c7510d9953a61c082d0a9bb134429e54d78cce016c32954d189a24642838d07129a12cfe59f82a313a1534e4e48572a9970d1c5df50558a86415429e54c7813e098a43ccc410d522e9205ed2af10f202f2a62c57303621512550c10f154141c613b90708fe31c240aa87310fe205caa61c6af177d52e63578f9895bf2b7c46f5071a0e209a480a54b583a202d2a57c5830d5e1cda474c72316e223a43ca86a722d64dc455447e5a51a1f92780c2691e0152861e2810d02ed5276a018fbca923264c150899aa91f164c92c5371821605da878c38104c12b7e36b9370938b168c38648e9869e2d845a58b51136a04bca33883316e6193438588e90f2a43c24dacb4b058a2d420bbc64d0b1205dc3f88736935f2b7c4d782b1053e27124d7cadf135e0a844da4adf85660adc1518adea91b04fc196547fa4b62cc2991c3c90ca9285e15a82a5142d4c86a5392b495a34c845688ab4a643042c0868bb295a3043c56853178dae0f7c3bc865922d648345fc8c73058a1c2c3ca931728cd26ce3bc865922d648344f08a090e164dc435389b28fd71b5c3cd839d02aa1c344f083c9141216043f581728e1b0f7c38649bf854a0aec4df525b856628127c4c2bb13713bb67c490171e720bb47ef4b05960a3bb2555ca0505462dba4d6c9ad05462aaa4e5c2a50576272a4e0c2a5057627024e3c2bb054a271a901d4bd0ffd45a69068654a1e31a9c39749a194de0adc4d04be386aa0cec5f1507583a2513282ac13909c540e609794669ed315c42b5816324693cde7b48f3680b717a402d5025821605da51cca39054a0ae45194a3994de0a8451c500da956070a7f5d4a71fd34d6405a4fdd807610827dad18102813d1e022949c80b7170c02d4f17886619ba77cc10103853b5e1058366886317fc2184cf388fe22aa672c16902c2138a59cc8070ffd2cde09f832a953b00ec0f849d78f021de44d8c3cb0eb5016e30f805a8fff17fc67942c985aa0e5a0c9c1012645016e164805b0b7609dc1348b390ffe08941198b371362064c4eb49b18b7a16eca01928d20491ffe3ff8b3083271de40ea8403015205f40c947ff9672016c134827705920a94571877903aa100c2dd87ff007a275ca5b80a903251ffe3bc81d50806526c06885bd13622b74a47943b070200bc0228ce50ffe3b5454e8f148fff16f42ed805300f61ee43ff81f10bd63072672cf4720722a761748af093631de420185bb03ee2a744d88b37296e00440228b491e9a4154174814714312dd60a38f7a9673016c9018b0f056207a45cb4b379e022a7477c4b0fa4062cc2582c1e719ca3b5c1748f1693af1de40ea8403293600f405a94b7013626c4944419383aa1de4a4d80c313624d620bbc177032605e23f5c6a70f2e1fac3f788d511ce48b43b386f2937b1e3c3c691712666070c95a8159042600b2164c2c900b526c63c0878d0ef21e1ca5d829285930b244d881e913ad26c615a82c9961e22fc6658b7513622bcc13b826901661a7c1ce85bd079a0f1c59c943b160a3d3438594dd05d20b2459b88390f2a26ce46f872e93632dd434f8b0f117e332c2de89b104ee09a415d80b3073a0f341e389bd287626cc3cb8f4d0e160ba4397916905912dd65878ccb0b7a2dd4579827704d2307660e830105d241d4a6190f0983b3e647a682eb28760e047b64b75816626c458788bf0b7a0f1c0c4943b04ee09a47a6830120e9275e15989d693630aec4d84b0f917e1de493980b295fb000420e49a393460aec7f549d993b23074a6549d985720aec4f789d9066e274202dc61f00b5282e15c82bb13cd27be15c82bb13dd277e1368fae8113058404449a5831e0f62479c03d29ae00f4a44829491c72bf415c8fdc80b73ed447189a50ef2277c45f80e301ba03842f585ed0bde016c9018b0f0c3623ca02dc03d0b8216f43c7878d1fde3fb47f88fe904da12147d7943b0136016c1b78381005a472c7eb80e91e621a148cb82ed28fe)) (q (ReplayFast.packedGroup 6 0x3f9a897d12f00594dc607c91b699d333a48db535188664c6a992c10509c510c602c8430a6331e1ca809440a62f152c5b652fd81f61492973c8f12682149a96ed1db03520caa927c7810f0e53128d0c2c5264d45e62f8864ea25f1e3c3c680fd1df102260b28088a1d7172c2e8866ea02f1e741f9500da1d60b8c80b4fe99ff2436c175912e974b31c4548854b18c92d765ae8a390a962e927dccf3b05da3f8a7ccc69105a93e2606284a69edb1e7460b4f4d85d63db27a3c4b115993cae060806c9e03297419e8a6e97c72f8c9d14dff818204ec0364be18b762f8267fc01f00360044108917100d933e687d8f7105da434263ad4f926a12b061cf83b5076e2b0260ec1a92a312fee53681c515892e965d28b6c82f30ed4a9292dd02f12fe660b8c0509622ff25f0c5bd0cdd2e2e2c4858118692afe23f8ab58bbe2c2a1d1cabf156a0e8c5c54abf876a0e7c55f49d18f1e1e043c6877913a12f7e31a847096bb2d746384ba598ca0ab46094b618132025c0e14adf8f1e1e34147829120192b6690680b295571e3c3c68829298e4682531c10107060b42519cf011dd527c631b826293df0b1498849e98146070a4e8d23d0441271e13b9068937b05ec05a4177946e0a9454840d382ee034c4de82a5146d26f60bb8a9090eb284c0888a4c8543069c97341958c6a45b20bbc8750542065460b819502ee31c24dac5270a5e1a3c36549a9869e2baa48dd47b1ff209ac7dc4379a9220a8c15b8a3282ef05dc9068875053e065406987791556526c3f9832f073a0f245988ad7177a2fe4a81824f02a62f7c162903926ae0de247fc0c5011a524a47cc54d184d05de43a829f032a034c02d87791556544459881d52a06100c5ef839d177a05dc8b588ff10522fe412791fb1b5505de0ca8c730d4e1e540bb8ad691ef3cac1368f3a90eb06540698b6e832b0ae415280d316b2034c1528b71032a034c4e387f307920e743bc949b065e483415288752a062d0c5548b51169626d408581c502a604bca3388e990621fbc0b8487581a60ad4439c2a515c520a631b8260832b034c15282b916b2271c15282b50ef20754201839d15c62dcca818b4311d22d82069c19515220654069848b857229b2140cc17056e28120cac19501a6016c3c38c711312261c60b8efd056e281406194cf0a9653cc6324195850253c40ca82b901a619b402d895f180a3bf4a6b882926de544ca859439158a0e742ba858f038a30545fe815508b2192c258817510ea122a414c2b901a620a23fdc05b2a09065615c80d300b6065414094f10cda1e0460c895f180a306c3cd8efd0c9220a45fe84b112023054384857d08b219b460285a712be0744a7880c30cb202ac05489bd179a0f7c36b87fb10e6122a414cc190e1b1534605428185760ae406989ea832b0ae415a80d300b60654a7895110f0e2b144af8b0d18360f1477e864918322e541ec834f0a9643e460994fb06cd065602d951105760ae4069878713de22fc47c88f713e226a477e8649078a27441ec834f21f2152c1b394fb13d1034e0698a9101a62a4c15a8195241a1de4939839d22d6034c33686590f362a0c5128dff152a298c2d393010c921c2c52d8adf0e5d06560698a910502034c02d82b5123606543bc81d508060f241ce94f10cda1e0432c87871526241c5418a4d144a298c3cd8efd26de169c9808a5b0dae1c349928a8e832b1de414081d50806246c1e482b5073a526c19780d3152629345098a25150a298c98086a90222054c52d9445058a20a441187ef1056519c0ca817092370a0456c805b01a60ad43bc81d5080653c44838a13144a3bf454a866d15060e743338781011a477ca408a79249e246c5474ad980b6544491080d3149a284c6ff8a8502222e92140c0d305022a42503c1530d520444a228cf902e10a0606982bb133d034e0698c7101a60a0450394f101861de49398bbf03a6476c197916b241a0ad432c8b33131a31d45fd93010f2e1c2c5f0931922f2319a503c2bb140d0a0614080d329e20ad402d8b33131a3bf460e80d3056a2ccc1408bbf15b2042c3bc81d50806526c333805b024a3d3462d8bbf18ea5444366864929710a0615d8a0701a70a04069866d00b6312c2d388ff17be4c049b048ff8ef22ef40e991db065e04bc98b40d38ef2034c0ea840329e20a0402d87810f0e262477e8cff0792152c6328f4726de534426888fe9e8f0a04a674cff81a60a045de8ad70ef20754201839d18e61e543538177a6e230e2069c0d305022ef2069c28119fe4c040bb834f0cda016c3c0877913122b5c4c38c4b140a2f7c77e810b077e169c09780d317f20f2420181a724721a44a83417785022b5c639810b077e1e543538177187133fe140947e974b04943668a099e7a09dc7cc47eb8c92192c5d242818ef21fac06181d52936100c14080ab02fa53847f442818ef21fac0ea84032936030c3338a0906d23d1c7a6805b29e20234a7f8efd050230763bc949b01861e1c11f94f325f90a068fd805b2a0a1e6c366828117622acc5d08bc10d4a5282140d1df095e1de40ea8403073a526c3cd86670cb208fc33a8add117609344098c1d050128263bc87eb00b654224d9c10d15dd26ae2a58b2c8fd70aec3f588fb2a511fae7c49301057619b43f5877924e60e74906879b13f2276c4ea8a090b4e1b5c32489b28fd7) (q (ReplayFast.packedGroup 6 0x321c43188812ade12ea643ce29199a321c73385a70b4a3802714cc8708a2399a643c04b1a3a169c2d28c870a0a2144429885910aa1eac44b887f0aa212ec0a38ccd2aca03447148249007a023a643c04b1a3a16942828851029236a261bc8970aa122262d185a501da131a43ec85f1145012e0258e67190e222474f8c3710fa169c25d956f08a23332700c4431c0130de2d385a30b4a217c442845d08be16dc313800d1d8e133475d88a58a324baa444c04b1cce4ed40258e67009a22242f684249113222476393a50096399c28c88a526ce321c2d18c36a74b19cc6ee48a58096399c28c93a5110e22929d2c04b1cce169c2d287ad08a2110c6668e019d0630be02a842a91133b0c643804b1cce013420785a30b4a17cc318842509ce146475d8889098a2de43408e0103ca17646179367114930be2d185a508da30bc21e86e70a79229627395711d7522262d18889114a4e942c555718b46169426384c516f203a434082d71c01321eab88c871d3d55c60258e6708f611e476391b91d85321e0258e67013a321c0c58ec3090e3b1c2f98e7d277618c428c916f0c9d321e0258e67009a02d2025c04b1ac6321c66695712ade362aab9c189118955c624184771d863a7c02295709b17169c6c555658b4e1694028806108563a0a6c5d47d10ae12ea643cddd0096358c2d38c8728fa1eec42a887f057612ea643c03f190e1684241848508ee3b0c7638e9f031618c404e916d015e03140709181236d1eee2d395648097012c8fa94530446333402580352ade1eec03d80531b1608f48fa47bb8096169c3dd88810976120c23b8ec31d3e55c60c588c4aadf03546ee556d8d120b1a9edc7a307fd487e2f893db243d55ae0ea88fea6531aec3609440a2b70f9c37087929913029c6444f67802e00940584f35a2b608824bdc97b06020bac7b349918dce150a4bec389265125ee79a82ed1fb5250e34a82d2927724ec4be89910d52250a49dd4c312f61a9c49d4f8d9f2a3e1423e8f8caad30a5c8bf80cb043d530e35294c28d271a5c3498792aacf30b45ce86a718555596a3e88570971558e12291ec90af220442b55618d1a1a2c3c9555f8e2a0e6aaaec11d023e49a236ec6dd0db61762aadc7690e5d5566219902d037212aaaabc7a52935555630a861b23c1554e2199276aaa30094239554f8a2e1092040c6df0a8501fe040800100fd545e86684fd215d183e3078792a84f1a64016926900be0a6a606c1e10539282e29794270a4d0fd60e783f493fb1a3c26e49e7a14e42fc2858f58856f279c15b8a0a93cf27f44f34be797ce0ecc1d08b8697cf2f9c5c849fd857227f2505ca0b18194a86a9c90ab219a143c7ae4d57876e1e646ab933690f7150c68a46758b2a1d722aec79f25420fc208dc5e709f203b48c641158236001408a44938bd2171431791ff0c45067622c865f0f2e191c2be87090cea230c421887b0aba0674249547398d631cc2c08ad6a33700c4a3947d98bca1f622eec5dd2335071e15781c691730a9445c55138316544aa5cc6412971539e37195169edb1e6c7b65039868640e2a6ec6e329b9516e01a945aa48b4eb492249018e2e2402a47c713291d2cde3758b368c27184ca7354818c6a520290cc3cb2431343e0768d0eaa9b262c482854b12fd552e241847921495466a8c85030a0a3d82aa4cbf9056254eaaa3c63508d949965998b2d0a962892003c5e3000d236e46d92650a0a13ac7c9546d807e51b2aa2c7810f0e15140d8856eaa87229442b55418afe315aa9fc0a50ad205aa0f6c5e7007607b2a9ec5e30072143c93c86b8800f001c35b553b9662505ea0b8b18aa7354e47b085091ea954e6286850b215d54cea999490a68b4d1460c525fa4be524257cc5491659287e50f8b0706762be2a9bc447201554d615882b517fd2af62588c4c875b2af41d65533909e449a914d25f24512f865f09504a4bf213c92f4e1181263842a80c5e52a01453e2778501229d3e4628384ff09da3e42a98c5f32a093bbe11a8eeeaa5f03b427c9252aa5b1794867552b806a46727d1cfa30bca179c857550184525402a94c6850d6d54962428ab4aa3342bc2838f54aa27011428a928a8f2300543c8550b8d061ada77dcf0f1dba09c477d5509a18209c482555078cca47547c4550180a646ea4f8c28f13e153ee0a394e4a37700cc8dd81f0a9cb22a401a94e4a25f0794897503f80aa014c81f54d78072143c8ce502f80aa014c81753258d364c92a62c5e103e152e62ef9140875b0eb4562504fa09e52e28a8c47b090a4292823d04704e23f1a824cfc904e24122827d151209e09bc7e94bfb8c6e19ba509ca1317f552e682290a104e23f125f4c35514f10eb61d68be891f323e461d470d98321c3453648f991f229e25f2c3ad17c9065e3258196a943005c01280b4a9273e4427b8f82a9231e7c1ed53459826152c536525f8f3e19ea55ec3b907422af2893c79f0ced44763cf8677109e48a288cd34524be2a1278bcf17090611e488c4f17a24e11dc88e4a13839a07245094841882a0064207802b0242149a419c4d50b3d1dce3058f16892f18d424b846c87bb0f7436b8337058a1dcc41988410337519c0cd837ca8ff163c3aa547b80b2081a33fc5870cfd4e8e1d483ab158d05e60858178989712cc6255041a406410251ac355146943467b890d105d2) (ReplayFast.packedGroup 6 0x181c00785a5188a358c64884db009615947a18013232e313ca478128a32f169c8cb8c42857b0af4a9951a1989e465e3578ba89e8716942d38c451ac6324426d897112e6010c257845508763b1e022802c9d872c8c3108c4c9923169c025800f1ac6010c25784550c0e16946228565188625c44b987cd0ae606c42a086df1d8d15962d3897112e61f342d28c4503324bbc26785250a56517c5ec85750b1e04245668c4f0aca215c5f893270d570b145d445658b4e163c627897112e61f342d28c4528be2b34084857525de2f64267819922f6159435584710b9a324400a8ba905aa0e6c8d08bf09923169c4b989710b4a311432b85410dbe2ea43538c4c8d57169c4b889730f9a1694622945f0d4b004c9ee40438b4e25cc4b885a5188a358c00780430d4a133c295803f08963a7a352c04b001e358c02185a712e625c42d28c450b42310c22586ab0d4a14fc29e8c91036206a40dd81390f7615cc23591a28d4b00f4025800f1ac6169c62186ab0b4a311426c897312e2465c0d8865715061a942b8846b0bb21854407c54d18991aae2d3897312e21c4c3e68c4f0c2a3b0a352c5a50b4e31144b989711886465c32b813d0096003c6b180432636136c2af924f189e1a943558c4d0c2a18847d6808f0152169c5418c43009616945668123101e04347a18cf51a0233ec00191bca49f358c02585a70b26203c6105197809616942d38c4501023b1e62686a91751010e2d3897312e21694622844500863a7c2124ec38d4a313274fc4cf29ba4cf429f877f0dce06c432b85d908d615ca741d441094a12ac23281b913221762700c1b1037250fc2b94dd38366127c2b94d9f8a7e14f40dc878709550fce95d83f29b1755442ec4d638b46169c62484af08be30d463584b7140635760629507095532466488e550a1e342a648c4f71921354e25284a70f0e351e0dc85449a57169463285a5095e3e24669ca01199b12dc6184c9189f633d2643c4a5094e1e0497a487d8ad615b43c0930290af05a4955480f8b4e2b342738a83101e04348ab8cf4906315cc0d984a69037392c2418e92903311dc23c8e5a901f120c27b84770a1e3a4c68087f9aa263a323e8d24f09491f3638b871b0bb11f2e2f284f30e520bf4a8547c9818a12aa3e3c5e31d3d1f163c3849d0a8900a600b802902451f0e00993de8f77181437185d88f67012404e80ae8d43011c05640038b4e168c001467789fe396a321c0cd005918062838d10897718c42ec44b9911a232a205c5a70b46024c315840a88bf169c2d185a518c610cc624441d8b8a194a144c45d10fa0822007c5ed001d068675a95131a2d03ce13d8e2e801f003c2f48e610bde34ec13b8db881af0114ab9407182da02ca001c8630f5621bc429845f00061072007c04b0b7a035c2f485ef0f92214c3dd885f001e3324648848508ba00ec6438cb9276632fa007c85510fe214c42f85bd0bb6169c01a8e9f0cee121422e84bb097203540078d532766351a007c0d110a6217c22e85db006a3a7c2de800f00e207b41388301034234049d98d0a801f216444b85a5001e143c18081ed00ea1542007c8530bb6216444b885d001e03cc3e541a18f9a027404d8d9e81e7206c2d287ab0b4e10ac0eb885f08ba00d474f8807080e1dc43b7819f0342068c03a81ed04e2190c17b82eb0f860a243d480f30f8a20c418882010a06153c30080958d421fda007c5a50f56169c21581d710be11742ed80351d3e201c20387710ede067c0d081a3105e1f2c03a81ed04e2190c17b82eb0f8e0c44281854f001e1a843d980950fee20643fc828904011f360c592a68f97140c2d285508f93176c3e4803511523a7c9028e828f933324648803b24091eee42c88a70f76332466284850a1208223ddc50310b2229c2ed87bb090a082442b80d51ba51eee2ed80351d3e19de6ae8e831b1603546ec423990b2225c70040d7809619dc24285bf0bb6169c2d2823900a20184281841910a621643d5885f110a229c215845d1cce082473a8e6d1cf6094c06b42398cee12142ed823910a6140c20c42399ac6035c01f823884a7145412942398c3e023a06bc677090a17bc2d380d719a6465c42a887f097219cc69542098b46333206bc677090a362c3dd8673007651f442e827b10b2229c45887e3100e01bc2ed87710b46067c0cc81a301ae1f343e487cb101e20bc40b87e904e20a2432487d103da3384287953d0b161adc0ba85b50d0a046408a903900160d5c10482388fa30c04670467780de176c3b8819903461d946ae803b1d3e3a0c6c587bb057619dc46187d101ad3a0e2418e829d3f13dc74f4ebba37e107a6b1c5031ac53a0e23b8e829ac703442ed88570906121423b8d631d063a7e20f91bf1ccd3a0e2de85e91d7e3a649d98eb49ccf168c2d286830989358e01d8d5d8bd217bc6ae48578b4e12ec42b84189a3b02740164c878b46169427b8683190e22aa666c7250b15321e8df84c48097321c0258d1d0b4616946668e670072120c24284771d863b1c74f863127663aec07684f9098e1ebc42c841f0bce4e5c6b14ccd809634742288ccd0bda169c2d28049084a110c27381471d06154402a88930f5610aaab2c5a5028e13bc2a88889110a224a9d2c89710c938a604b809d101911762d385a30c4e1172700c1470aa1220e03d87c11105321e7148ccd0b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x16942578669186212dc50084350f911cb61af94368c031f342ec84650ae10af62d2846718aa168c631859115a630c42c78c69001e14742ba897f13021a7c3b5876518ca191c25b872d1402239447380c511aa1fbc154846518fe2cb415e94490d7a1b1436e94412752180215ec76f0eca169437982bd065e526c6094c7f833e06642d2956b18260ef40ba4c6d8a2625a253bc55f12d11aa62a68a7689471a34347945888cf119c25186ef09ce1b3400744678b4a119c2d18c63095e003c25186ef09ce31b43548c310b262b4c3a68bb90222049463dc00f1a2e12149d68cf48d53168c2d28c630e2625fc4c084e70b421d6c35485f108ca30c463d8ad30b0a38f463f936717ee0ea45dc4c7f89ce53b263dc7130eb617c40af916f0d1e4f342ec9441032206ac0d6860f095531b62d185a518c61c4c00784af0ea21d3c3548c310cfe17dc94b46a99ed21a3c43e458782d21c7c1cb44a388ce169454584672892168c2d28c63001e128c5698bb9021e161c634916f279a31ec35445878b4a119c5dc8587073a0edc609920719a631922c3c7230b4a119c00794491772043c2518ad30b46318c2738b930da21a34347858728b254446188c650c8e345c0c68e40972717ac00745878b421a34347956128b231ec0c68c7e894716945dc85a50946304c1f1810d02da139c34f876b033e06643b281250d5231a41e185868d5316944bf89810b46318c2d087132652456c3c98bdd0dee0cd467544a3821a05b42d2897f1302168c63184e70ed616840cf81990eca0fac2518c690e264ca45dc8125068e31ec67586f70f2505e61a3817889471a7c2c383c3077a2e4a233c4670372128c35485a318da1b7c81646a988ce06e4273800f0dde17ac962902c8947119c2518567190212bc5b684a50abe119437386df037e16840079561199a17ac3544ccd89ce003c64885c30d9d3246209800f095e21ec7414c81894612bc23385671b3e2db63bf85371ba5159e0df81b90b4212bc3c984330a8a159c25244a388ce06e43c384a30a8521ee25d85f70cff21ec33f4929937212dc59846018b4221ec30087930ac619fe72d84851d7d1806640848519090aa6257880d0552190ca8886008b0f161c97b867e90f7120c2438e60887b19a421e84aa88cf003c257846710f624a434789698866367a494c78709ce10cc82a487b895e20c225dc4130be212ea233c4af08ce20c621984aa8d53104c34789690bb1159673084eb09fa3ad42af8ebe88cf003c2f5800f095e1594347878729f2199433484670bb1190e00785f10bee0aa4300ce9908ee39822b2c7871b3e150424e8e0088cf1994334878709ce005c0f094f712d210940f0866d0cd2003c25789871252251c25b843311f61154482808d23ae245419f81f91ae10af63b8819906a60af2154c47b090a392a0e3c4af00971de43bb95588087171c2e5843d1d05003e6b1804b0b4a12bc0218565001e071c21982a918ce1aa45dc42a9886616946328c9109522db43108b2d055254642d28bb90b4a139c3578c69291e04920e3c4af0086012c6b18565001e324425284a70f0e06e48168d2a801f15940218d63001e012c2d284af0c86071c2088433086e10d44bf8c550f9a14942958dd30aea163c2c8810918d22b4c418846508ce176443d869d0dba1804633487b8b4a25fc07c8ec6906316944bf819910ae20345fb8787288253bc99341c78c86010c6b185a5095e367c62a81c708ce51aa0e3cd63095e003c021856508aa16946cf898112fe14ac41887170a4a16445698c310b1e31a401f927716da071c255878718ca1a7425b80f925da28020e3c5a5018a071c5004831807e510425284ab08ca031406685d90c32023a321c5650086358c00785a10b4a12bc20a864308aa21ec4bf8c5509ae1354a2084a50956119c2b4855f035606fc8d1852e8c8710540218d63001e16942578433086a25fc62a87cd09aa51042ec8465095220345b681b3018a15c47a1858f0b2231a46188ad3038f071c63245658086358c00785a5095e103c2b288310c8610cc21b897f18aa135c26a8423005a510423380c91019190e20785a510f625fc62a84d709aa108c2889441190e12ac233864290f7136426789771d0520c62d284af0086358c2b2804b08a2110c6cf8c5524ee2db42d38831110e399c65f8e7500aa10ac43288970aa2051c685851f26ce21f45fb8e8b049e368a418c5a5095e010c0078d630aca012c2218d9f18aa30c43d688950a9e154437788310cd218142558c650372031425b887a906316944bf8443081e1f3441886ef084616944bf8443081e169c23284670bb2333402880cd085612ac0698dbe999b16944bf840f005a058ca8d8c690c031a9c5dc45658aca012c0078d630086180420784af088612947c484a70f0e3d0c0dc902d0b4a33346324f438b4a23ec500843309b23a0a2b2c04b001e358c0218601095e159494c887c8c03139c212804d09fe18042af85658a0e13b468540438b4e25cc4b8800f0b4a31146b1804322b2108c2218e9e8253058c01640438086169c6b1800f009612bc22a86070aca310c0948c918a0613fc2768e5b0abe3952094c5a70096003c6b18043095e115430385651886468402581290b4e003c6b18043095e115430385a5188a159462184ff0c02324426d924e8253169c02184af08aa) (ReplayFast.packedGroup 6 0x1704311476b8b96170c31146c583c63032355d1911e4d19fe98d8613166d16861f381371df215963708328893f127c72f8db704da2da224fcdb7273e365c13493971a71119e0e681cf133d0dbe1b78d5908ce4e5c7604467a5823a5424f8e5d06de3564a298cc7006a177ca5f885d0f82159468991ed08ce0dbc6ac8223048a01f40a28e208acb0dbc6ac84a18bde4b2a24fc36f27ea3562233c5ab0b5a014c02a8d8686df1594233836f0be2375413a92db1c7d0dbe1b784679b4e09a46ea436f9d8a168418084670942127c04d867f0d8a37e43b5881d03ba0dbc355476b860200dc2f287fd03e237541198451198d1b1604d86c48cff026c2508e5d0cfe37e4362c3810d574f042b2467f8b423b14233849f0aca143c18080370bca4f041b794ad03b9168625085a11a25190e2f28cd72a15168604d8567808a35a22b2cec104ee3752250ce3f04ea3752233c0ed01d6119a24fc6850d06119e6fc8e651d650f4e3cc82b90c92556c2ae419f932e2664162899483370cdc16286d70e161e54353819b11a21bca0cdc82b1072066a0bad21902ba064402292e281b302ec06c41698352476a0a7c6df0a79048e36286bd0bb1012e1f4866b0f25010e2a78555026214d2007c043001e169c2d28c451726012c56681230872053c54181678b4e310c566810d02ce1bfc3108b23175204941a58cea829f169c2d18c490b4a311434f819f03321d94267919117b22a0c0a786bf0d7a539c5d48c4f189a06c408583c32696474c46c8575260d053e2d3897112e617642d28c450b463124267919117b21f3434f876b0eca0f4c0a78c4d26962344469882b116640e4161817502d21aac5f8417592e625c43e685730ade49342ba858f0736313c5f883b10e61053e26785a10dbe1bfc0a78c7d0362462c31a857282cf169c0ba412982ce04a215ec03d1a39048e021804b1726003c15e85a70b4631242d28c4512e225cc2338c431506048c407446788463a7a091c5a70b4a311498d8bd915060f4c56685a318921b7c040933d0272310c08681230dfe33aa091c04d02450af65c980430b4e168c624897312e2012c25782bd0f9a11542d28c4526362f640078a8307a6119c36f8c4d0a9a310c01e8e9e88cf169c5418acd0b4a31142d18c490b42150c99e81a9037206ec621810d0a9a313437f918b28da33aa1e9c343067e3b0a15ec5a70b4a31142d18c490dce185499e81c7950605d6626854d1885012e02585c702e9012e02585a70086168c6248b9312e625c400787cd0bb21a3c8b68bc48097010c2d385a31892012c2c985911726003c2e686d082eb169c021800f0b463124025859317261644368404b80962e4c2d3804312e625c42d28c450b463124024842528be3a7c21c87cc8097003c02185a70b463124251815f1726169c021897312e2168c624800f184219fc40c804b0b8a45b440d404b8f9a12ec2b840438086071c15e85a512fe2604025817500861de42578c3118ca12dc50080c525350af6025800f0b4a17dc2f88c310cfe0af42908591177231ec569810b15150af62d28043001e17c42fb804b186219fc3a28c690c8631542b2864718c90aa60ea83fc8097010c2d185a5095e012c631417582ea168c25780430eee1de4007868f0b4a0aa46314175801e1a3c02187750eee16940ba93670ade51640d882bd07a6150462a8ad30b0a3ac427784eb1a224a4c72d43d380861dd4007868f02ea15bc0d887770b4a150461842bd801e1afc34887770b4a539c6348c3115a62ee45fb8589078637dc71e82c507a62f741fd832882eb12bc021800f0aea1d1415e85910d7a012c3b5819f033216946348ad31772319c1e1922d11ce1fbc0ba42bd8086003c3a28775057a16946328c6918aa1a3c2df85cd18622fcc32786470ae6159475a929309de345a15ec043001e1a3c3bc8777095e0aa62198d470955010e00784af0552010c34782bd0866354a21ec10b1761010e00785eb00850af6257843d057a29dc1544043895e0aa421e849f08ce16840218977099e25a224fc415082610443e84043a882010c74187cd0bb2119440681bf16da1e4a21ec2bd0552119c00785a3095e31b462b42bd855210cc154800f095e0af43478d9e857b12bc2d182bd130a260c154846718ae2e4ca2084ab037210f40078d9f1322145c25d867f186910f62d182bd13062614154800f095e10f424f8d53094a1a3ca20449f88660aa221ec5a30c8630d215ec2a9095e0af42198c86857b0aa4233800f0b420af40d981bf0942127cab085670efe1b9c2b784cf12ee324461342bd855212bc15e878110610af625782a9087a104c233800f0b420af421984ab2a8a133c2b48977184e21ec30042bd8d1e15bc0d881b50f8a5582154c467001e168c2d284af18c626044bf8c55057a0aa463486bf0e261b1ca20930508ca17643b7843509551dbe2d2898112fe119c62a800f055231a436386bf0b46318c25782bd0e26510498284650bb216840df9468855316946328723057a119c62a85a318c6003c2578c31096e2804062876f10fa145c154476f88ce169462a82bd11ca319461886470ede1c8c4bf89810b46318c00785a108ca12748bc867f190a17dcab085d891cb16946328c31096e280406286470e46168c631800f095e3e2425584650f0245e433f8ebf0a2e1624a2c8ad28edf)) (q (ReplayFast.packedGroup 6 0x481a1dec3bd15810ffe3d283fe926f08f410f49118ea2149a43ec5df297d210e175919c907f46ac20f483d961201f2399c2af1255175e3bf87750e0517262ff947a875f1dfc3ab430f8822104c25f8f88804353fc5c985c9061e259c0108e5d12ae030c2e080270b9e0064209841512c6194432483af04164ad442b895b22e6175c0c7883e875f2e4c2e4830f12ce258c3248e5d12ae17042e786510826105448883af10ae256c4aa845921710ebe488896712c61e5c32f894d075e2554258943d242222ec4ad88b31c4215d4399430f8b82173c3298e5d172617244ab8413291e256c4aa84590042030c01389630c9620f485c83cb1222082c95a4021861e2e4c2e48e5d12ae17042e7896300422554329864b107b104ca47895b12aa116485c91290826170413a9221202100865c985c912c60c3c2e085cf12ce19445c985c91cba255c3248413082a00841d7894d10ae256c0ce895480432e4c2e48e5d12ae009c2e78413082a44a40108265242e1e045e2883c804339745c985c912ae00ac01080270032104c20a885710fa256a41fc0270b9e104c20a8937107e3ffc8948269108641a241fc413082a09d41d79011107e253249bc0270b9e104c20a904f2172210e132883f90ae20f672f895a861f2e4c2e480270b9e104c20a830f04ca215c1e5895b172617244b38e5d12ae17042e789630ca219240c785d78826307c4aa430f9726174c01592170f02063c187815d27e10c3e5c985c9129a104c20a92170f022f144ad80c3052a07dc3bc839d128a39744ab893707a2472441e883f105e210c18789650bae1b0c4ac89550aee4aba2ebc5c10b9e194c3aa45c983a2030c2e9802b0b82009c2e7840f082a48347a18e2126b2172416a85d71bf24d6c13286cb242e1de40699273031224ea2e4cf431c4248342e985c1004e173c2078415260236dc36585c9078e099490b818901a624ee296893b12e91726061802726b2074401085cf0b92100c1fe87791692485c6fc82649e873d0c98081d10186008401385cf0b924d647b4921704ca0f1c6fc8b4907f93da60e887870ef21e343c0949b24e60c6c0c082929e87174c01580270b9e0b546fc8265242e1de40c792729bf30f1c6fc4b938032009c0584b6d97262db277cc31d043d3bbe0e9935a9d8f152c5df4ec582da1672399c6490e653b0e0e993529d83074c1e6923692eb103c2098415254242ec86690c90ab225d2759d14d227211fc8a34e958eea100a741c7a30792545491c4e5f80560084013801910fb116443e4e5d8cda104420980cf095938fe0d881a9032138f636f94f88ebf38f43af901a9c7b09bc13d90729c43057c9894e01819e45f26fcd16324e52e361af83fe96370d7c3708329035210121dec3bd15592b065568ac117192c1e58d82b9160d37de7bd8fff060244da6eacdd505fa2db26eacdd51e7a0b9c7974dd585ca0bfc7f24dd38e921cfc3c94db783aa1012390c69309c50e2e4e4838b0e412c7e954859c953f18ec1c4826692f72c5c58f8aed26162a7a407c97b101d2bde1a3833515ed18be316862f0f25369e6d38ae498ff31fc2014da7917e034c627443988721baca7b4d978d1e1b4244dc28d11364f026c3cefd0bb218cc8bf4a1595a228540888a4e9ae3056c0e881c3015245c26b4c7430e9214ba6b1cba5056a49926acc62d0c66485a6a9ca25166615345944cd3a5f62f7c6694d478b7a4f3a69cc97d07f61e4a12dc25b0cce485a695c1052321334e8bd829697032e04669833b066a2e5a68ec2f50a0a315a689c68f09c531b60648c6c9a1f1aec36085d899af3fb413b910a99a7293c1988a6e97d74bec8bd43c387862faa5a3c7a3168d2f3e87f84ed22092e065c08a5d068e2f3a666cf8709fe3e0a663c26304be18ec1cb404184860102648d2790d6d321e370832c990b016ca884c818a4252a263dc63318f531fe0d5829a98fb13bc6874c7ba782098404f829a98db11a44064c67856a07b2630d463284d315e2f393e4989f030c14d419d8962067261bc633287530ce941811498571baca464c23a1020ba47b0480f901e4022606c433097e1f225fbc3ab058a47249ab931097e7014c5f946ab8d5649aa5f9c22f276d158e31c856308e52fc664491f308dd2fa661b886497bb006c23740a1814212642374bd9843e48cc031917e97270bac17e83011ec92db65b682e905f643825b6cf7d05c63dba5b4c20b05351f5e09787d720712b4e91286ca95734eb40c84aad955a2b049d18ab8959b0f941f1939a94fb16ac96842d98d2a0b6253bc4e7024a4a82500c5f10ca527a629788eb0a55266634180ed2739264628e89838bee10924bfd04320ee0dc4841496983a206424a9cbe3152d239e5488a7909622a0a40fc077191e08b4694476788fe207a1bec76706f9239638a92148e5b0bb47ea428b81862b748bf81c30cd63eb20cdc3ab033507e63d2872c81b7097c04f89e881770afc0fc80bb0cc20a2c95880da91b3089c1148f0491a73bbc81448d18f021e343bc946923ad21e6ab394c310f121f64aa8953005921ee5f494cb14f920c6078956c9037185c30e85d890333ed40e1480f83ce25ec87282e91f0d1f462f487950c9d1f16325864d18c11aa6325864d18ed151e3e285471866152453e45478a8e1aa23e2ca751846152c61547958b8a16f4311476f8b92) (q (ReplayFast.packedGroup 6 0x1cb63968fc092b306d44ac495183ca0784643473787761cda1eac4f107a90ef61f583bc929f0e746ea48d9844a2362468c78f11a1252e389947e8fd32b7c3f44947a8f20dca49ac16112a124ce3d28b8c903f514440f490f921e05a2498c09b12f924be3328c6c925b003c6824927801e3722492c00f1c9d248e0078cbc9243003c753491f801e37c248ec00f1b4124360078d4c9217003c7544903801e3a1a47dc00f1d4523d60078e70909f0064141816924d1015e2d18056908b0cdc503482d8dc653ca3f8c5810fe105e60e681788fd318dc55547e78b0a55023ebc507229d0e7e1cf93a28fab07243f34761867621121eec7311f3a3f0c1178edc875717542e18966874f54247e6437386e61d820abc1570fa90dd6062880c86e752841b9920d06e90dde25b864b0fa50dd61ba81e503c60dcc9308377076624ca1bbc3a106eb07940f1837324c2252c1d38934861707940f0830a86e7170c2e88651130e05a40ef81e3054a413a186c1a908010c2e1af8954834b08a4783416982d207840f18add03490afe0f281e118562554aa641a5834a05a41d584c0839f41f41b8904a834b05a41d58971057e24544c3865f0b4e07940f081e329e21a6414a88fb0fd21e1c3bc8781017206cc0d5932b0736251c4a783df034a2574201935b073a24144c5893d03961e6c1ee82c520a60ddc3eb41a587be07940f081e305821e7c0e7907d209640c41b9837506160c340d24825aabe0f3a15fc16929e2088c0ef81e103c6005c4c388fb057e1fa494480b68fd323ec0b483ab096a25c2362d127109e36421d5c0cf0cda1b120b4c169124a24b43258923057217442e18653075607940ef94a103123d7c7e9907f05d224721d5c3ab0ec3077c0f18761209e1fa413489c68fd3077c0f194d31ffd1d862e185d10ca50eae0b4892307662472193c7e9108e0fba192d1351ffa0bac86e4169923a0c9c0b4891f12060c944978343075625cc3b08921058a066c81c8931105a0f34412890b02165112193c169123e0eac3b0892103ca077c0f1891d058a3f64828826920f10c960b4891f12060c9419a891c864b0c94486935d11ea24b415d836302d2247c3b0892103ca4c7c48e432582d2247c3b08921064a25e448e4325864a088c4c0891c864b088c0b4891f0ec2248448e836912f105a648181e503c230ac493816906be152c497416983ca078419383250eee05a24c2c7970c921cba4bcc2c513090eae3b08921123a0ea41d58979126125ce48e897312621a9c497898906c626024c4c91d12e624c4353892f0ec224840f281df0b8617440f08955123e0b1449686510c92435417b8fe2930b07940ef833303d23f5a4c0c90d03d21d8449081e503be0d7c48f82c51f820ad4496497392e625e6906890a92e705b4a50437d86fa0c424b5c393034e3a541ca476183ca078c09694a08e6f1e6415883f08e6b1cdc3b0873492c70f1c68d495f97d62b724a8c2cb0735253600c80ab02b525263368bde928b1824120924092830064aaa492b872e0e4c48cc63b2805241e0c588fd813a4a9a46fc4ef1f9d210601c884091a700e407688419bc6107a41ec83d2a9642dc23b90aa907b42d485f847d214d1dbe8af90a287630ec45cd47338ae615b4389859e8c9f17a4327473191b2234a2e9c7810eb1173e1e394368b8300d441e4415a1961d9c85b41ff8efe1d620aac1550afe0ee40ff4413a89644a488f847d226510460858f2c881f0cbc8ed437f8b2a14b2187c7a329350b261df9024825b0f1c4a6402ba0863f0c1389090804f0d2c1ab8bbe8043030c5b4401988221054010853f004e04b471e87b10056103c00c8907131a25242a6834312f21494293869f0212459c164898f0242250490c8951058a519c4168825288a0e7c906895e8593009c20a840f0042241c71e898d0a9a25e429285d30b8246c205ed1551f0613bc89d40218042260205dc4e91f010086013802110822b02010cb09004e388420784151582261429280bd0d3e1b0c010895f131e24ac0e9870912320e741e38951049e055c1bf883911be258c4c2898f0e1202ec39840bd804e388420784150a4a1a7c3618907130a25044c787091aae02ee4a2896a804f02f44c08ac1004e006448389890a962f144c682c9153a23f425780af12d613040c785950b2202ec72e898f130a1ccc90842c993120c3c4b9896b017a260456085c1004e173c00c864b016a194c5c9859108b2261205ec411082a14fc3d894f929fe063c3c3877f0362174c01580270b9e006405880bd242e0b2413240bda9f253fc0c78411082a14fc3b7877f0f0e06e420981b10ae625ac01384af095a15d42e78263266225444958985017a25ca3b7c40f0822115471e8027003202c4046876e979f2f3c28184eb2221307e28190a896132c244c64bc58cbe19844b98e5d125524663d2840283f31e9493940bb931a263c4a083b70042257c49581f91276074c9ad8949120e23f448c8989039612dc03a80ba972710442098415229214cc8a14b098a96241a560c9790a92241a54ec40f08221154310924292eb08a41128f0282e707240aa817292cf1bfc36549658e121e6439849638f2e26224adc23518ad25660db879287ab00ec2f3847d07aa4e124abc5e7153925563708326929b05741c944cd8b4a168c2664945931e15f44c2493b8f4a) (ReplayFast.packedGroup 6 0x16a42d58d511a6a38dc6864dc1844a3702816c5e505d654a2721c6830d0a390c6aa46298c4e18a46a491611a4d3aae2d585a91bde34d47474e638b5616a46fe8d351d6d39467ee92b312ad390e7328d2e8af715ec6d74dc592ae179c9598fdc99a3458470a4cbb8b56316c37f8c6919da05346464c69828e05246544c259bde37cc2488dec9803178c93e8fdc97ef12446214b8f8e06316a43dcdf50a6637b23f3c4b518851b6615692288b03073453c457b9a6a373a207cebd05d637d2181c87b1802299c1a78b8e82df2fdc0b685810fce15d461c8cd10b561f9c6188a7902622fdc0b68c691872197c2c0857b02de04242ba87830ef632ec20786d90f3630ec36183f70eaa0f2462985f517de4c741818e2b1bc20bac6994303877e0d8c1af8b1917aa07a418146d9877e16a461a85ab18621e0c3c48e8126ca0fdc1af83c917aa2fbc36c89c497ef1f9c6128bf71b8a30e42d68c2117fa47ec61e8a790cbe0eec15c81cd2239371661285750fce2fdc61c8cd197fa2e8453c81cd0b5630c415c85ad1842197c3c1877b076615246138e810d861d54320911c97ef1f9c2d48c350b5630c43bd81af241a19548fd8c3d17420f0472183c717de33448ed832f06be2fdc5ea4c258fce2b22207c77b035e103a2c0c7e70b5230f461a8581159105be612816f1b8a1e0c3bd85750eaa3a4466a93f71a3137160b78c2523f63462612c16f0fce15d46128e651b8a47ec5d08dfd1ca20ba47488d5e9ca337f41768ec89b8b1e0c3bd85ab0b521d544fe86c319a316ac7404c25984a16a42d691e90f0605bc3bd85751d3647ec3aa8e911a9216a42d691e904ee3712612c16f184a1f9c2d492de984b15d43c1877b1d6e47ec612875499771f9c5d04c259d22355413b8dce82df16a42d691e90fce16ac0b793971742354469a8cbb25d6334471b8c251d420c046a44e379d7a0c046aa4c258ab213d46124cd18b52340c6868cd119ed35466a88d1f19aa0bac6734d51a866380c1748d64997715d40b7852898a717342df865282df19542d485750b5606bc0db85f10e9e194c0c885cd0f2213942d485ad23d205bc6294c698fce16b4610416f8fce16a40b792df1a1905be2ba81af036e06443f385a9186a2b242ac816f1c75314e0db8575035e06443f38d031c6e05bc56447e78b5a4b0462987e71d56393474d84831d121304223845301a239bc65d8055006a13f46348d03028e01e43e0885d26aa40b2634d2c118a61f9c7558e9b0bd231a46a885cd0ca531a662992c10fce39342418e89088e39bc747853309fa3aac74d85750b5616a46318c550afe15f4292943118d21d3c9068bb91c6e0ecc60947e798a64b042d585ad088611447378cbb089a1f9c74490531a0622947478533188a12c46324c5388fa11e462984511b97114c7284c5388fa372c23c8e51088e39242408e630bd216ac2d486530b9a41cc91f8e570ab2314a839c48108fa372c73185e90ca6173432a878d20e607048bf8dbb0aea1dec2d581af21761d3c361840316b942ee2978d510a49372e960844d0fce11e4839878d038216ac0d78dcb01ce45fc32a89bb016618849068b5ca0e711f424081c1035e41cc226804901ce5222839d2cf1cc5414e2d69051828e239a816d3971a9140962f986529fcb2cd43538b329fc700446844fb98d061a1472b8e651bd53aae24484811c991f9e3f3848709023a223f3ce9b08f23aaa2bdc5a90af62b3c564857715a915ee2d4857b0fce309a7dac0c5097e49ea7b7c7a5061a15927a6cfb906023d327b4c013233d3d8e01e92e89e87184c98d4d578bde355a781c245243517ee2fd92ca9dfb0be40a289989d5303b427c84c89923179c01d84f719211b8e37181390a7d3a9e2f586ff28453a8e5d0857d17753a7e330911c9d2b0c047b14e8798560d9a738d07d21860bac7e64e5f83be078437f824a9cbb1bfc9c14e4f9ec23d3c1758f2c9c7b17c4a934e218bd61b4226bc4d7023a149a62dd119283e316a706c06928a937c630d861506f9378e15c92289bab029c31e82629b9305741e589689b434eec23986390eb5362e32f82b90c9648a26c3d00105da3f62066c0cd005935c625a89b89aaf09140f94d4d8bd6146c34786ff0d9d343e28d93888dc714f498d86e305a934162f991ce80030004005811699ff00ec11a8e0d12ad132e07684ca937b02644de4857a2da215a65ec5152475321e02680fb0a32049a2e4d4bd0b9131b6347851724692a0630481e10bd61bec8c595610c760df2307c0311501182e305860e803300646c34c61803235c25f8c0191a1d2f7e00c93149037006440d41238032048a15ec01905792f1600c8d8a8c03006430047cd80321f325c9c0191d3d1eee00c87ba825300640944b8d8032509a5b4c0192ab92c2600c91e682b700640ad46dd80321b7256fc01925592b0600c93289557006489740898032022254ec0192631281e00c8cfe939f0064a2049cb8032511a4e3c01926dd263e00c9362931b00648e5498b80323bf24c4c0192415261e00c91a291bb006446e48b7803222da41cc019240120ae00c91c0904700648f04657803245c22ecc0190cad00b600c802c86fb00642ec430382a60b141818823105620e41be49819396273a4bcd17b17e2551ca30497383d225c66a58bbe811700640458c6092cf00648c5863b0245)))) (q (q (ReplayFast.packedGroup 6 0x33c40b7836f040238c428f924484032f4465588d309da0b6c69b85e5036e516c42987ab040208fc6ba8db521fe014c8a38e35088e38e2100cbd105b634dc655945b10a6201c46984ed0bca103c6f281b711420c1c18a8d752222014c10093eb054636d2450c8a1036d3b160198053045201f25e8c2db05fa2f4469e82ff19aa103c69781b722c6214c3d591491a4633bc0088ec4a2c7103c697816f06de516c6498cd1807e33428a4c2db05fa234c762801122be43fc6a14cef847e33ba762c2fd05b60bfc66a840f1a5e05bc1b78cd183164f2a5e8c2fd05fe379c66a48d385b6222c6aa8ebd05fa38ea445c16f06de130c9f384df20e51e0e7328e028da31bfc1b642dbaac606de16d81b71c561b4470382fd05fe34cc2508cec8da30b6c1958d33081e37840db8e2b060246d4676432b8bde48820dec02304c906de16d840f1bc205bc1b787830b5606dc2f58bd10656508c62d874d0ea23a0428e8e2522c6382c0de847f19a20e62195c2db0b5216ac2078de11a6a38745e88ced09de05bc1b787890dde1b4428e93651c1600e41958d331116112c707853326aa216444b854e9117179c277816f06de16a46348ec511a50cae31091ec837b17ac34881bd0f123ae41698015065608f444546d185b616a42d5840f1bc234d470e8bd119da13bc2f5869102de0dbc368875122c6514c6348a8497a30b6c2078de102de47041b746878a424dea207c2db02de0dbc2d5840f05ce0b941718bd10d0e33b46998521252a188462d4bd197a2347a343c6ff073a1dec0d79149048a1a1a8a4c6ff02de0dbc2d58cd50a42316a207c2c305b6103c17691491c0e507472286ff048a1dec0d78686a293103c17482ed05b645247158e911a6545268a4840ea2fb466c8fb860ea293558c08482c31aa242ee0b7836f0ea216a4546c18f0b39103e16182db02de0dbc535840f19da558c6a88cd519c6063c74b82771a31103e16d840f151a12846994a8d85b605bc1b78ecf081e2a345e84ebb80224c326f3c16f276a0dba546c16f06de137c6ab8d5509da05bc1b7818d151a357c26f8d550b5216b4a5491b70a3e007469e915f1a8650b43d7885928ae330e8f48d4897a338ac6ab8d64881f05bc1b7818d1d9e137c16182eb081e52a4273851f1cd2179c01d91b7003a457c7428ebb28592a360b7836f0b524f12535c2db1c0e33c453590bb1aae34da535ccf105b6381c0b7836f0b56148437f8c5a85b729ac74882da94d706bc0de832f0f1229ac0fb832b0ef6476c3818bd094d70b6c2f791ed259608f46c682f919b10b6e0b7836f19864f9c546832f037a16ac3c485ad14d6379c8d0914905de0b6c7678e3b065614cc9358e34a29305bc1b78cc327ce29ac5468de723420bd42d585ad22fa49ac686853319f9379e11782271aaa324c299844b1a8529ae546834506960cbc3bd85ab035e476c5354cc3a32e4524661803f065e2a341a58345069a1e243bd87031bce4f2a8d0cd550a664ec26f3c16f06de1dec0d7818d080229c2661ca8d1bce324c11793b102de0dbc8cb84df1aaa0d341a5832f0ef616ac3c487031985379e17b8235199d2a368d0919702de0dbc8d88d6505e634dc0c68de72762137c6aa9149065e1dec2d587890e0614cc37891a31926053454651b1a342465c8a4816f06de379c197877b0f120bdc177926f1c8a0634381914d09ce147c73485e70076107c42e87c127c6333c8d1c03f279545362d58c5aa29345248a68e02a343379c2f5816f06de4f9c19781bd0b561e248d083292362042417a91631aaa4ec43a88149234546c61978789037a4684194816f06de46c466a91c18a4203e49bd51b18b5616b41978789037a4684195926b06521a440b7836f27ce0bbc8d891c91c42148468691c119f947260b7836f27ce16ac3a88e351c7647062998b2ca3630cbc3c481bd23420ca42f5816f06de46c43a891630a42188490951b18bd61884a1151a19bce17ac0b7836f27ce0cbc2d585ad05b6458c3a8917d24d625148d88d0d19aa33f464682dd0a6605348d08ce6a363379c16d917d128a05bc1b7832f22c61d442f593e70b560bd416f8d55276234bc63491a38a664686a118621144545f666c82f51a45379e197816f06de06f43c481f70656379c8b1919727ce1d448be82f505ba343467385eb0d221b4416a84e70a3a007467b915f0bce00ec67e883f21fd45f61978789037a07dc1958de722c605bc1b791970ea24f9c6aa8cd509de052416f8d2f0d220b5400e85eb22be508c6a186ef22f9465e8cb8d6505f233528cbc2f505ee347a6f3c32f0f1206f40fb832b05b61dec381832f0f1206f40fb832b065e1dec0d78de6a2fb43fc9d2855285b70cbc0b7836f22ce3b3c9ff8d2f05b634da8bcc2ed24e945ce01982350c8507ce2f7823d03e545c68b88039006a32328b8ccf7006232c28b1d16322e233b41778cf0a2e30bd417d8e06a2c734cc66a82f11a6d457e2d585ad228524de3048936954f052401c8aa710a1453e0a49252a29b0bdc697514985c20b746b25147845a52c28a1c607087d388e29990ff1c46482289dc335179944d62f382dd1ca144be69a8e76a17742ec72282e31c05449ea31802c986700e4619511da2160bec888cd75045232aa885ccd90452323264ccc99198243fe29991bca1bb16ac4b99264a1770bac17e8de4a0e7) (ReplayFast.packedGroup 6 0x32a40ce8d3318d200cc09087dd1c1620ec3de87df112a387407684ef022d22560b7836f0ef616ac3c493e70a222e3a41dc03302de0dbc7628d7300aa01e4068844d0bda38648ac883b0a2214cc70e47dd824205bc1b785e72a5e38749f38e651c56154c6f045b38b6633b23dcc03304524daa2d9c16f06de0674699877b0b561e242d98c5b0e063b3c703816f06de09ec6a28e248b6705bc1b784df1c3a06746998ca9006604842d584e70a42147c7158e0b0d06352c8ce45538bc645e20cec19d0b5604846a544cb8bc6494a0cec7892ac61dec0ce870302422efa206cccf198213dc658419d833a16ac62d840d1976188494a445b829a10360908a4c833b05bc1b793e72ac6148428e9171081a32a46468cb1198205240ce440d82de0dbc28e852122e2139c9f39563024216a42d685531c3a382c676840d18d203b408b92530fb61f7c2d985b10bbe221442c8ea90996389442885331a4a35cc70a805308b61ea22a9c16f06de1474290917109ce4f9c2a98d0d1cae05143dc8bf3280e4f0c11b8dce8f7305bc1b793e7024216a43de87c10fbe217408a919b02da177c2ce874d1d6d154e0b7836f0a3a14848b884e70aa61ee411781210b5216b40a68bf326d21edc3de87c10f561f7c42e90ff1d5e107c67e85df088e34646838d2508ee340a3dcd56302de0dbc290851d22e205bc1b785210aa604842d585ad029a067466c926b19fa14cc525419d89ce04842d587890b5a03b47579253154e1f6c2d888850996291c6a58bbf26ca294c0ce8a4e8aa705bc1b7851d0a42139c0908cf7028a3abc3ee87b9112a2fcc9c593fb0aa52a2e3e0860e91a705bc8d6836e9117173423a4865824216ac4b8440f8b8e1b3a204c1211962467466741b7824236ec8ce8dde824306dcab1812084a339946c942018b5616a46518d35198106be0b78e9d06dd04864458201024209440d79073081235946a18c9319aa13b40a384430a562a12204c1af04a2048444582010b5616b45ee840924d6110c46d852b18b618845428b29028e442a204c20119fa0c0474241af84a206bc0b7836f031a3aec207915f236a37b2128c88b040206bc20782511bea46d4839425182423284128888b151614cc10081af02de0dbc87f8865031a3544593840917ba01542158491089a234a5eec201199e0c04646486584a243fc4458ca1151606bc0db840f02de0dbc43294a91d76147c6f58cef1af5219612890ff111604846508a8b0a6608040db8d51164e11344698409092210ac028805510c910260db85a90b5a10241808cd91a062f746774409840216a42d6840917ba3a82593c2011cd20c0467b48d391a6341a545c533040216ac20b84eb151614ac62d862103d22c9a545c4eb00764d54429888521fe14cc0d7816f06de063475d84090d06132407491b690cb33bc64c4409840206dc2078e0319de3632128cca1024206bc0b7836f0f56214c12894a91956139c10142518a66328409082010b5635441288d1f199e051c545425190ca1ebc29981af036e1e340e083010bca1a0c2768c8d099203a41288cd9062a08fc16894192465094602a88690f6a219c0eb84090bfe08a43fa82050c4a0a0c12890f119b932ae43487b510ce075c2048201035e06dc207816f06de0634a548ebb0a3e39a46588deb0bca1a0c02a8cef1af617fc11487f5040a1894141825121e2366a650c88b040206bc0b7836f1aca390c6aa853309da328469e8cab10ca1ebc26480ed19aa147ca544cab8242324c02a888b1aaa14cc2078d2f035e06dc3c681c121fe10bc69185fd062a08fc677821b003a53a48bf4ca18242324c4458d550a66103c69782011aca390c0d781b702de0dbca2d88530f56221487f8ea91a463354677818d1d752f461198dba90f74ff487f42db80660b6c9aa412190f62f4410081b7024235448398d1f19aa13b422588a119fa336402c85ff08a233dc01d94b326a904864458201035e103c0b7836f031a00fca5481212796139c28f80e91c0634bc6fa8deb0d061794650487b911606bc207816f06de32ac0c6803f2796112c43d4cab97a208048398533089633f25e8c88b0402042471b844b08a214ac5e885331d0a0c046a14bd18402222c71b84ef0b563152469c20111a529ae2d5926491a73ab41808d4e85b747dc7624201a17606be5e8820102de0dbc0db82db14d65074753874d11a6147427381af0896222c655803705f638ec71a8e3121fe179c41f4cab9aaa350c6af8d3d21fe177c01c883e97a306dc0d782db14d6507445094111a4529ae100816f06de234c28e852109ce06bc22581b705b6222c2078cd519fa34346738cf70076179c20f88530f5643fc4508cd891a708040db86ff229906be10082db036e103c0b7836f035e32ac6498ca305f61a4464685211cb906be10082db036e103c0b7836f0b5616a42d686ff0bd606bc6978ea724261d3428e8d5f1a7a3a0423f8cc2835f08042f581b70dfe05bc1b781af044608cc469852124ba4472469c5eb036e1bfc20792131b5d06be10085eb036e1bfc207816f06de06bc0848521242629ac9bc827b1bf906be0db82010dfe1e340e0877b0b5606bc932823f08060a6c5ae8db505f6338a100c2db0402359472282751bbd08065e8840f1bca0b6c69b830119e205bc1b78cd10401228602f8cee84032f4416d8d370602)) (q (ReplayFast.packedGroup 6 0x39bc75790ff285a38546c088a11bdd010609082010072003427c841b10ba1f8c08b844b00c2088c75781af1c1e1bfc02090dd1a8506be100800d09f200e420d8853110a217c3d584090a6612440048ea8801b015c08b844b040200e42048417024205bc1b781dd035e177c90288530f56217c960825127ce39dc7478491113a189c004837b1b06103400689451bea0c5470e8d3f229d09469608201007210240d7920510a6015c0ee8ea11d7a09443c141af80ae05bc1b781af00ae0774100842d1d7a3994701825110a62142128c0eb0812015c08b844b1d0a124409087ab103a217c44e80091b1a0944163442d80ae077408b844b081205bc1b793e71cee3adc24884c910a61eac42f8009085a10346fa40098b6e16d400444c982de0dbc3a6805703ba080401c841b09ce234a206c0eb022e112c73b840902421eac40e889d058e360c128c30712890776204820102de0dbc2428477035f4b0420693e71d1d015e20482010992015c23b92c1035e3aaa02bc0570402178c01c850f083e214c42f87ab0b5a045c22580610446102409085a9085a06bc7318ded1a4a17a475581dd113a09446b681e30c6618241be868129ae1bbc92e442d8f5616b408b844b00c210242d585a9058634d47318e771a4a3aac44e8d8300be33bc70e8dcf0462514c6aa40578402178c01c850f083e214c42f81170896132402b81af2582077620484af0b5616a47558e11184a124489741af8402178c01c850f083e21644588853103a217409086850aa603aca1a94d707be156a02bc2010bc600e4287841f10b222c442e87e310a62074090816f00ae1a142a980eb08c2077435b81c50f9d015e26482010bc600e4287841f10b222c4429885f0f56045c2258409024209448b08eab0c4e06bc35b85b500ae1244004c37b001210b20d7c4c902de0dbc3938895031e06ba264c2010bc600e4287841f10a6221409086832a5e1324754425184a23692206c5a90b5a3b246928ea080c301843bd820110a2102408b85ad081901863bd8409022e16b4030840d83b2091ca9d41d98812080423b84850b5216b46af8d251a91018608b806103b21bbca29840c83b3018408b81d9081a091c58e440d90a61eac3bd816f06de35949f38d55022e112c6a185ab24ca43fc1208d2283b3018442e87e30ef6080401c812102de0dbc0ec8d6527ce1bfc6aa8eaf1a65076608b82470b5a54ec204406180c20676a29811680c31dec03080570402178c4298407022e390c2068d5f0c521e241208d2303b206723c4c12104021dec72194d70dde29aa206c77b0f56102408b85a90b5a34946a48491113a348c1208b1480c3018408b40579906080428785e30d3e2164458885d0fc6214c40e80390242103473b8e651bda1a142a9805724e2535a3bdc1210402255c401885b0072102490281ed0ef611dc9608e9a8ef716b42d4816f06de349409082010812315c0f684e70a1e11dc6a28ea08b37091c925440d8402143c01c8109082e04840b7836f0b52130c8c9950b0a56166a204c11708a6103420485331d4a1024100812102de0dbc9f384df1cca3ab46f98d070d0a154c264c54b29ad103608b844b1ce6114c08b4409822e114c206840925823a2222cc05f0482499a206c1210b5616b45d34409881204842d58b9e881304842d585a908b22eda100c20108a2045a100c1210b5a2ea408b8dcb022e0804724806180c2457a100c491258239320cec5ff0fed045e1008117081a32c208bc201022e0cbc0b7836f0ef616ac3c48417033a333c38186f118b6102426f883a833b067401d8201022e04840b7836f27ce3304275935510ba1f8c7578c8d0a42291a206c16f06de4eb41008117065e1dec2d58789199e1c0c2648c5a881308046678cc1081a1a0c204445b8d063242100c45b022d067608b819d08b6324a0dbcc67056612f208bc117036e1f74432819d192616ac4478c8d0a0e00dc88c8c59118e1a143418200918f067464985e502421ad4466880503e20ad464f488f90ca223a204c19d192632c401d8408911f05bc1b784df198213b45234865833a324c090816f06de139c3ee869f099232c401d8c571076137c660868308121bbc0ce8c930b5625ca41dc19d1926139c34f84c9196200ec9aa88591162214c40e885d18f2323429584c304021a142a984090ab7015c93844c9833a324c2f284e702de0dbc28f8511191a330401b868301da156c2648533088632d22adc4e7024205bc1b785a9111e22143f188c72326156ca8547dd999e1bfc43241b7822e06dc43245b38b7e188a2bdc16f06de355426f8cd4836f1bbc09086ff0c361f7401985b3107606dc2f2857b1f721ad4466880517a207c22bdc6ef0dfe00cc2bd48959c7639946f241b7806604840db8e68907705bc1b78d3f107639a468f84eb09be3af241dcd3f02de0dbc28184ed19ee137c72b45b38fba113422185b31d5a20ec8298d1e8b6705bc1b788950b661a0c41d8a470a223a948298d0c948f04845d8489582de0dbc27392448b671794019812102de0dbc35a88cb113220ec44a85b31a1a14445d84895824222540a38998912b33f4299854e907705bc94c836e8fbb0674090816f06de359472185b319aa137c6aa84ed2a56379c69e45b38242051c526457b824206de62b82330b5616a46ef81b70d0a1a0c2bd41178b66) (q (ReplayFast.packedGroup 6 0x140c3679136976f41a477f902320c2314c02985e727d6139c28186cf20d520de13b8275010620dc5728223047e27b40688a6b1baa4b5c8948f21225a40f4019835980a601ec3db87c10f56217444e912308860d6488f4a6b84ee09a413a906912363bfc811803300a601ec3db87c10f56217451c906123a2110c832889d20c528e6a3e847723a2419241bc249167e26ba1acc47728f9022601e94888107020c1ac8a3906b20aa459f408386b20aa4044808314d62cfc96b8277106e3c8259fc08d15c929a617c9000811302241ac808d14d228e60418ee3055228e45354a69810609a40448a6b06b2023477f8837855228e2041c08906b20aa41358275010629ac0468a391db50de62ad80b086b327b491580b281074b3c041808993760aa457240838136097ca0185c52a1a29ac13a8279176e37541f6862106f20344154808304963bac0448011008a088479d830705e205141ac88370f7e01fa044c27904ea40441f68089018208440358067095a402c534837b016929a60729015092230245e4834314d102261b9802d04420584165892a8107026c12f940306e600f40418089167e24aa1bcc09b290a0de259fcb1d14a10de65e8809b04be500c2e2827904ea356c535837304963bac59f8379028a3cec953804502f624ac4328b1d09252cfe04d827904ea356c1f681a90356080479d82f1167d2f4604d827904ea29ac91592a70c1a3cec77582f1028a26541518a2c9473053451c4bb7845608dc7d484591dd529ae535827504d609e47d792d71fdd2e9e07c802c94d73f9c134827720ae4b5c87c472b8e4a1cac851472d94d61cb25cfc5f70a2e365a5c7c8230ea92db617a82f91fa92d8617a8fcc964f145c29f4b1d859609740164b15825215ba57cc74108112a9e3e6856a8fb703b47578533285e1f6a540c0fd0281254e5f18f0112a529ae1808c2294a741248594a4b9fa2413413890ca948f179401b8d2c931b176429f4061824601824c3cfed2116089481d4973845608c47d243a7a0e20e9a4b3c3b505a9250e3e6857091db1c4c0b54121824214a2469c2fb05fa3d82463cfc305e23cb20b2c16502c200b2450c145046e5392206c40d2671226e7928895a2a242e423b90ac911f2db46c38f329107095c0b292c322fd21fe1c088f090cb019c031819c8d37041434d8b3c90633ffc41882e91142437a418c039083e214c40e8945060e0c5441890de90ab4d7c09b84e49077179ca1448398bee553a40cd1371bee143c62b47f78bc64a1a3f1c50f0fc63dea230c50f08c24874a3847e389ee14248989513226504e62a08139024d1f7601f81c08fab1f543ee8f930a123e023eec4f109e63e1a3ead4931f2d1f3e38a83c90eb11e4e051819c8f1b11c423786390add1e26072836e8f0706740ad81c08ef71dec0a681471e611dee77081491d9500260048e0c8e43002497446b780123d8a34ac0091501182e004860a8d2700244b3462f8012250a314c0091135189e004862e8b6f002439045ad8012374a2d5c0091a7116a60048c608b43002440c40db8012036a16cc00905b10a2e004828a80970024025459b801216822bdc009289d156e0048b6089bf002434944c980125582249c0091e6910b60048492882f00248ad440d8012439a204c00928d10ed6004869486f70024999436f80122632193c009267d0a4e004898684a300241494201801223b20eec0092479076600491fe8393002441c41c38012462a0e0c009230506de0049180835f00243c9419d8012070a0b7c1c9076a0c9c3ea412180121a4c8074117944a2be459440618dba1c0a02bc00902f6460a020c49100aa220c25e400d801218dc4b34009801200342048201022e0484960844b0082340c67e8477092201840f6805728f90186006811728a63352020c16f06de16a427394088013045c225816f06de4b04020806109be080401d803d02421e3462b935510a620740048e77035e35f40f0805f128a11641838831033a37b20d7c11708963702004c041040200ec9aa8853103a1eac0b7836f2582018426f80091d1e06bc87f8d80835f05bc1b784df25823a3c08b803d02421e340f0805f128a116418388311bde067607c912680130104100803b26aa214c42f87ab02de0dbc96080610316045c01e840908ee124444e8e1100124d346b340098812080423b804100764d54429885f0f561244004885510fe20749608061022e1e340e0845922fe045c4a2830700be07840b7836f031600f420482010242026c8c3802d01a203a407c84bd058e319c6d740618402179c0068409022e0484681844b08ee33f47288fdd0922015e42a887f036e338a020c00d0402045c02085df0bc6015c66a859b1a31015e08b816f06de062c02b824724964a54764405782de0dbc6af8e971ac9010608b844b258200f40068409040204843c68041128a1164183805703b2350c6a48cd50af610642488853103a217c4188e111a5e349c07c809b1719015e08b824123d9010608b844b00ae01040ce8d4280af06746914041a5820674204820103b2352420c91ab11390036960820100ae045c2258409001a3a847428477035d003600680ed040213e401c8409022e04840b7836f0082121423b8e9b0b363a5c0ec816d28424d52020c201001a13e408b844b0072048420d885310ba1eac44287e30082) (ReplayFast.packedGroup 6 0xad425e42018bd218244a282410c4624ccaa440ad80f62c2c3db85af1ca50146020837304ea09a413b805120d202b40618201207a0a6c112805b0d92262a405caab072d1b26061829b0f02026ca37903d01a21b2488f8049089a114415080e71e420e5c0e88691279644dc6fb95008d93026c81e92fb01a20a0c2f3803b0d923c840298b0b00f61edc669880722521ffc23b9123088e44b2364c0e3089644b489187ff1016219c44e88188403010405680c304ee09d4134805120d2026c100911f009211342288b3e84030a3c06883e904023c8445786c90bce111c891805527d6140c28284eb226e3dec89886951a1d1b2610088af1e42030c15080e703a244b42f3828f0186026c364930f101a12ac12c806b016a4754022871f1ef60e5c68e8cef21f120668bd91288d93034404d80b522f601148948f7b08ee53ea100c5e7051e030c04d83e9007a017c0708b8d06de0c9c7bd9131103213e4118883121f102b613b827504d201448348041050602b481e82250402113488f80891e4200ec22391230ffe480c40587bf10b63b142a49354840344b4100903d044a026c2f380891e42014c06a8b0b08ee334c89440ad87d20a345aa8f21115e02b4226911f0bce111c89180550166019c8be8f7a815b0a341478b55115e3c841f4912d015a08065f1911e815b0354056809b08ee120c05991292266019c31e91d5245e45942b19443040216441cb86950bd61b22056c5e7013607b4a7280ad00ce2dd25aac03d0482492259fd4b501cd2ce60228af38f1226f4432481989f2315c41882f521f1080640c8f7a80cf026c100818300ce0dba056c0ad254e00547bd8df705ea0ba487c942521bd2ad6287830118ad29ae87d83011ee11b4e78b86d2947303e44b3487d95d60ae457946d3a25611f48924629813630dc14783e906e600f4070808b02c218a432b80fd1f5a48e48fc43a38dba0722142c7a10e0501469678050840b12b426040518bd2010402880959ab2194a028c5e904ea01048f98269012a41842608050812b020ca82946280a3246c1348275008247cc9ec90650bce28e423b88530f56025477f823301aa29ac58594e50c12014402a9063029a415c11f8b49117e22b458d8f26812b09a413a844b20c6227481189450482182445f89331159020e02480b0808321f40688b3f012a020c10281d50fe6100c3808285008209ac13c8eeb1f7a3754a01809b04be40442e68795044608fc7d48b391a8e014c226901f200e178c28193ea808302541428083040a21f40ea84030e02034459f8ee31ffe09b47d88dd52806026c12f8ff70b9a1e54111823f06ba3e840298041089a2afc7f940419dc603441508ff9125619cc23d86d3156a3ccc7f98031088601047fa4285840a2edc43e420590fa034459f809501062b94111823f0c4208141d1826b04f23bac7de8fa91ab63754a01809b04be014c80885cd1672113422380df01ca401c8058285006a2d6c03d87b70f821eac42e91bd21fe516c2989019203e0c9c289923496733bac7d4805306e6405460e82a112562f7480380490886402c795889d005a21a407c87c10c1e3cea1d1c205012a3ffc1368fb11baa3fdc1d1844d1fe611fc14243a3812a08147ff826d1f6237547fb8ff908f60a12102c09510fa2b94041823f0446034459f92d7040a09ac76d8f9b00a60e8c226865506b2474414280351f6e11f403d8fbb0f821d3442e945b1f7d0e8e04a887d15ca4b5c59f820504d6188406982a112362ce47d9844325d647442528655050a3edc918847917f23eec15c859507452ce696b91d11f6e11dc142cb6305720a945aa4205812a21f496b862101a6020c11f822301a22cfc7718fa11f62014c1428205089a111c1ac8ff5006a5012102cff9040a3fcc22191d1094a1f8c5b2420580a600d403d87b70f82201c42e82050b5e22a423b91d11fed21f659f8095010626ec111823f0c422f4443e826b04f23bac7de8fa91baa500c02990110b9a2f8c803803517ba4054223900b16720a8c15d8b6e9673014c03d8a050f6e0a9459c4bdd81aa2f725f1c04929112f7601a847700f62c2c3e085e310ba407c20d84e7270521f65e889bb010608fc1118b3f012a3b8c7d08fff00a609b47d88dd51fee2f747fc844d088e3fcc7fa847f10fa2ad442982a316712f7606a867314092f465e489ec967f0254041824917ba09ac13c8bd1167e07543f984030e021e543e8949c97bb020c124809517a22cfc0ea87f308061c043e887951ffe500ca694b3f967e2f460418249137520de7ff826d01123ec23f1cff709223fd21accff304d63eca04ac27704d209d4041883717ba088c1248363047e187c1ac844d088e2f4488f912320d23c8481e85e700aa17fca0185cd012a03443f993eb0d96140c89b409584d209dc13a9069280618944c08095226e2b646a340958bce101c0eb87e328b6315c04a885286b32f74041823f0492088c13b827514d6375496b9129225a3c8481e803301aa0d62535c26904ea246c77f80d514d52f76041883707c62f74a8694030b8a16f431d81d90c452f76041883704ee09a413a9069137607543f9840323f21c044564bd1976e2f268b480b2976f1fcc32a483784ee09a413a8083106e2b941118249047e187c310844d088e27b40688bb725ae500c790911f0b9a40fc2f393eb09ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22bc91049b789be268619392349337266c285850d2209266e880850f2229265628285070a0244fa374c1410fd11b9637486e506f926265d282bb12c334544cf408981120a5a499d04122892106420899491ef258447b491b9c3602c40a0855a91e718e40d748378d760f62140c281057220da475c2e921a92376024934c915f16f4a1d46fd8dee1bf40d748a198f60a5a440c63306f92146011814090830aec5274837857627aa338c041073a0aec3cd867113b627844e28a029063041c4274819870e0672405cad1142a2a123ffcd61242d1f8e3a0874b035d1f7e1a18a6c8e6706b40df80e68233382408c46d3a1e643d423b90f680830cac02046c98136331a314c6111df1176e2ed82b91341176e4cd82bb14dd12f60fb8077076a0c8c313837c885f54d4583435986aa2fe213cc7330b3109b678b86d3223509ae11e91ec8403417482c847d20b5061e0fb8077033a195c24941158f421d5a089c21f02b6035632b819c815b541414b4079836606ac0c84067830e05fc0ce40518162522c05a40418402010403394a700a2012405880b501860452028c04100ce529c100805100f2044c05980b102da01141ac80ad1dc63e8411687e2815b010403394a7022601e466992fb040201441418279200e3bac7d49011015a130480a40ad845a11dc06a803500a602b2089c0790082019c97d820100a20a0c06880c30536034c4af811304f23b8c7f98fa11fee014c1168abe8227401c7758fa900a608b401a807b0f6e1884403953b0ffe54dc80a407980ce01041b98c530bd2194c31988dc80cf0804028804100ce030c03c8049022609ac7ff826d085e3ec2135c0490082030c100805104d609e47de842f813602d408ac1d1089a039a089cd59204901e6020806701860344100805107d212f403c8ee31ffe3fcc1368fb10226045425f83ed22f60d647fb847f028e29ea08ac06701a201e402884bd1ffe3fcc089826d1f62026c1008ee30082030c8ef80e71ff2074424280b517fe0114158807f06b1044e2ef805104023b8c3258673056a2c2c7fc8055088e3fd203cc4bd0082019c06180d1040201441f4826b04f23ef47759007051e00d4089811507da0d64223900b028e015403c87b70f821eac42e945b2336407c2d78695085e14c45d243ed81ca2ce208ac11304f212f4028826b1f7a026c80382010082019c06182a123be039c80a81d1016a4ce408a804508ee120c808901b245e158c1cb8cef1fde1dec1f68a6e8227014425e8279200e0804775803504d63ef404d804100ce030c06883e906e60ad42ed816d03a202ac07384bf22f62bcc1ac8447201601fc282814716b64f540bf87bd10ca1f7c01680e90225176e15a82b900a212f413c900704023bac01a826b1f7a026c020806701a202d43c8804506b2176c25f917b088e402c03f8505028e01545ad93d527d61edc2d785e30f5610bc80f85310a6640642898cb68bb73bac8ef814714d912f6020806708eb356496642b381860fa4055815d24320dec4c4886504eb1764540411595960ee45ff40678082019c08a8be309790456033820100a201041f480b302da09d43648359088e11d41598629051e522401787e304f23bac803900b0a0a051c3da93d50bb6178c3de901f0fbe1a5408a925d05e208fc7f747e39dc63ffc7f985df0f6911d603380410d92111c13a8359016605b4100805107d211d4314828f291200bc3f182791dd6401c8058505028e015403c87bd0f821f7c42e811528b6466c178901f0bb63fbc34a87fb847e49723f1cfff1fe6192c23f864d09123fdc50694431ff91b2602286c88f6b14140a3919b108221740058a8a8c5312f4020435980a23cec13c8f3284eb019c02083731792314c45f820f097a0a342f4801880cf01040598067009202c4a31877901a649cc31088be80cf02cc13a820100a201041f4835904d609e480a8fbd1dd6401c04d828d2912035403380111e7611d423b84832022406c31e922f23aa459447585630b2240641cb84f919de48ac15b447593ea0ae415a89e5136e08fc9154359816609d40288ff91ffe0d642428ff286b301441008ee300820fa413a8fff04da3ec414680671e66026c7fc80d51fe6177c4508fe7047e461445f81d324e60dec3d2879504c901fe0a3885123ee01fa13ad2cf123601043fd91f327b20144a31808306b2080423a826b1f6e09d476d4475a7b23b8c7fb827581aa11dc4f9420180821ed401e804106e60804a53847501860214990802d02c209d223ac041040223ca13ac37326420a6c3c0805b072e0b3c4c5420184ea09e401e805100820fa41b9805f0fc6030c070808d089649dc100809b0c5200b480a900b064e11d4808849110160ad4591480b964a0ac460387f317560f0462847e3807a5224100c27504f209ac028804123e63ef4100891a84eb09d402087b581c600f4364d489097b47cc260427580a209d47ff826d1f62026c01e804106e612f436480c301c20214990829b005a05843c0880a8d93014413a8836897b014413a8fff04da3ec404d8ff90ce600f402083e906e6017c146802d089625145aa92771fea4c6c32b80e126120c9c76f8ffb0fc6311a23ac09b0c7a48bc42b847484eb01447fc8041050611442258ff324ee3fd49ec8ff70fc611dc13a82011f4109d644e886910c61ed444087ff0566) (ReplayFast.packedGroup 6 0x485c18e85aa906720cc2ce471d8e3a1c646f8480f87c6026ca8685aa8fff0144439470b95f222b2335c40923ad10be04292a4870f28dc98b8b70853f195c1b4421f96061c2c59a417782ee0144aab879529361de40ea83e30082087c0618a0d0536518c1328609070e0e040ce8b3f1f59087e0bb80512aae1e5418787d123da500c4ef829f01c6087a14fc1772aae014418787d10f2a500c8f6907103aa526c3bc8fb5053e54ea10fca33046e053450b417782ee030c1f48051121e47b4020821f03a202a40c7818902fa02ac0ce82a50cae0a6c97d932112be2b7402d9505085e0e0443e866b2a9223ac66b8277089a2d6a335cb81056a238a10fc17708ea05dc0618051121e47b43ff80e3088e4ce4407921715ba277c519877900b6034c3358667043e08dc030931b022d203e02089310136203c30489f1043e4c6c4228d62901f243c14d8da70f0e1de402d880e8fff05dc028890f00821ffc01e934d242e1e1c3bc805b01a6203e4c588370e051ffe0bb805123da1ffc8f9954920e11ffe99c8051008224c404d80b500921ffc30489f1043e203c422cb2507b1203e020879516aa09923ffc051085e05dc06180e723da4bec4af889f2a923c8c66b823711c50a963048865022505de5728051808201440b5c18916150146028816b22d201449ae80d302ee08fc627816b06ba01041ce87ff07ae1d4c3a7880f089a14bca4c82a515522d445b58a3716862dc45a581c51089203e3c8816b008201440bb87ff07ae1d043a7875303aa4d7406982491f6a4f6411f8c4f07f60f8c1508c1d0ae22734024852f0b6e203a3ffc16b00a24c8c020416b80a24d740698177047e313c1ae8041049209140b5920d078e4ddc51344df8bc6179ca5c901e87370e6c38c89ea892717ac26486ca82d701449ae80d302ee08fc627835d00820fec124824503aa0f8c249937707ae28cc47b81471212254c22686190c3e3ed44118791035e05ac3a884c90d9e149c376837d099e1ffa0b5c3e3104606bc0ea87551336137c376837d0a7618fc2af816a933714ac46d8a8492a705dc1228249146623dc0a3805103aa0f8c1508c1d20e25134473449380a24d740698177047e313c124824500820f245178493089a010402883c926ba034c0bb823f189e0d741fd83e31262026c2d59403070e10242e68d47179a1bb429d852b101d124e0288177049209140ea83e305423074a268493146623dc8289070921305a41528908892701440ea81770492039c06083e3183a156c150804107924d74069823f189e0d741fd81e3126216aca018dd5070210242e68d470dda124c0168049255211542ce85370a5e203e46d9499054a2daa249c10709a6124ca4c47ffa3d218fa0bbc05126ba034c0ea83e300820c3c0bb80c329e24c045068c4f28c608f44a2820d23be1ffc226880f02fa0f1c055819d287600b46a380ff0a56236c6048a84901f05dc028930126ba034c627894523be113402081d50ffe0834107823d141a53c4061949b0eee0c3c1f183d704b20e1c0ce879102823024549861f088e0df429e94dd09b21a3c2cf8a851bf6203c4cd8f72901f1bc43efc9951f2d05de0468051061e0cac32a8c0902ed124e1528b6b146e15345b8448b9e6e203c9a38b0487db182424940958c4e194a028c0510bd2025458442b9808a26f208dc1450235014604686211612034c627823f047a485c06183e900a20fb46048a6d05722a42028cb0901a6313c105823f047a518c028804518121f7c66b88e72aa6122c5d247df92a60ae43ef4c098ef609dc4f09348980f500c1d34bff851e092a5bbc7870ef21c0a5b7cd2b23312d4ea1c81c890331c641cd40db9032036a0fdd40f03f52d363a785f1168b189c3284b09a9920ae41528b58952f02a45844a4f869e26b2130c63b04c128f6548810b15ad28ee38f900293bf277c82f82691fdd277e13b89de9463461c04d83c704bd246e0c2891a93c700f4a6086b693bb17c49e849cd8ab602d2428c01b10a109861c482609387137c91a42a38336270c4f182a316a5270e15d82a5138527064e089dc937f2ddc15d82a5139921ce439829f856a0a7a4c9d4cd05760a944c949ad937e2d124d3c9a7168a533408589ac93bb27741518b4c934f0aec15289a6853f0a7c5b74a2791ee28cc0a38a27054a2a6454b8a65149e066c52e4a27944e28b2517c655146623dc0a38176944f28ec5178a3d033628c250bca17144d2f76432821890e721cc598416b979a156c0b54bd18efe0e141964a33946609dca6a4bb7a77a06ac5db4bcd81ca037c0ce4bb7a98e1714249406380822edc3d1874107d20a5c8bf8063160d2ede8fc8c852ad12eae031821e972f0f1c059429987d2030c56e81d505320a2c5c6c011296d2bce57982b524b52dd67f88fd705da3cc25b2d2fb09812d8e055811291d73fbc4758f7496ab0e0459fd1991ac52ce61ec8040964b1e8420b4b0b8f2246da43ec87d05620ad45cb4b0186762c02583c1dd043d2bce4dc82bb16612b4618e81ae8dc7470c371450b8a161f52565c7d50a1e495a53ecb95227629b2373ca7d0dce0df255fd0e305d23e12555c5cd04c92a2e6058a6d0a92304a3efcbcd0fbe306250ac69d064e13440a04a0da42e1de4a4d49f5a5460e6c4f5c71d06f927961f4860b23e127860a681491da9276e0239488915f)) (q (ReplayFast.packedGroup 6 0x299e2b98511128529961a78c0e94bb0d241a38a8694af42442429084949f29f45278a4d0662296a527c33b068e2dfa51ec3a317e20a9a519c47f220d28c6080819c82f305e4578422b94ce0ce452b422780ee089c1158d2892e725cc03b4933926629ca515cb0114550fce2c2858918b9066e57d8b3515e22ccc0cd8b0287871e641f943b187622e121cfc39f0785176e2ed81ae945f17642a0418183022c7c2974a278146099a02dc05b1e1a40cc1148fd0942f495c56592630fa928262938327141516de19385b6930f0d54a6546e78dce06ba396c1090e5923663988fc31dc208b47cf41a59f8a069481547318e62236411982311de125ce6d882251a6123ae4c3897311d527ae4ef83d693c7226c74049df815202ac016405b80b63bdc1128ee893b304f454b49c187b2420a4dfc4c9270526f638981ae93771e043ad49ad8f3a0fc2412c82507b108be03b89ad045e089c64749ad80ee32941148d30934f07dc10d81dd80ee07723d8cc2b0c261ec2090c3e702423d0c61549a38f321cbc95c93369337411484a909b2056425c23b9098932f0b341b24129825215b24c9c269155e0eec55b494d86e625340c8498987420ee455d497b815202ac4bd49819c0a36541378d3082c30e640b08967072925ee1f38657005a0674080832c92bf21440ce4953907a309a499cb13067e2f4a0c0c52f0a5606042b0859c92232cbc2bf8aa2921f16245514353804e0d4c1a2834d14e10d4e5df835706a6290a484d0852112423c83b908d07aa3f0a47bcfcd214e3d648458d1d11d73f3481882272115238e8dd8fc6917f0f940ce489f91ae3c2244ed043211640a4844908708ee421243ec1b7064e14aa439c04120423e72430c0311df921162f3822929b121060209508906f176432b85da88ef11dc315c62b01261244430889c8fff014c114952481a70104069470b8c7606ba372d0831f8609ec84846a1943228741a48a2881a7034c856467180823bea30ec0411b1e375c1388d288bb7181437645ab8b2a14ba23acf530602428a152c0411b1e09bc69442a380823f0c1379042853301047e6826f209509a61d983bf07822b1a069c041208d00ae020802a815b00e479640898bc254b2031c31f06cd01460a4814d1d9901060208051011217a405689bb117e0a6430e80d306be541403140d38c3a02b4028804101120a6445f89bb0f4a476c0d5917f0f0e32143a78702815b02240698269048217a430e80ac84d3188402880d30492010404485e90ce2514c4c084750896262498d89c10546332c13442a380a226b415189a681a702242f480410c42034c2ed82a50b5608fc14b88a107924db22d5c5db054a1884069861d22fe06ac8ed87a30caa0222152c5db0c4201444c085ab06ba27044d682a3054916ae310832b0b5509a67a582691e6116ae0208051011217a43388981132626b4665834f0b5519c6338936c8bb71884069832b00a201044f685db0c3a45fc14b80c7047e082c4ec940f0b5519c695f83c913d918769678088856b00f48cf82b48b572e0c134877a8927006c9ac8eba811302240288af288c714bc5c9859c87db4c6c2978c5a856b118c4f140898c420222140c38105a61734a1d408987da0224069823f052e01445f183ed011208fc02892fb09820fb414093010c320fa4020808901a608fc14b829b018e16ac028940f0c3e1874a1d85cd0dda0fec3178249048a115429b82b50d4214ac46d8eed17610ad60288f6707da022411f80d30536010414083fb07d24c04063940f0c32187c30e94ab052e16aca1d85cd0dda092422a8537245e0ad436a92fb15b2014499780d3092614ac46d94cf0ce22ec2353ca3d17791a8624989110d9d18761f683e900820224069823f052e0a6c06385ab00a23d9c12c87bb131109de12c8381033f1b94196408981a60fb4028819f048202220cfc61d00a20fb414093011346277c02080d328c6503c60486a110821a9ca1d85cd05a623ac13b8fd7033e0b1415d8a648d4f01445cb80408503014414046a180a2297415d89968c3b514c11e831c854701444f682a300810fb6310805107da0924a2989ed008200f451889df08eb01444c08a4f13250fb602889ed07da264c30e83631dde185c020847504963024a0791b500362c6c110447580a227b43d28f671d221a84a7e809d0e06175c3c3863f0db90fb6028898113da01041f6824506ba26b466589c108ea23dc4d382a3a41a0f1c15189be88eb01040288ccb135a26044f6940326ee16f42e683c707921b2c4d389bf0d4e28221f6c05113260144020831d047a3024a07809b146605344ef431d8496519491042b58f9a15cc29b81ae85630fb412542a580a202ca14cc5e90fa249743a58da707c605de38587d080b708cc1168fa680a3014423a87fe80a3010402881770ffe0a94061805b05620f2418e93211b6e20dc14782988563014458782b1056a305a41bc3e9242e24c40ec42a5a9e2030c1f481d1015205f405582a5033a4d6432b836480b71ffca7880c307d20a0c0bb805123da01043c893391672075458583d7063a1bfc37c8db711c20a6ca5594a715ba257c3c0805b1316067405a83810d3a28540a08539007a0124419853109b220dc15a947310163d141168ed2906f25ec59894df1f1a24cc4ca8f4d15dd0c76069946301860fa406983690536) (q (ReplayFast.packedGroup 6 0x25ca02ec22b191d009601280850fba1adc22985a9003e47b42258451007a017c3c889cd016a0af404d84a701160104a8c805d0f4225044c38bb1113a31445aa831705161d5a045c459230a2ddc045405f93be28c419388db0082328a02ec59f12a5009635b85a9003e47b4228803d1ed2023c30682b5008207ec390805d06f654645f390a31f8a327c7a9401f81c216a430a861b23da114c2258451004a1bec37f86bd0d86476c113805f03c607842e8801f06e63d9c02089470fba0f443c0871f11ee1f245e28c8e844f139c1f483e5093e0aac1138ae507a2315c1db8db280bf114c22885a9004a1bd436186fb0c362d1430a812311e62b2c04287dd08961af435b8b4b001a1bfc8ed91ed007a017c05a825b08b22b94128cc8f11ed017e26b8972804b16a4228803d04a2017c01283a306e5118e4399034874702d42b394a484a30f8c1f38365054d017e56580dd010a16a402f845323da112c228803d10fa00b415e89df0136529c02084a710fa185430d91b70a5e14ac12888511b6e0e8c2e684e50b1e0f6432a897287470df433783a310650946295861b0dde20b436f931b08c637c48e187230f4231441288627112a2e8202fc451007a07849b9805f08b21adc047887d005a022c04c94e116ed16a62d480e181c22b2a2d4ca090c5616cc9c18acb010a114c3ca92cd14121adc315876b23da112c228803d15ce1f7402095190b520da45b688f7173a0d0452b45a9a63616a405a809d1136151a35bc1b301ba1ada573ca090c56112c4a2931b18b528261f183e907ce2b94573462b9596037450484530ed616cc3ca844b08a218ac2f58623167e2d2ca01916d0d9631343f987a30e7a1022315c4530f2a4b3456580dd010a28243b591ed0896114401e887d005a0af404d8041113618ac5d081e916313136572836d06a62272573c36b19812826229876b23da112c228803d26e6017c92e8459011e17a42f580c324ee21f4016808b0132026c3bc94e123b62b9a26bca9713be063c26b8a088fbb037407087dc97a71f342b74851816a21444e64a1f830a05f40ce42b59ed218341f187a503a60ad4201422b995a226c1158a1f184d2bce5d288e709622bcc6264ae7874e2f4c01543438b7649fa1a0cbbf06822efc573834314312d865b08f2c8fbb06dc3ee818919a30dcc4ef4ccf80724a12518c0fd1461285e04a86548e4300f40bd81830e411f560db81268a17285c3ea850d0a15287638a84088fe3286c1988a1c86af2bc45128b31166a2a8c5978797038a1fc21a0c35706812bde1a58af68ca317c431387390ca13336479846c85170b54168896714c6547c1c0828a99873e6434888bf820203f445f82d299830d4c6d84b6d96da3f0c7a88301212532f62b084e488e723cc2394a5f8666297a57fc027066a2bfa4f4c2fb13d132ee6288970996b314c36749e985d241e2232c9e90a56173423284e499630d2c1a2833314a90ede59a83b7161932ae3a686548c6b18d431c81d90f2932a63a793da994b3f0c7a882e920ed26f63d189bc994731445d84ca1aa3e1322479c63511e5327e1808bb099334a842af91c496db2db479682f71ec12d8617f8fd496230b9c17e8fde93532d847ac4987976231ec5944251a14e3f348618f59060254f2025c04b29760942350d02d20ed0d4e1a986a1130e26a45884c93964a0d92648c6612a65323e5e9889c88eb11d47e24b9b878a0ee45cd4c47988e4b32360c6c1039115262a48bb8963f1e943708b1e991b20cc2954c859eb20c048614c838f2a4b3263dc34b15090d061a08a3e8fe3042c3f84c798e9a2772634c5950a49319e1f386e10c4d3186a8c8c2698a31cb47274bc7978e3752623c5c51ab24a32612c1551891308e3b492bc98271e843ac4a6186a20ce45304b9799a62e5a604d05518b52f7e2c38e831bf21672515ca2b12652f4e4738bf906a254ea5e3d27722f52a7e0d78c4f153d2ede4f98c21096a30e25cbcc890b0e3a2a5c9d0a31ea6143c84a45b38b8e16ca5c2c4d5154d287e8428f5109f24232115c22b143d2e06a8b850309fe42aa46fc8df1e592dc681890b120fa388c85e4b55885a4b325a8cb311ae22c8a5a5c9cf09552cfe4c5829a812b17c43a18094967311847e0441d8b76107258fc35f25b92c760f18b1c949701045254a538082294a3c4c0df0f112c3e17b917290c313ec4304b098962362a00cc37700312c161468bb688c300e423044d78b22135a0aac04102a91a6634c8bde92e701048274883808250f213fc04104fd09f6020827c844f089c4b940c7818e220a3e7c7a30f9d2c061af8f6e86ef53c47b341dd83ee077215dc2bb06ed266627d899885170fa414543d387760f4a0bac3cb02e919f63cd867c887310e498d442d8c5a10b257cc4a90c2512ce259933515062bce2a58c4487e70fcc5674215a3320854a7a4adf85f60bf47bb4acb807a342404741fb807a023c00d81fb05691f7e27e87de932b2654666462b9f923f2c7ce8fcd0c563eaa3efc5030fbd2b1e295852f0b22139255dd0af1f8e0c047aa422b978e08aa55bc2fd05ce3f82557caaf14da2e541a58b0c94e70d141a58a72955f2abc1a3834514492abe526835115e12aa624490be950f0ca4a8786568a1713d4285913c94fb295c84542339e3208cc7f649438a5210922b9c573197a250a538d50f15bd) (ReplayFast.packedGroup 6 0x4942098c7a307c643e47f783c905d618bc86a41238fa24a045988fe5166a192488b404395ee1fc2006c00d0086048c5788a25068e2c32091c00d15e21e941f18043001a04d409886c3022e07f409141358f4a0f8c021861b23da003409a86f5168a28940a68b31166a0f043248f2113c23bac16e91b51e2904d63d281318bae2ddc20b8123944a0cd457d4043801a2bc4021869f008200345128b3102462c341d981cd292221244138131166a1b0c08b8b29021e0c14161919915f651145819219024a3d42098c1cd0766010432489a30ed254ca091c00d122a289402186fb0dea185430d91ed07c6048c3618ec117e2072459481250c4e18dc087877b170609c47ba412387c600345988a2500861bec37a869f0c2a186c5a28b350782192478d90f9028e3dd4640812303fa459c57d90d5058a2c0c2e7812506ae146c9b34123a226245408b93cd0246443c4798aa7221215645974043801a28940068af10c36010c3d28703001a1b7c48a86dd0db6175c5bb8417054e47b4098814702862c64760804116622bec5968aa30c9607ac33c8135282d07ae45e88c3105e1fbc4f782c9160615d43e74143a3da0a9c5bb85d700861e9420b8131028e050c00680430f4a1c0c36f8b350c36245436e86db0daa175c5bb8417008218548f68b3115f62cb43cb864907be16940f586bd117a20bc18889ef05862c0c86b83c7042a08bc591865f22ea1c2459789c914764db492685731ee908be25f80b2842b44341758fec83d704d4aab8b50826b12bc30d8135029724a458c4135925e11dc03086310ace3dd2021c00d144a003457882a716ee175c30a861b23da003402187a1164a1c0c09886db0dbe052c58683b3163201041f7884b116a21244178b3115f62cb43258b09026a54cc33c8b2303ee1984257892906ea2b8c062924d0539010e00686ef0082244c48b8b0d16622cd41d981cd292219244248847109654cc44888b3116a1db43b4865f0cba196c33089850d7a0f0c5918ae30d5a1abc35184af0aea49dc3fa8b29084e110c44c85250986010a0ebccb103ae290c19c8a3e83af0d4419f8b7a82633b8478e82eb06023c4c51c8ed080c3273c25f8374801b04c410a822f042a29340f581d707c607f410a8549001a1b0c5d8400d826205340f581d707c60c2c37a861b23da1e945a2800d16361a446f886370ce100361f1830b0c2a186c3d28721001a018210ac13106660d2c52d8131069607a40f591ed03ae0f8c02081fd042a1b0c7608c7b024a2c6c27088de842b1bd430d87a507c62d1410a8a90862721949334215a3da2a540f4804104290afe3248a7e83d7075c3d281310bae2ddc20b81eb045f293419f8b7e83d71e9420b83330696296a0ebc13103d6075c37d86f523da08bc30d8131008207a41a283330696295453781fd15161b0c5398b45042b19247e941d78262075c0f5ca4d06a22e520ebc04116ee07a4098834506960ccc2eb8a55164a29cc537864923da19547e941318d6e29340f5813123d608bc35b81d70d863b045d88ab3024a1524086877b03fa3b4430a808104523d020fec61b057e2cdc33f919916de464410a8eb90cce1c740e141eb826247ac11786b7172a07f45e08737108e22cc0f58bbc83fb24f48f586bb1282070c6f8862d0c6e00aa0f5c79f0d3e01045e0864907761cbc3b486c482631adc0988a4d03ae3b04aab80b283af2ef45e086492aae275403a86551e3504c638f81eb0c2a186c35b804102622ef452687a10e061b7c2a487a10e061b542eb8b77164a1c8c0eb86ef127a24fc5ca8b7f147a0734a48812f0c4a21244178313062208a40fe8f1d0d721a142dc41318d6e293435b804102623c1403a89d482632ddc35b80410a6a3c140a58041172a2ef45e081310c9232445a1453580822e545de8bc11762073432485492a66303432f8ba881033c9c7d68080826301045ca8bbd1782073439b8649077621244259533112222d43b687690cbe1af495e8ba9095e15d4aa987c91772109c2218131235e14d2390c6fb0dea07242648e208e3f01048f68fc28dcb4644793853d0a7e18447d6400d801a19c235ec0410c9219e235bd1ed0c5701040f48fc28c3b030ca63460d82020e622d4ca6b1fcd166e51882d689af010437244b3a9be520a23bc1d50f4a10021edc027069a297a1dbc4b713a90e8e4e784a4817b52441ed8f6d18e102ee8aa80bd0a0202ea1c1c7df13290b9e29985c8856b436c1748f78851712dc625425b89662582128c4b1188508ae2588ba8844f04440878a1083f70c5c1c1819c81c3038417e82e321c9038680482e71fb5023e4a7888e810b3224254405d8a5e32f4295402595e63a0200fc453089611448f685a9003e017401281e306e6010402f80850df61bd45a6897701a61414045cf491e5a09c47af408583ca5464628893880bf0dcc0c4802880bb0f8c1f481bf0f1e01dc24f93a115ca12ac6e38dbd1b1e187423b93d91b850096070801f0b52185430d91ed08a6112c228803d0d6e009437d86ff23b62b2c04287dd00be28c4193859b128a010447b86f50dfe1bec8f6879102b601748e88bc711e627d45f883d112e50176253805c80bf01042258453010a0af4253803d005a026c2d486fb0dfe476c8f6845104a2021401e802d0136277c2d486fb0dfe476c30a91ed08b2311c12d8bf107b2)))) (q (q (ReplayFast.packedGroup 6 0xdc61f08bb0840319542d480451c36314ca4492c7263a536c0c585d3272e3d9c10085f3096a209c066865d171201040e742018b520114a4494db272e314c32a8891241a060c0228e1b024e0d24963931d0162025c0c585d31fc63d9c42a87830a4a0d9c5288ba1130208041bc8539095a13045c490d306e243da42ad48f1c362152448c5a9008a314c32a948929b64e5c90692c7263a435c0c180451c36049c0588097291e3f8c7b383670f0621562728c688b570db400645a98caa16a490c8c37272e023c70d8c53069201042d585f31a0a0124a8284b5039e2e222d5c08f0b562ec495091c50b26138a2d4ce1b18a6195416b92cf258d14d61058b3685ff14d45d842f3909e262c8bf4019909e00620e7c1cf21350bc617f885505e229a479942f185e60bc479e42ff8b522b7c7f882ff1e61223e22384ac90e7497419f4851a33225c2424c8511091215617a82ef05ee3df2315c62b19f121464288f6105e2428a428c2f305f23d4a424d08321260bfc7a8483394620b423b9c7730a7915fe5c5857e90630b4c417c3e70632189a416d3312a411f663ec90bc904f03244e7880c8feb3d648618fcd06023d648618f0b1f9a40c42f281470f711fc679f83011f391f7e0668dc689f743147ae84fb219912d67b38441096a1302102c44104091f76124801e8fa31f8c8fc47cf967a171c5a447c998a20d22255c0c909551f0e0858ace8f6b0f94168478387ce04fc3c143878f864a2c51742af870e25841578ba48f4f13b460f42bd81920af42534467a932119c386479b8a06127a046c08d003d1e4e1fd87a68ef70ab45a0476d8a4a1c2c272471992d60e6438c82d48ed70ef41b347699faa40dc1148f1088b7430c853845b217900260c180088aff30f42bf8c6e845b08b41128ee68517153414547378e3a0e5a398c6ff243d1c7e39c87430cd51c2e97e852e88cf119c92f4709901a033215ac2b505f60b8c7b5470390fa2b1a379d1c52386314236dc52f0a4a03ec91346d7a15242bc27990aa8dab47cc6448e008d8b171c69a88548d7b0c549df42e585ca27a47e046bba36e03de67480f501ee2f321b0cca10d9d03360668bb6843b08841b0821c8d73351c0cf83668d5f0a540d981b910610ef635781270cae03e41964391862e0c641c8895903390ec61728f38873f0ec455683bd073d0ec61de83b115591ade8b391c30a4d12d606484ac8517267c54184b51521033614589f909622812064c0c90199174e3bc85d283ff1ddc0ff46b38cc21572305c60b0a811ac6a3885e30d61197632e8fe88d5f004c9c746ad881222b2351c8230eb11a5e7f990d905d644821c8c19d0722166a349c657065919fe8ca945887c30f845d045778eee15da1cad19118b50e4e68d9325072a0e4c34b8ce48cb73a8c5e043f387e6309a2bbc77f0f0e1b9a1f0c57717750c9632d83248207040ca9f40d987c203620b0c1610cdf0b4ca8f862e82c30e640b081b32a3e0f7a327c42d0c9d1976588900c8cb72adc80e82e321dd182e3bf87870f161b9a1dbc8bf05a90e3e305837c86932e8419ec3b717790b660c183788433086c0ee871503ee01dc10d821917ba077400d801d11d906f631d838f037a0b6219bc337067a0d241988bda866f0cf45e58337181d18b64c48be515850cf65df8b91067a2df2315c62b05f20b847b2462b9efa0b7c8704625813e1e4a309c0151385177605980b10036246a2c3c5870b2d175e85190a10e4a427a053c0a7172d16e642c88b10bb90f6e9d0870b28750f161e28af486830d0458983b315e90d3e2dc834f07b629b21a7c34f068e30622e7c715079d16e65df8b9506aa29321edc349152508c61ed8231091228ca004c11d02f6002401643dba206444c23e910886830f041dd8aea825f04bc1ed8340878b0f1454d45738ea647f22a4c3c10766300a11bc6bf0d8e0df2118d101090243f2097c12f0681075e11882371dcd010e0eb80428a6b2efc2a68a4c898724cc5308a2a8087010c9bf405180a22e6223bc47d21710b0e5cc82c287df14ec4d042a38546420a1efca3105a90f0e0f183c287bb111c10243c38d261c821abc1af081219ba1a6c94116490d2e7e68f0b046a422a19fc3dd11b21cc476c433988120df219ac5ed24b909d60348274866719b4067829c8623315c76e430d8c122f62185c07513e5096e12d8e80860b06bc30586ec85873d4484290930aa641da15fc2bf14f508be2f58622842b18dc31d81c281034c6c04041fd8c2611520f5c64b1d01072635c85b10d6505de57c926a826b0734a48412383d21ed2013c0412115003609a8a4d026a2ef40068123004e0034641813500822e840a1c64b212104d60068123026a0d340138a92826b47b43158122826312fcaa94123801a2bc40918b33069e2892097c12f14520cdc50d412f869e2bfa091c00d024649940979351144a2cc45868b23076607345848b18825f003409191ed00822ccc5128b31161a2bec3cd83b3135a1b5c0978849105e235418886f305d63f0a091c1231aa649941f187a30262476420492510e7a0c32098d26502461e8c09a85b323da354c0a18b3302622cc20a1d19916de0b5ca518b4682633b0455183bf0f361e8c4a58b2f15f61b5c09886590f0227143ab83c9160504c67608aa3077e04c43258b18826304c488b413587c605dc45684010352) (ReplayFast.packedGroup 6 0x24d638d83a6896352843c882a1009251d42218299084a209c46f80410fea09de2588bf8816b0f3ca5080b50736012465682771baa0104628889b1741196e1b3844d01be039422384bf263624d405580a90796287c9908657062e0c7c87587e30cb524d61b3931b079e07ec32d857318b5196e06884df12e2507c24543ed8c420d9c11f824507a226941ec81d1015602a447f83ed183a10bc8ee8bd1128e00b44b0893500824a7c628865b0e3642fa1f6c367089a111c1f648d791ae19c24b0c3d107b20b2c4ef48ad92c21c6c45648e38caa137c068844700825464188c311205e278447143e197422ef45ca8ab307c22eea517c6530c620182515c91925ae045205ad4b70169289e04d92e4816b02d404d955e8af331442bc44b19d022e944c984b1144d28a613087e9035d289e3cf8c2480d301a40a04a1b8f8a4d3a4e8c47b216d1f4628884248c23274411086110fa1285618a83b681470c5c0514a11985604fc051c0a303391aa63548c410c9230fa15fd33b057d235e46b80d292631e044989216941325a42ca86548e0714bc03385d90e051cae394872b219d28168658727219913463a5841d09a127e647c94991612310a4fac6eb18b5191e5d98bb50c8e2e724f9c5b3270508ee11d91ec8b0f48642c349ef8ef21e043ab49e9870220ca4f2c0bf04c60a442e285cd0dda2a7a116c22d1de910fe615935f087d275630a8bfb03b1265655e8c708ef72e443bd8bb2915b3acc45647b5a8061b242e683b689bf137c8a0406b83c201ac01644718f6a0b52207c0a508e10e362dd840e8147028c1c68aab0b350f7e51883de93272b247a38ad693130e34419426984de09ec836425584d209524c2cfc5212a069462b4981a6424dda4b0cba112c22f0246bd34714a50f7e1ef87b5aa3e1ed21e2c9890789227e4a0811491031ddc3bf92d30a421d5a411cb9507722aca328c77f0eea194238dcba1045708ac5de467d987619f461046e3a6ce48bc132871b0ad51a8e32a841d0d450ec646587e128150ad615a8fdf07623fe2305d01b1f2a0ba48764461a15a433c83f84611ebd12ee8568c571fa50c960dc81070191038632e8325090603820fec45903f911be059914b24e5072e24190ac81b3072c06c44678ad211ba112c89f11ae3b941128ef2860b122423f8f8a85334c6c37141c7937a09240e342978e9a261a0e3c9bd0c42071c4de8f6708ce17c44ee874f0e86115411f82450c320c1421982970d9e484c2e6868f1856182c0d48e2c852f27743a785f11ece1afc4e58881052e033456c8298860b119c2f8830519690a961528db2860b26f40e3861908ce3d9c4ee86bf097631e422a8743060a1ce411f89cb132a27b441e8e80860b277439c874307c60d7462989cb06091a5e1718f4e89cb17c465a44d1995a194c417839a88cf13942688641065e0d9c020846689cb134432a82010ea61c2c292874b137a187c30c823f06ce1a5c61584e489a33d9c32a89bd038e187c30c8823048a08fc22a83e306ba1e8c90682010ea613440928981086601045c087e70fe926061f189d489a308043a98f670a4a27542688537071d1a5e41794f48bb731444c240e181c21a5a12acb9b1325071e0e385f104aa32d431089bc84ab19540e386bf04aa0f9c3a6874f0be23d9c20e9505012a12ec18f83dd01660b6403c42558bb6071c12a86548bb719540e386bf0d861ce43a1874f0be226f47b383e306ba100c0d589cb1ece176c373863107b9071e4de862113d226041978bc906ce27949a881c693d3316c4c0cbc90caa261c10083670a4a1c2c32a84c126a217a4272c74b18a654143298cad09ca18c4a478981079d27964f689bd06ce082c5b249e1a05e4faa4eac41d18a6541437687e2838f19040e3429993da0a624e4ce1b12ed259e7a989e91f891ed63da896686230c4478442d98166011416c4985930a3f1c7aa8f8f20f5261662b89851fa92716a8e840293871e342b649bda6fa2d521c7c627071d13c628484f12191268e1d98de2932b279414d4989877e0f0455249878ea608024c2cc5716723cb24c0ca3b0632471a45ec011003a22f21a5d0a70a0a3d62119c5a50b4e31120ebc34b03ae08ca4bdc6ff250125de022812685f73f3484d82fb1eb125ae2918e7c921f243c59a457f8afe2b2456d857d15a9257e646859e84cf099c513809f12bd25862c48ab292b30d9c21c8c5a929f431427b90cc929b01445244945a286115249fc51d27ad15e65d88bc10af22eea206c40d1fc5015e0da805692670ddc59f492f87c626f248dc3c9168d245e0d98b04852318dc148491383ca2e9a440c1e3110123de0dc8a1491db07445b1411383c2044a249c1d112f5032e0658492856702a415948df8f9a299a46dc1d1129909de0f18276830f07840c347db89de1f6a25ec1e50979015e0d3805691b302746d0446798b64d440e3c1c705174cbc14587e6838f5264233865f038d1f9e62c87e713f5235630c837c917f0bc417f48bd886e12aa14cd09b25ae0a62456d13903da404a44ccb57146a2d9a448c77724e5215608f811d0059183616a860d05a51fc60c8815902be139222dc45b1f990cce7e8826f209906f60de81ae810b021419947838532426a2d4c7f1206d040616a82d3020248c2256cd69105d0f863cf815484030804059437997d63752148c291298d)) (q (ReplayFast.packedGroup 6 0xa8c20684df00820034782908704464d1a206c2a3004a1952151c2a309ce111c04680d1081a01048488fc31e0a421c2f09346854717ac0208655195a1d3c151443b8bbe4faa206c08d04460032200c37512890b36232836c85731e8c200427782d62db203bc05111cd009603b874b06e61dd40ee8c5323a20094221870b0a5e0ae42b8876d0876277c5854025897a077403b87770eea1df43d087a30e96314c2f482cd06e628bc04680250bd232b48e892cd083a0dcc6ac82a1183a15c42a1840d272e092c11083291a6a14a407c89df16ba09dc3c144bd83ba01dc3ba877d0f421e8c3a58c5323a217a465682cd011a0094223844d01be039429782b90ae248c45e6876d0ba64c6c02091d114a2423c8449083210a11f43164077897a1e2c03b862126fa4d9203bc4bd07ce0f8c1b38c83097a17a496685d103ba1a8c03b808d0e66092c2fa844d0ae512f603b82cd011a1884012831c859b02345aa800c80ef314c0ee88b70eb207dc03b860903c217a4046837d059a356425e8611089a006c2b38572897b07dc03b8d59054230742068610859b17a40f08609116e07dc03b89cb035e07743ac86e10dd612f492e823d2a06082c0b582cd12e10776046873f0b1e16543a9874913b207742f489a50802314c006823d2a0a32b450090d707c1280625e8100934b07dc03b89a49333051c4cc4629a67218a24f2c7f306d927664dd89d9011a4e5c12549d993762736046800c8803075420049bb811a26ce4de83b5a71a11921c8c3b5072105960b292308fa31f445508a9a8fa3042c4d946138d065032288c7d10a22184a2bbc5770a791fde28787f6936318845df411b846a0bd408d49a5847e2d521adc30706b526262f2803305ee08d40f842418482007a4bac0412101258612291f491a7051c2828c328487090c232447588ea234c5b0495390ca23824a7ca85129e2974532494f977e0d545c8489f8d224862447c39506cd2036447880c875f1ddc1d7441386e6227a19cc7450e76132419c426984d2104a4a3c9470ece429424490b6928f12ec5ad830505d2182c874847d157d250e70d82d68ebf1c544d843059f1a0c147c184811efd176e95085da84d32d6c134875f04de09ec23e906e926b0d9c503836c90371d54388870f103523ce4e98b41175e055e5d98157170d1b5eaa1842089e31b5c278894e8ba70dcc4ec40958f0e1e3c2e980950c5d238e4be8291035d0fbe1f7819c87230e441db48df9f8225d4813422d819a02de11680b68d8307dc03b81e10d81046634280eb0231235e31087b0915b188400647b1803e0032093c631140103560b581d50f62225402281d507c61ec40db812701aa07023d8c373008a075405f80c10186263c48980fb08061e941b487b124c9225600f80e68f6b062c35d405781be015c5e640d586e607541f180d506d21e941f684028ed701a40d7411f87c64d74366802481ab047408f81d507c6263c02b80a901a90d5e47983568b0316045fe46f3977a0d1c548465b97fa29e41a38ba08c5f1de44dd45a9811a4a722cec11f0092149a268c1af063218ba258c37d143a50ea256c44d038d11c60d9832488d34bec3368ad088cb188401243ed83121aea05aca4d039a2e52034c63b04c500960128045016a0dcc11f8069054230741f68b0b081a1954054818b10aa07fc3f9876a87db01a460e82a1004a355c05a804516161034054948b12260c46364897280d308fc0128d57016a0dcc022822301a2037c07286bb089a015c0ce81b70152195c2ec812706ce01a427387f326b219543da84df11ad02d60b580258c4202d41b9823f048a088c068861f0c3200948e8865518a632b43f9806106220d9c02083ed1f461e0c5fc871b076616a455d8b9327e63c1a1f6c6550fe60104150837323a2314c030844325d61fd498d88df141209da188c0b5004a091432a87f3259a11342238367263625c462d84ad011d009605a823f048a034418883ed06ba0104012838912e6119438d8bf90b522aec1d990a11e0e1ffc7e24465818a4bec513402588864c6c4b9809b178e25c47c4808f063200921f6c311183a0a8405a823f048a0d9c0ea84032ad6477c2ad8777004a01044b9838922f61b2438d889523861bcc2958c26804b0dcc024844318ea010401287f4862302d411f82450446113406f80e5088e0c4498d897112e6028c047431189be03441b384030ef2313c02089732a321ed41888989011d0e267e690c104f6426a166cb5d18a102d611f82450446188405a835d2ad60e2490683c90f220b44166879105a2113422383ed0ae6119417f43ed8f220b44232844d09be0bfc22680d109ce01041884389816a55ac1fd835d0c32187c310823f048a088c1f691cd23be0e2433783c70f2211c21c4d1df0caa0e241e3937708ca24d21c4d1df183a0a8432a81d507ae52844e6839b00920e246ea89e5255216744568465808231421f6c23f016a0d741fd956b03aa037c1f6828115ba0f7a1f6c23f048a088c020844d18a2238a05ac6190c3e188411f824504460fb432d82a1016a074405580a90796063c47f82cd11e21e344a1852d0a1601044a942cd8082314438d87f4816b196c60e82a106ce52841e780b5059a0df425884d1079e0e0416694a10f22251c9a8806108d2119462d494789be034449a80410ce2034ca8c93f30b51) (q (ReplayFast.packedGroup 6 0x6722b3c0d7136d11ee23d800c851f035c147869482af2d040ab89d28acb262c90b453f9e1e05147af43cd81ae175a162c0d70cd61cf44bd406981ae0f341e481530f4601048f680b32672007c58585650a7e2bb452282c506be2d544708069264247949bb86708acb035c1e687912672054c1e487a30f9e528c168857b0b7e2c7c9b042c59616054c8f687a300822e84162853f81ae314439e866a858b0f242d9879105ad054e53c87a315b2075420183c9241a14fc1b18c3b159207145d08bef02160b140a990388a7f0d745ea44bd86aa405a248c227024a02fa1d4c08d17fd054e1d4815311d111ee31086cc844f05b423d8a75044e291223dc10b021a2e72165c01505962a1a204c0d708110f6e38a83da88cf1d0c3a38f0f1e0e09ec7488edc88cb09ec76e40db81ae1fa414d80da87fb041c2b889fc8653056c55c431381ae17a437d86f50c2e189c5f88b448617121c53c830b16310a4611e925c850f252490b427da72e0bc205fc0411ea502e602693ca811709446134077865601a606b80410182037406280c301be02fc068808b0c3a097c0348dd50a7e02e403b824b097a119413e83811d4e1fcc1b38b1d0092226c5fe8ba107664284815909b1e0e1ffc84a427d81ae022c30e80c301ba031405f80690a7e01dc12584bd08ca17346ea825f0082037c0d9892b25221d44233921906ce30aca7189e280ef02e406180c501ba022c30e80bf00d214fc11180410182037c0688917047e09f48cc914300ee3c2c86090b1211641f42f0805505ba46ea03bc08b0c3a030c06280dd017e01a429f823f04fa06cc12f892b0082159c03b427d8186031406e808b0c3a02fc034853f047e245c6ea825f0082030406f81ab07022c7426b83fd0092226c31083028173030c06280dd0116187405f80690a7e375412f824d0082030406f81b9035606cc05c8fcd1fa63f2c23d831303ee245c11f827d07020a447e2427d80823f0c4958565065246641ce8777228609f48ed8fc91022124440b828711310c4e06e80c3018a187405f8069062614fe06b85bd0b8a188c4ea800c8627035c02080dd1dba3e7402980df1f9a030c6ea8fcb08f618742e681b901a2088c1259525097a11947e393830a2e110c29f8e808523035c06181b3011602fc663825f0c3a03040d58313122e08fc1918b1d09ae0ff414880ab04aa1e8418144638082118a1f3c64b1ebd022e06280df074e25cc06e8671017e159c4738041028e022a148c0d705221daa1f1c25f07b60a3ca37436b83a60d92088c7d1150a283c0888a18854f17843dc40d7808228046d889d901ae1bbc50240d781ae337c6948a011b620a9c6ed8e791b5a0ba437f8bbe854f34a406b8cdf060217945008db107ce0f8c28382a7148e200c40086130fc222c46e693ab1b5a03ac9c388cf0dde326c124836a940b28046b78db094030f9c1f18d8900852766122937c935f39ac9ba44cb828a132a4d2c0c9094d267628b94ec91a317bc12281df0dfe4a04468879506712516023934c9267010478348f7828e3c1a476c41d0c45079e5f68c2d03ce30a2337ca41049e28b207ec2d114c619bc07e944c91cb077432a48e3803e3b32343c691273103de0c580f70d0d235617a8235231922e62ca8593264913b6276950a8c2720044588803006e0c043418c7d0c251f9628f81248567074415941bf8c221f920b2c37302c9027e0df809e90e701344ce41dd8e9a07723dac0d70f6920c601a8bf285b3035c16c47b38b8e1eca3c4c0d70f110dbe06b836e903f01a494f446787922392052c0a508cd1ae6a1186b8837706ec47b47c383c223b2390c10f0f850e1e2f58720857b088c439402980520e1a01ec03d057900260228008877b017c1de47df83a22a5a159c1e105650bce1bb82f28e6f0dcc39b47b38b7e2e123cdc5cd10611aee06b86ba85cb0e7417243c38bd60f0a265c2f909950fde38a859507960fda3c7d16b016509461288c588f17187c46a478588ca0d923bec0c312651db6399862111f11d661ac8c3a8e6726f43d8472b8be634144e783748d470bbc0f645f5a766157c2e680a109c6517419345d783b200322e0c223003d15060208f60898700f4a6d449f85ba25d223bc49527b10fa60dc832917550f9602280b0874b175c3958a04873f122423b42aba11e422423e908484e7226c18141e791722d7a0dac5df0b8106b60c5875c81af2b3402081b51bb6035c0d6879a81af06b406b82ab274236cc6c782730bea375a06bc1b51bb606b41d28dad01ae062c0d6849f0076079c1f283e3054e36cc70b8801116240b4391839e81af06b41d2849f036a0fa419582ab007601046ed8dad1ba214241758e171b8a200423e88b11b8640b406b87291b650fa611191a7054f088c00f881e835b0a9c1f481bf035a113444a43e9854e06d43c2877d07ce0fa41f189af1bb615040c581891ba236cc3ac872909864f222a0c3e907c60a9c4d7878f037e1ecc95382051c521f7a153c6211ade06d415381bb0f1615048a98c5a8a8306ec1f3878b07d20f8c28c854116ba29446d841b5a72a06d2152d2eb038d06d602093a107ce459c15293a1036a0f8c0c488248c5b0a642704611818622522e9c04929b5027e04f88e28ae72cd42be8b18897b027c148806903b10a8e22682a3081b010484242a389ce1134223808d01a2) (ReplayFast.packedGroup 6 0x9440cc850909ee143c49088fb2a2624b20ccd2cf123a102c42f885310e2229c3d782510caa1c8c73388fb03322484a8987f7125906662d1847d0b15003e00787710b4606640d18765291e31ac3e98a02849b1954059824d23a2523a128c0411bb909363b885a30332068c3b28c3514060aec63541918b4e1694617415d88fe1172098c7eb174619345e1411792f61d1c16240858e4a13fc816407382ba0f1c0c84069950a10f4567400780d2001c0398ae1010a0ecc5774085944207345958b1716122c84098811680e7001c0348c5903ee02145b58c5d077609ac5428351008204d4423881318ba19241dd80c3011a12fc0989277095219b462a8435086e115c2a58073159e02a4313827f049a0a72039ca8506a204d442388b3109a21dc3f78c5d0c920eec0fb816d0caa0fcc613859f1e524af49a182c900e61c1c8ce848c810b01a48f68085024a01045428acf176208360f48410810b001c62c808d008207440428c270c960834a4a81f724be197c621408585861e8461380a9095e0744034816904a22dac062866d24ee22f409884350ace189c8b780848587001c034808d07d616aa159c655050301dc073423b805a136c58a420d868a0d4452441f7839a2a12034c00702d22dac0348041041a08fc0fb420d83ee17ac37f8c4f0cce0fac4ac41f7811a07dc061822301a23c141068295047640a4967924700a6424421d9084841b02340fb820b041a17ac49b862105021134221908b210e49dc94b8bf721110a067e185eb0446421462b83b30d9a4b849c1882b21061d1c3b584c917fe00aa0fbc32f0502082c748823a80d305a40038b6b011a0104034812505660cdc1da80690662082c1b881f701160ed409891f309524c3c2709475070202fc84190a3212a427478380ed099507de19b83b500d20cc41058371011612a4a3a81f705850dc60fb908a86630ed40618295128a08ea140c28114b20cc45244337856601a41f5808d097e0ed450988ad13f109ae6218b09184d07de1f58621066d01a615980c303a201a404688ff076a02a40559321041608343ef89df02b615c43f4832703ee270c1d483b906e209ac17543b98082423a1d4c3eb0c42253a0fbc1d113be1fa4055815b0fbe15c40c7862b176101a60e880c302ba0ea41068069018e012c0558969005a1fa42c340698752083410581f703a2030c1bd82b3044603441e5804b011a522c3ef8655150212fc9358937089a188426f848b00d10ea6046833b876a0c72159c39d05660cec1dc42b387d62f9c1d482b307730ecc1dd8bb487530ee41d98ab08677030c6278295259e27ba140c34706762df211dc0c3189e0ea414a406994922efc3b08b7c800f2dac60581d5150a030c025800700d20754061935d0f4a100c498840508063faca5b811f8b5a185a034c1d501864d7400f87a5080647b449884052aae012c0088617052a4c8402092cf05020f2403482c518a208ea034cecd1ebe478c259404b808a1f52003cc0b150a001c02586cd018607540468069023e0da48f683e7052a0104051887d0e5a3b1c5d643e7823e47b432a831500821cb411dc647028e3c3a034ca0d05522ec4020872116da0f1c457404b80961a7c046920d00821fcc1e4830f01864ce41da93210f221f3c8f6872d1761012e046920d10161fcc1e4830f01864c84034823b0c96012c02083b5137a433a025d2e10e9e50ec0a38670800f030c0ea808d23ba12fc1f38723061e1fcc3d183c9241a01a499080070a824b84a75874f22da504c182400784761e4499c89310d3e0ed41b4862900961f3c18394b7008201246288f4f1eaa1a1400343e78d9a150443c86cd0a8213ec32a804107cd13ee5d993e118bd13d6125800c89e713ec27a8f5b09e615022e7c75d0b9e1d52350c7d71f221502175cb7505d61504174897485d70bac74a46439e0a3f0c84980330bca190c0f8908d1002470c45886a08c4b18944be44f589f613d428690c881ef3c2c8618f591f9a42f42f2886081af035c07b45f581ae17d23c2c0d70f09234606b88d081fb035c07e48e981ae41d23eac0d70fa90b3606b82cc8a23035c28843ef81ae0fba312c0d70c49090e06b82428673035c19c405781ae015a2bbc0d70aed233e06b895286af035c1ab43ed81ae0fb244cc0d7145112c606b84b089a3035c26840a381ae028a1c8c0d7072107ee06b81fa90fb035c508446981ae11a21b0c0d706c10f7e06b83de90cb035c4f4483381ae2d4a158c0d705611c0e06b8702902f035c419438f81ae0e3a2eec0d70bb906f606b81bc84cf035c13346ad81ae1ab238fc0d70e3d002606b800882c3035c0b0464f81ae193a335c0d70cd5204606b89be80cf035c033438781ae0e1a2cdc0d70b350f0e06b83c2842b035c10a447381ae11ca3ffc0d710f91fa606b8a308fbf035c3ef463581ae18d2328c0d70ca11f8e06b89a08fa3035c50f47c381ae33323dcc0d719411dae06b8b4c8dfb035c54f46f581ae285a2dbc0d70b6d1b9e06b87e28d2b035c373462781ae1f0a30ec0d71799185e06b8b068c27035c37e45d781ae2f722d6c0d710c9044e06b81128b43035c313457b81ae16b22b8c0d70b41156e06b855a8993035c264442d81ae10b2193c0d7064d0a4e06b829283b3035c0ec41c381ae070a0e0c0d7038106de06b81b6835f035c0d7419d81ae))))) (q (q (q (ReplayFast.packedGroup 6 0x3e001823900e10016002800f00e2146c07d80650052060c8ab406580e2146c347923b01e23d9c07d9381008a000c04b80c9005a0cdc03284fd012100a6038851b0d1e48ec0788045005202640bd80ae805301c428d868f247612840228003033a0fbc09e853900520dbc6a081891b3a09bc71940f181f60114945805f02f6060c4ef898f027a0672007c005000601c44968cfb001e039406f832701e2139c1c08cb71a26158429c861c81e312fc19b845e801f000c67d892d08be003c68b84770166523c32a400f800633ec22f892d000a169c0078233066e133c27e81a108fe3082007c00319f624b42d284950866340423f8c30800b00140018cfb088e24b2002c00f000a080c429888501e2000c02084471b7d03c603880030b46169447d88f5098e03c49c980e9123e46dc33f845e81e716946d48202801f01c400793951219003e0018241088e3502002c07109d613f49c98eb0800708242138071000600144858455011a049c0078654800b000c1f38005000601c41628cab0ca21954079800f8082003c05940f380e2169c2d184bf0466312454184cf24b2059a002c003000a3ad40798cbf0322218c43782c51d1a102c9678da281e7001422988fa800703cc104823b124a000c481808d098508ee22980f2834334042fa8d1081e7082400280710476068427382511caa32bc28d80f319e90946273823b000a177c12884890832214c3d5833105750946273800500e209441d4841f10a61eac0c88cbf0a263312128c0710a42146c758423b84120014038892511f6248c2ef80030d1e064448187ab10a622a48cd8489125a094c49041a18342082413541a1800a000c0d082c309fa122461341a18006177c3208005084e01c401a81910f56214c454841f091206840f0823b1d1a3ac48cd809d2902158c68581c3008a2634a0f423b834218240f081910f56214c03885eb0d1e0df48cd825100e21a3c0f08e931a22027431c804524764e041f2823b0ad203942d641a1806a06443d58853083e21a43e0807106e2466c0d085f506a106860c887ab10a6466c43487c100e206846bf8d4d1062384a1b8c1910f56214c00280711d62466c06b8d0a86a334446c28d4d10620d42161ccbf198a17d465c42518bea544c0d0415d80e217e48e740038b4e16942ef847f02ba000c42f842b10a62bf2104c04900e20014104844f107223ea104c0710bee0014949915909ce145c68580f3197d0016002807104a2139c27484ef0772082407883f32526035c72d4251800a0b0c1048251124a33d4079837084a311341618209125a03cc1284209910e1eb4002807125260822161c0050b46169444480f1098e03a420882c319ea113449642c380e2148c6f4916705864d02208c977077301c4a098cf4800b169c2d185a509d6104426384c5000a0ee2208c5a70b4a221c3d787ad10b210a421585af28350fce038891f238224821dcc00b0b6220fc21543818a0a13f4688435189fa387a162c12700e10b0e03885a30b4a148428d93672322318a14ec51b0d1e38f20a7c577029e1122144d5651ce90946228892284834e540384239a526391a104c2c5032235e41208cae81e31a2407884cc80e301c4226829c8333110467d40f38b4a051c5f481908123544c73d407184a202440388677058601c6104838103320944038803501e60a241dc83511d3211f411c4351808a536a144c09100e2082401a838101e601140cc8ebf06a2536c749423984a2178c2108859114e214c42f81990b460ee42c58e990e52102c720942b1b5503ce0488071041200d412882390332094468883b91a2d01c61c08091033209442d18e611cb61c9407988a300e21632079c251033239840488e5b0512392c1c083f3094223f40c480f287e709443d5829d033239840488e5b0512392c10485a70322391c24a852f188508261c08091033209441048e611cb632bc1f982890986392a144c48105110fce1048091082108261288503012208241a28cc484130a740cc820908a63322104c2510bc6122410488a710b210621c0c3f307020a721f9c09107e609aa079c0f31a75104633b825087e710441f943b98bc60ee2208c2510a060a74128945b10a621643d588a7032210442238e7a8823122410443f383320f9e0208dd88703038c1c043b989121b5c104437188a632ba048c09104d506866458d171a02064423f800281230d1414e80910f6a068412883a906e232e411c8d00875300d401c8c8a86e3094428185a50f8e51c442c88970a9e1bc41b882391a1633ac9d983b50c6902461a281a1012232e44838371991609442818039053a16943fb87c710a6216465f87ab112e157c9d9854f23d21bc424a8ca719660b1464b823f0c69024614e8251006a516c11c88530f8e1eac0c88371075234040488d0a8753241c3fc41a184a2140c0cc8381006a08e41a887c703410e060208c9c86e339b44838cfa8473143c2d2823928b50d460ae886b19e50d16229829c866f169c11984cf1885029605287c30a760672198c5a30b4a30c42678c34858b169c2d284308587140c12842bb8322114c65f429d8082249a126c7490ca906668e8824d0caa068c0cc826b808236e20ccc24d0332094432a85a70b4612fc0128c4918860104a47850f024a33820ccc655049a068c48181991249068e01292ea8333) (ReplayFast.packedGroup 6 0x3c03880630e960802038c093001e261a031c00f00c607fc2d09025038d018e049800f241a1d040c28071035e071c04180630ab501c6a9880708133091402140938c42010a048c029001e071c2fd85f3237201340078f670e4639f445284e7023a54c46298d05195a12d441392c70082033498e90c31f9a42d483e90bf217a40b425c938480e3003c0e340438e66010c038818d28721ec40078f67241a0d941a6836c80e31ec4906841306d9010e3d8920d06da1e841b28071241a0db43d08043001e3d9c4a0818f0ea90196146811280af156c041404380ae0194906835300861e84038cc672599019602b924b008211d4032807125d654e45d8407180ca15d400f920d0b5607fc02b87a10b42409429740658082015c925920d00ca1654847909f06da0ccc1fb8c3680cb003c70d801f00ae492c23a816d25d63e8c03280711eba42ac4698f0c80e3164c033cc5309c501969758475238a2ec202bc0570eba164c4f78675001e518c05880491c3647b41d789ef12e601943d083db022901960208475176247142d984e280af47b44b9940314561e5201ccfcd1eb21f64861400f801e037c05480e303a2483403280671d221b0c01c818902f606dc1b989df001216b449a84f48073019403386bf0d86015c01c800f01be02a405581d1241a37242cd807106ce0db4048819d0fa205641b992d313be08443494091a41a019403386c300e20d9c01c80a90156003c71f8657063e1d1c39e85cb0ba20ddca4381ae80e3003c03280670d7e00e436180e3241a003474880df015202ac07181d12a46113422382a314a2149c98d86570fa21fc2033c05700ca00e400780df015202ac07181d1241a1d74a1c8029079605f43e8807100ce22bc91091ed242e16ec0c3946480e350e406f80e3076a1e1416683170cae2c943d083770e260482033c00f01be015c01c875d0fa205f41e580292872495405480ab01c6074490680670b8e17342df85d5287620cc32b921714a20af440b82b105d62bc2033c00f01c6019c006406b806e0462033c0a900ae02ac00780df03a200a403280e32a461134381405780ca00940078c5300ca00e405480ab241a1d3c37a81270d860dcca47844d00ce20dc02b406783a24b5437a80670dd6282a033d39706ce294415140658072003c06f80e303a24834025817500ca4e5c9758c530b3601ac37a84e50dee22b2032c03903a205d400780df009602a405580e3241a1c8c032875d287205f43e880670bb2195c40b878500e216ec2de85bf28761f8c90b8187067647b40208043067e3144279864280e34834032800f015202ac06f80390eba1f440e8804b00ce195c0ba8817084a4884035c04118a24a840038b9d17662e440cb8b8680cf170c0ef81e50082109462892a11271019600780e3241a3a4403281e30b8617543678e5f00ce010c1b2802a80cf0dcc0f281e1022e2552032c03903a205d400780df015202ac071920d00ca195c0ce87d102b2056c04a92d31d721a4c543806b042e1b0449a4065807207440ba920d00ca003c071807080cb3a44970836714a250ec0154039801e037c05480ab031e165403383730bb2316c906800f01c6063c0c5859501560dcc05480df00ce176432b81d102fe00e403280718dfe22b2032c785075e0a1462d403986e6037c07192cf0e7e1d349cb882d083a314c0808785011e272c90b81870562010419f804312fe2ba2014c1890359003e00780650052068c03b4029801e019406080ab13224a4c46d874f00ed003e032800f005202a40208039216a325403b4039801e00a403280ab0072263c0d98071258e010406080dd0122026482581db1e16429c07480c30372024c057810520fa03c47488fcc81e33d64853816d05d2179c1378ccf2136063c4f340af9eb200d420380e9217a041c27c81f51f9a080c08d885321161ea435e8053206102660c493950f05024685380e9015202ac0b680911eb206240c58855122603ec0e7878d107a13c45f64091a186178c785850f0996333c8458301076a47b47e6407180ca4b3c03b406583a2023407340398ba2170c0ef83770ca6301a014c1d10b51003e0e885a903a202ac906800f011a522c073804100ee00a45f08373131e00e438d405f9172471201ccc530082239c04681d107660d1c9cb90831f8a07a4a9d83b50be219443a6861325aa1b3a014c1d1079605b43a78753272e314c014816b0346314495088f10b3614b4062808a80531c6c49e80c50e5622542cd8fa302d6088c2ed400f8b522fe2002c5eb09920df2001c005000600e4223890c800b000c1a28005088e248a002c005001e14140a380f28007000c0148cb308a623d201cce9100e100a60018005001e141401c85a5028e03cc2a88d411126225c42f8859083e177c73f92cf02ba36742058e6c801f00140018071001e391c47a8049089e260c65985170511003e00784471249003e00280710bee0124220844512465594aa788fa800b000c002800f125a066467a400f800a003c0c1807125260192007c00500e2003c04d86a5031212849498d3b1b3209bc717400f801e01140388029012201949d685f70a464a5c22f805f11de04a2048c51b2515019635d89248053003c02280710b4e06240bd818b06e600246bb87d5005239544928e5b093613a4621402980e217dc94b856d08bd)) (q (ReplayFast.packedGroup 6 0x4b3c1cc89cb09a1028e04c86910182028c3a18739259e02ec0b0882f0ca5028e04c80d300ee028c66140d3a44225ca060c77d0186285205dc1e5139e03141c8409981761a443a8800f01320b5435b802329c502663a380c10132540c08b949a81830304069800d01761b0c1b640d3801e030405d86c30d8e1a440c987510e8e1d3c39e81e51cb23a4404c80d90aca02bc8da8659139e0104069824b00a20c8430e88e7074d034e50980d101b2088c1978315062e18741ab80dd107a034c338846300fe211479640dd88862c9c7409345174a192ca9940d986320c8c12540c1811a026205dc69127061a4405d86ff003e22b205dc6212705026600780b28127260c00a8cb6804f0a0c0b4898a801f4834013800f003e1b44006406b8e721d0c35640679e5a3d7c13d80be801f019c9cb80270132019c007806b008a536c3a782d90dea06e40208787012502660358041004e019c2f8874f0e9a003c03c9505024e024e1ee87090f050246021897080d7009c03385f10e86003c7b38c370c66486434884b080cf009c906806701261b0c0208099015e01ac4b88ba5268a0ecc0f590a080d702ec0138067013202bc4b9804101261b0c906806b09ae29448c8931b0a6a145c6ea844704e501ae0498099001e488c05d802700ce02bc4b980410d8601ac9068367232204fc98d93810a2e01e4060837b01223754223880d11362e845fe80cd0766426a060c09b26ee082ca3740998176010401380930d861afc273806b00ce088c007920d0eee4b4c3af80c101b21bac52882d300562f8c04c40d9a41a009c033806b01261b0c02080bb25a61ddc3af80c1174a0d3c0f5909081831dfc3bb836709a21bac4b88ba501823a02067d07f1fa60ba47af40c18c9641fc7e982e903123d7a05dce91004d000e00180d8815f1d1c39e81ae8133423c8488fc3210a06242448ca51b89024e0138e91013201ac03380930136004c020802712e6292c0c2809d012e1d1c4c1948f0b6e034c05d839f184d024e0338027015e024c4b940af815e019c013800f1ece09942e2838725c102be0358067004e483496383cb0ebe05d404d87a125c2098c04892ff14a2135a056c18912e5026600789c881271d1c39e805e811f16b4125407180824b62035c067004e1d1439d859500bd019e03889d700d6009c0078f671d22023c4e388290982019a047c02700e201ac0079413098218bc0c48041004e003c01c8e1b032a523c68980bb184d01c601385eb0ea23a444b98027001e3d9ca8686372876227c4c5406b804e01c43a8806a80e3009c0078f670bd6273c348868f0c06199411b862f031205f40388049089a4a5c2218325094d01c68b7800f1ece009c748866d2a1a4b1c3348665046e2b04020920d00d60e740c780bb129e23cc4478ca480d7009c748866d2a1a25ca033c0cd074d018e03180ad1f8d018e01d80371ea9017e0e188108087259c17286971e5900e601c90c10396432a01cc039214e121c8554039890a2aa2014cf551eae11fc7af40278052062c01485950b26009c031800f241a1c8c0b689ed00861d4c629884906922ec401c8e1b09c500e68e293f5089a00e2021c029031e003c0218063004e00a42ca920d13da0cac30f884912e605fc8ac86c900be2ec2014c32b0052018c0078027241a27b45b6806708a201445264067865600a4031800f004e48344f68b6d00d6019c950807111e245bc1bf8baf17ce055a038c029001e009c90689ed06563e8c021822302da176a035c32b0052009c0318043001e3d9c906875d011e0f2c4f68b6d00d601c4478885080e3018c1958029001e009c906875d13da2db41e5839d22de13cc29488f280d7003c013920d1ece010c3ae83cb00c6023c195806b05a2008c12f8a51005501ae195802900c6003c013920d1ece010c4f68b6d011e1c8c0b68a51211e424c7e18f5120ee1794286806a80cf4b5c963402980520624038402780ce018c02180270ef2199c04c809328764bc2049c02700c60104336800f241a2ddc5289497019a422a013c093004d026638a94148127019c031804325e6082c92a81ff07962282047c7a11035009e0218621013206249068a51004e02641e58043001e389c30f806300ce010c111800f02da4884020808f17c600aa013c0990796010c90686e71142083c0498a51001e314c376802709824b3c8f9402780c6003caa980cd004d02660338043001e02bc3ae406781320304254818f0b2a164c007872302da033403380471c364e5c4ed884f13de45fa033c04121363f3413d93911c36430403380388183164ca2191f312f102662ca8593001e02643d084c10daa10cc62d4099801e010c0c78099015f18841004099801e010c0c78f670eae1c3c388878a812306ac76b829a80e3024c007820080bf017c95040638122003c90680710796063c0578097018223c403180990d420ada04cc0830a59018e03883cb018223c40578063031e495404c80930122003c391816d01ba0dfc06784c111e206e424d854518b5033e47884f300722ec43f38abb019e4ddc5258483184d037604b8082818302bc04b800f01060264048804100e2063c0318043044605b404740af80e202640498091241a1f441b3813f062e010465d408f89be176a038c0630eba19d404c8093012248341b382ff011e22e41ca40638126) (q (ReplayFast.packedGroup 6 0x64478541939f9a042417d82e920fa061e04c8ea6800341f416f80eb0212088c7858145030e3f3400090a70bce0d2c8c64191a7aa42c2000c1871f9a3c2c0188223000206443314001a0fa000481881e11e16061c1978193060e3f342f085e52182430c1898655195229420c9cfcd028a00c416f80eb04462024861819303e253142d890c1058e32ac41090bf0fc21404a0541938446064640187bf27c645da0c3c001047a40c2000d07d05be03ac111830900023c2c018814500a601cc4fb4001a0fa088c1238fcd08a20c2416f80eb0212429c4ab87fd1006201c40e87e1058e16d4103834b029200020c0d42d237e080a074c1450cdd028e04687530572028c45685e92a0a07742bd89f514a1028e074818101461d2439f85e90ea60dcc3a6857b030e4b3c15c808d03ba1c3462d86950c6223e441681911cfa491c45f419188aa1b4c29b83a1179e2fd20c3c2970303028c3a4873f081217a43a983730e9a18845bb8a3d082e18cc31888ad0082027c920844b113905fe12a89c082eb056406641698c1207841c389f282cf009c8bf4161a3d208c20aec7a11295056e3ce879918ed016602c887b0c1d056668295310949055e2438479217104a605486570fa1049e2b98b2e81cf2c64063cb350b062ca2048c4470caa02443a780250caa031c06dc00f0249031e046844d0caa1db40518091001a18842f486530c6201043a78383061e253c15540918bd2195462980c70dea4884007808d001a18841879383011a003431080e501be1aec151824b14a2039c020931b0121031e0638655004a02342f486530ba219541878c53259e1134051800f0aca0494178838301b5031e0518655011a003422686210bd2194c31885d1061e314c967800f0aca4b2c36d83830eda253c063412199260db208fc2f7093d039e19183b681b71dec4a640c7855609f43bd40a38146023465589b30146034c4728125014646a4655808d115a23942f49221117d028e32a80c70bd24b3c12680a30dc21b7c073800f01b5039e22988ac81b7194c31895050caa1cfc629824d235213047b381c7040a46e4288860d036609e4211832481a7003c32a40c7852e195204fc451001901ce403881d16764cb2017c4470a79005e0e98072802b01047a840138026005c03b80c7023e004c00a80170446007c09491ed016e01043d286f9013e088c00f834903d2049c3384017844626f40944015844604a44de811f0446007c063812923da010437f8769089a089428180130f4a1be404f80df2296332c2978a8523ca19c2009c11f0446007c063812923da010437f87690df20fe43d286ef01ce004c00a82250a06005c01782950446007c8f68769044a140c1fc844701a60f7c14c84bf0bb9034e111801f0ed2237c090805b1e5a06dc8d9405b8d0a00ec421402f8f021e9437781e301b6219431b84471be21a040178c5100c64672017c7d5038206eca6e916b0196099a00bc223018e04a437c80170dce193a00bc0c7023e0a6c111801f079a098409483f90f4a0e4402086ff002a039c377861b0c2a005c7b389410f9a088c00f91ed0dfe452c665805b0a5e15e200bc223003e47b43b482250a060fb403180d2802b11340734013805e0054009801101ce047c11180c7025247b437f86f907f201043d286ef002e02ac022844d2a3226f406980db0dfa40141f1880f12fa05041e482830302001a069c223003e11347d182250ed22b7425f841f07be216462888b1270e072483f87230261005e07380c7023e130466592fb0446007c09491ed00821bfc3b4844d044a140c25686150c36005c00984af0df21e948a580d30f1e016c5c7852f073e079a073c11f018e04a4020822323da0fe44de8223003e02dc073834903d23b74093cfd30616452c02d411f818e088c3d2812907f2049c3c08617171a047a093c2230f4a031c09483f902ae233c09381d882af055c0078218824f06cc0d887810c4a45fa063c0c707fe1e9420181d5035649cc11191ed137a088c09393b911c1049e4c08972818f1e9420181a706e6031c38e8398818f088c00f81590f4a031c1e68c7f1231031e0ad86372a1a0ffc3d28403034e1e041cb822323da007c0208159034a1bfc0ea837325f6031c4de81272386088c00f87690dde08943d38df10d020b3c016802f233a1ac417e87271fa5056e3d2840303aa49cc9dc415987fe1be43d28403034e238400d801d0e3227c40de873682af086c2eb838b134d04a611187b0824f113411641218d0a0bb4a6b411b83a24b5466841198f421b0c4a080250ea904568e9861b0c2a1802089c8830782483c9a14107a15a1d9c852410189c22cdc8e140f3a59e485a078c3b50495012e09281d1009503a63bc87870145034ea4080d281bb09a474040d98d260d92069c1af0f9a11ca05dd0c11f9a09ec665909a81471684966407f8bd6026405d807f0d221c549fc877d05ae008c96480d280ff3a4404680990fe603643d080a3034e003c06e937106da088c348915d0efa1b3c05d81e50f161d143bc80990fe6003c06880e901363754a71804100ce20f42338bfd00fe2e841d9909481d30e6431f947525cd036605d80990eb6234404680d301321fcc34881e50dfe19ac9c1840906ce036411b8637035d037605181a703521872060c24506d902ee05181a701321a440f287430e72) (ReplayFast.packedGroup 6 0x1d0c74888e70e36010c02892310f3501c61e8806b801e0f3a02cc6370c760762029cf891ece2692027d1ed1d22090a023c0fd0186205a01fcd9f153a134c255403b8082000201bc3a3094e1a3c3488470803315dc62d400d817e434417a82df1fb1000601d800108a23c2a000c00d00323d6401f908b006e430c01d85f700de548c0008691008e092c304837d009e42f428b85f7133a2e7c478821501320e4a027c03f008e422c00c89a91f9a3d640188149007613bc07688d50b621f6c8bb404780323d64006803f211601bc0008037218600ec11e9031008e1edc3d5804f217a43fc8bb404f8a2e0402023c00d047a40c400c8f59007e422c0188bf2801b00ec228800d007f00ec01b90c30dfe00fc19a803b08a23c2c01b90c3007e00647ac81471e063f340849031054e430438f864e807f00647ac803b08a23c2c0a3803721863c0c7e686ff0212088c11f90311d8a0a9c3db90c10f5647443288443216246f402c8531217a1a3c28b8c6d127e138426e816301fe0ff201dc0191eb200ec01f8149003e0924845403f80320d2c8538047009e422c4d4803b007e3f32027c0471f9a00ec01b90c300320d2c8538f590dfe092441d907d030e3a9c84d806b00e1011ea29803a807f170462b403b8076011c01b81f5218500ee00c8f591e16051c1a590a7006e430c7e682db206200ec84589a912b500ee2f586ff0ff500de00c8f5900763f3418085e5006e429c01f804f00f63c2c05b814700a501ee2e0804e80a7154ca97907d0d3642f2027c037214e00647ac803b156a3f3201fc037214e00ec7e680191eb2141c84593e900323d64845803b1f9a141c01b90a70602256c2e08f0a806f114401d8fcd0bca00647ac83010d3e3c2c0a380372116075c33186f11432200407b8001106a0d6c8e14037803200ec785869f0fea08fc01b86ef066900de00c8f59028e00ec7e685e5060200dc2838999217a1a6c83e80eb07624e1a01dc03b009e258400c8f590076486c84586f105f226c201dd453214e3c2ca2d885d0f8200ec81888312ac6422a01dcf0b28b6216444b80191eb2051c2a9907d0a0e08f48fa801119de422c019c6f10aa9006600185fb0066430c00c8f0b0006429ca2d885d0f82355c845883103e640c2019d39500050066a29800381f642f400184eb09d200cc853400381f642f47e68003217e0064845803b007e430c34185e50de2065c35a8f0b1196114442d8203214d00fe7e68003217e0064845803b01f642f401f907d00a6429c0c090b112b6112c7854053800642fc2909412807f000c8e090be80770bdc16e82ef218641f484d85eb0a421a1a00cc03f00321f7400190bf01f6115401d823f00f647bc2908e708077429c7e685e71e1640c405b805327d6034401d407b847e1b9435591ef02ee12740b48e70807f000c019d3b5217d006600190bf01f63f3400c8223047e315c853804d0a3e110c9718b708033000c85f8033213606343f28003217e00cc84d818d01f600643ee8fcd214e315c22d80b70e4618241ec83f9037e00ee0e380ba80673f3400190bf0032430c2f280fb217a1a0c3ee8f0b00661ad446090c10bd21bbc47640339196216ca2d90a7237201c200cc5210dfe27ca001c0fb217a3f3400190a7006617ac00c86ff007e080c62b803b0446426c4768070807f00cc00c8fcd0006429c07d90bd040600ec84d82e320fa03e4753800f236d00ee4298885030e41f45bc855700764e148258c89216900ee01f8655007500fe3a7803b84e2430200cc0330bd63f3400190a70076422c00c8f0b03ae256c0a6820305ba0bbc16d885d20fa426c81887c103ca03e43489167268202645a7832303220e14a1188410df60e3a00cd08b006617ac07d90bd1f9a00fc00c82dd05de41f484d80f90d22459c5a782f3060e1164225903111d60b9c8584019811a00fc05d91d1006617ac00190a70aea03ec85e8fcd216a20f41ea8dc520fa088c47580f90d22182400c81fc80673f3400190a70aea03ec85e90c30d0600cc84582f70de2065c6008f0b107a00fc04694da80671f7400190c3214e3f34785945b10b222c4019907d010a40b40cc90c080673f3486180fb217a000c8538f0b28b6216445887cb213615d429280f92801000e07d90bd1f9a064c4b590c308a21a0c7858033032e422c0ca9031016e014c22190b10a6643fc2ff85c9240621a44d781330f8203bc03e800300f506663918654832f179417b86f11a4226220cac60903c217b4026823f0caa10b48c4800f116e1b741be93cb0d39064e026819310da430a0c9cfcd2182178407d90bd0d3e1c940c988cb04f613b484d91b51ce1064e07d90bd1f9a430439284511e162c3c845868310ce223422190b100aa50b429990ff20fa1314215903101f233bc2ab8559091e2cf400d888b216903ee7e69513217e064c86081952116065c07d90c309fe1bc439281c91196233442d880513123c2c0cc8451214d066601d8bd681f7064c1c4851b01f650020cbc2f705ba0bbc861907d2136146c34780991c4106560c995131f9a35348618c87217e430427f90a704062164458827b010a09c484d907d10fe412a0c9c1931a9a03ec32a800f190e071c01291568327321c8459513217e3f3485384fd03264fa462b90c305de0a7484d41938446007c0eb41099f9a04240c98c848323)))) (q (q (ReplayFast.packedGroup 6 0x50ec221844d08461abc0bb91d5006d00b62f586ff0012003c365868f1a8e1b341d5809906ce0db403281b1035206e409b859d005a149c221844d025202ea016c6ff0012003c366836d0756351c2f5809906ce0194365868f0b3a04dc09d802d29a21a340128523001e01c4a3b804104ae375400b8e8080131bfc2f5837300120db411f800f016e1ae2004c6ff001e1b342f586ff0012188c00786cb0d1e08fc12481d3000638fc03c8527088601b4051400983a61bfc30c8609071a0da400492d51d724d7c05bc0031c7d028e1b980490651025603f8ea68123042c00a4087846a1a8a042c087024a27ec5428acf1762042c042801518f61884594408582160d8c0428b28810f3bbc59487a5234a0d7c0644085808201d4471407b8ec649641e7406b8082192429f4061a2da005a012c0850049005e00b8414807b114c01d8453011a03342258f67003e021c01e4017873e041a004c009002d006e00682808023004400d821314e1017e221844d001a05d2012c1c7001b0034012805f0e9e1cc2012c00d0bd2023496780d100be1bfc4ee80250e86003c03f8223047e091493087f315ba018425f844d088e0d841d684e700823f147839095130a07bc4f0406186e6003402f86ff13ba009403f87f306ce4b3c930823f001e17a40468c1d00ca17343188a2f075a4ce421f80610082266a030c04100f5017e4dd800c804b2794006c655014601ac006802500be003c15c8125075a09f438a8c1305fd017e8e8806b0caa028c00681a3004a0244136876c801b195403580a30e861ce4006809500bd003632a806b0572028c00791d106e602449cb85e9011a4b3c08c86bf13960184079879126722c2c00683ad054248c2006c0bf001a0594211826d06062b2405b90f6801b02fc75c800d0e3643dc83380e91e3d01ae32a806b0792028c1e58a1301221d3c0b180c7073a4e5c04692cf0c8247440d187630542557c992850b021201045b68bb31d3e2e42035c65500d60c3c32a40c78e9e0094a4f40b18cc21b62056c57d12c902a617580ff05ee0402023c0b1001e031c05880a9166a011c2ba812715e22404056801723da01044a1864d0caa033a056c003199648aa054c047166a2c343cc89b9125212cc59882c106824adc1fa4047966a049c07380b10aea2cc43cb8a25096624540af80cb0082195457883c1008e2ccc7f280ad01b212bca0b8187018a23a451380a9015603ec32b819a81b32cc43cb867b1192197c5718b23097e061a056c8bb116602b439787050add011e0af804103a21e94aab80d506be25a400b804723da033a065cb310f2e2894259891502be2c341a081cd019604545848b2281972ccc0c68847116602b49b3821f0e5e3f9457840b1921e2a8c2ba89110b0a2ca40598915144a2bc408583bf0162046451280ad166502c6598864b144a0714389926d19b61b8c9b3856f160605440b887ed102a09fc127828715c502b626789aa80cb08fc30f819e8007003c32a8045000602c42508189013625ca001c009000606241b9817b03060114054804f0c3a038c1da80d301ea195c8b3802d0b5a1bfc1b380cb06210026001818906e605ec022800900ca187432b829f015a03260098364815b03541b2406587ca00262508138800701940c4818b0306037406c80030fba00ec02289610312060c0c5806525aa0dcc0568855001203340648621126902b6007809b0caa02b206cc04512c20624032837301c203640048139801e026c32780ac81c306240c5818301bb10bc08d40d9808a060c0bd818906e6062c03292d500060d9405dc0bb012f2694064809d0cae0672001c1890306062c03292d506e601140018363047e092420187770ef2025c00480a91c5202ee066803a812f1a641b984ab08aa21cc28c83b50a7a033415780008007000c032818906e60364022818303164b544c780c90199000e0c48373008a060c0c5806525aa03644c78b69012e002425080bb01ba197414c81f9055e000a06ec18906e6019406c8097001207e41b48bbf2636352a06cc0bb030605ec0c48373031601140ce80d906d204fc32b831b063e04ec18b84930942037432e897081bb128404e897104b63a04253844301c102ee0c1817b0312062c0328045252a148c09c819d03f20dcc1b4813f0cae027404d80bb01b904e60328523003e06241b9809700121152032c13900ca03660c481f880cb060c022819702721be40228961030606540c483730ab603649e38365077a087403281bf054a25ca06cc6f925c6182406c419783721f520cac621027301146b5888f18b6062402288910271064e0218ea708e903ae066800080e703ac184807282b71e7c0ad40938a2e024a0aec6c302b9026604c94228047008c16541918bde0a420c6c1cd0979061e0ea8610830317543d941778f720df20b4cfa30bb5058e3a7802482b31e1c3b940bd87d602f2099c5eb067104b615686b28213142c296800682030b8417c8f2e81ff15044ba82df05d503f6611922881f702a405580c503aa258c1bd812d1aba195c13a40c39592049406140f782a60c3a077c997103103b62488ac8807b386c01e40c3844e005204fc621013d021622680848177003c4ee40b791ce042c5d04085808201ec00080cd0886056203dc5f30ca617446568c530caa0004046872b0542068c8ac85230e9e) (q (ReplayFast.packedGroup 6 0x4e8fd804100261bbc004800d089a02340278f0f215a3f4c01680a7219e1e14017850300b608a483f8315206900be00484af06822c345128b35008e02145984013a3f601040468009059a1b3434f836706da0cbc2578013005e0eec0ad83f1108e22cc1e987350e5e02b463585890e0a2b5ca2f8ba4805f0cbc006808d00120b3434f836d06ce004c0208d47089a12bc5ca8c17097e301432f81130aea0182009c041001212bc6398c1b17820ecc096855d16e61964010400983aa00242028013089a0024aab802d001a4d748f684df00ae0fb406f844703aa101404680d11632012c017891b0082205c6288af080970f1c0c78817009500be004935d089a555c016800d23da137c02b83ed01be111c25f81d5080a0234068802f076e012c2cf84e709162bc2025c52f0706122c577402f8b9a257c8b6852f02220c12004c04b005e1134054805d00120c3c940405d805e111c02580a9263647b406f85b303aa003422687ff016201e402e861d062e010405240b1805e2732054d1ed06d204bc151404b805e111c4f980df23da012c62d931b05320da405482fe805f0234053861f005d029e01683b4805f1134154830f005e02c40538a8d07da149a053c0b1005e526c3ba808d2a460c3c25f844d016e1494053856a816f02c4017830f0552164425f844d07da14ac6a3885707ad02c601784e729361de43ba808d2a460c3c1548223001a113405884d50f164a4405b855f0a2a18fc43f9221015204c402084ba816f113405b40b1861e0aa422680b1016f0fb44da40b1861e2a34154402fa9361ddc18784bf001a113405880b718b623e401784d90b2e058205bc0b10b9a0c3c366949b0eee111c25f800d089a0bfc62d88f9005e0a6426c811f0b2e11b49108b5a81630234a91878b29361ddc18782a9088e186462d8c09005e4c6c2a184db027a0c741108a0d04b227aa00cc00f01a6424415f808d1e0a420c0c48018814f351c1a1846d081e2f4a052cba51d0225c432580ce8147428405f88f7057d02560168784810b073407e407185424774158406d811a03c4016824a80cb2e545de80b116850166562810b1729015e1ff87a5240e0d7c032807100ae0254042852b2386028c0368059287501b6ab1806c81471e94a8a8736812b015c038806500825462032c7a500ca49cc0924065812a1ed4032409587fe01c402b870b00f3000c8db406580ca355c1ff406580ca01c601683fe80cb0ffc032835f06c6004c578406580ca03e40fc91b680cb435c1b1865d16020194009814a80cb0d8c06480d480af0ffc01286ff0826015c1b1804106be01943d2801324e60f1457880b90edd015e03883ff127602cc1af836306d638fc02b40718f4a481c3d2846e80cb558c1ff40438eb20d644ca403790ea04340878ab28033051c00a40098bd61bfc3fd87950872188c302936100320dcc004928113e604cc49786bb0d8a149a016c043003200b43f98064805b01c400c80090dfe00942f58ea706864a443fd822f048a01e4053802d2526110c226851d29ba06045d289710afe0ad40c986730c1500b603c80430dfe0d0c00c822f048a17ac3fd92911a8e3a9c038802d0012009404a844729ba25c401b826304ca010497d8bdf00c1025600c8ea70dfe17ac3fd802d00f2029c0128041113501e637f8343003208bc122806c80e31bfc36686ff0bd61b3c02187a300321bfc347868b138a316a021c6ff0086223c37f85eb29da010e37f836700321b44038823f005a019404a80a70fba0dcc37f80250bd630ac0218c1d065a1ae43c392d3189e14745ae889a80871b4411f8065012a30ac03886ff01821f7400c8373004a17ac2238dff12e201e419686b90f0e22046278b5d008501e60d481b906de010402140718dfe030400c806d804a25ca032c009016500de3528041032500b637f88f90dfe3a040168433088e0104075802d006e111c22586ff0bd63074a7386ca806f00b4223860700821bfc2f58e810866188c075823f012a03dc743402d8dfe00b4740931b06d2054c1b3402d80320dcc37f85eb005a4ebc0a78546805b1bfc2f58e8129ba1b2a00cc0090166002437f85eb022e08fc0168447097e006436586cd07b21e4c26494dd0f720fe41ae8add26721e443744019805a111c37f85eb006e17342ea868f0d7e006201bc7510e7a00b425f844d022e08fc37f85eb013200249c1877d006e0d9c1e78c2b0f220fb4a508a0b0f1601ec51d846b103d00de08b86ff27060fe40a9835d07921d443a3844d022e088cab186ff0bd6026400480252672139c3c883ed01be149c032861d020600da032c4e70282133c05280378082251a016c117047e023437f85eb0132002401294a1005a1e2c01b83f9050100de99c82a106ce0f3c4128c2b04ba0de431b94e3080100b62f586ff0012023408b861905423074a5080370e8e02642e6868f0d7e1324032802d06cd00de04c86cb07ae0f64345839b07f20fec8ef8898805b0104000802d23be19b4145402d82b2316a004c009031e1bfc016800f0bd61b2c3468d4728460eac11f8245004a01b435c81b1072e00da036c5eb0dfe00b400794231bf2351c1228025006f50ec4b9402d80121bfc4f986ff0b2a4a02004c009022e002401686ff07f60f1c2f58099000608fc37f800f0bd61b2c251868f1a8e1b341a183ab0a4e) (ReplayFast.packedGroup 6 0x40d411e81910102288a008c03d1e1e01547af860f0f7a225c3db9091028a14c429990c70022433c2838032802317bc848803d1e1e3d7c347851718da138400e907f05be01cc81a823d0c12499c0c8828f0035002685680111fa6005c7af800902da00a200bc061219e00fc44d80d7002d00fe022803e80c342b40088fd328b62174402898900424242008c4a11ebe051c0308065002101867af806700c2111c8594067a15a178c74890ce80cb000425b8a9080c301540a390ad006a141420f885d0f8201f411191ec80bf00e40a484d680bb00b43d840398082019a013c655004b003c014401b804e059c18686e107d100360208029000600340c7802d254200942978c27002e00e404e948100ba188437c870103b2185430d863508e61c5c00d405d804a0034014818f000600b4950852f184e00e400b94812ac6003c0be818502da017431a806109321e4c007816d004a0e4450d846080bb009401692a10a5e309c01c8447002e088c30f861902d218b402f80a10f260e42006c02902fa063c001818500924fd401693a7089a110c2948001001a011c082805d238500662268001090e2742003c0070031017e0038bd2800b0014a42405d800e025a02dc0050ba50166003885480af00141a4404f800a0cf2025c00525f1011e00280cc80870014041403f800a536a01dc00517c500de0029488805f00148a5402b800e0a4a014c0050165006e003837c802b00144ff4011800a267a006c0050f920002003cf67000b00ac002808d014e001400a836d0036001c0468c1d000a00541b28951008200340128b0b002200a412a80a28053001401280070f4200a409083751c521c4c2b188d880532b044f7401b800e023460e8005002a0d944a882a1008200341e783d90e2a1e84090801108d21994a8680ef1be100465858005009e00444c988e7041a1c6a00ac007011a075400d400d801a011c58c400d802254ec062808d000e47345988b0d144a2a8c3cf8178800b001c0468005005600547c4947508a9001646b802908860d3c0068005000e010453e401580561e4446b8029236e0052015c1d1001a02340038280800b0014014c08d000e075418782b2800b001446b83028047053453c4005800a4fd4002809f011a1ec400285ed000e004402f9523183a110c740854326361dfc3c387bb00e20744a3a88dd0c7d0016006832b081a01dc02087b1044602340038c1d00da0a0401584d71f86548c3e8860903aa026c4f881ed04ee05fc72c83c30ea21d1c0028ca51a1e18f44844019886600fa00ac011002a264c47380910e350056008804311cd004e02293ec8023001c01d40098bce048c4694007801202340088041005e015c00c80070b02008c16680bd109a1fbc5d083b3002a004c2ba8ba114f22b24061810b02e6163c61a4015804600640038ba10012003402b808d059a29e4008875d00262b2408583ed0029008e00887a100ae002400680230aea012a011c011001e0064020802f000e29e461c8135109a1fbc5d083b30022015c006844d1592042c0b98c3502ba04946304019801201643108aae800f015c0208011001a11340118019000e003c53b80370b3232640144007804600bc25781f71762316402d800680330064011c057002200242268013004614bc295858f07c20174ab18009011a015c3c2804101be0394628847503f623c202ec041001a00540a186a680b7192c33089a280af01ac034801100ba003c3618125005e0024006844d006e016c02b80bf00fe1bdc3a883cf015e0c14032849680d701a4004801100ba003c50986c3024a00bc02084af149e00dc02d86f30dc202fc32580af0cb248a2034c0090cb6004402e800f15921b0c613802f00820024061807f0dee2e8402d816f01da30d439e8751079e02bc03d8065a00a28ea02ec05d1872010401780590012160405e884b116a12bc25f867c80bb017402c802f008200445488bbd18e20ecc2a589ad18ca21343f7800f00123db40178bbd07662a440e680110d4e2b5c0aa82c90a9a05c4635857518b20544095405d80b200bc02084af00ba364442588b50c9619e202ec02f00220024007805b8766208a02cc009069d015e0928015006f00dc034404b801e173a017c00914da004c02c8c17008200345fe864b1ebe008e0098b0a8033036c0084013801e004602080110026002432d40138026004400485490012008c00c817e8047004c008800d004600bc0278021009607944b6896f0c92033a025c0ab01be00240468129012900be00691fb2141008e0088a79002600241ec8ac902162c2c05f402180062c2a009cba1002300340098021008204c48488021178200840988009002600340468023155e293c1a78a4d177a1b8497880110f1201aa011c009016a12bc5ca83bb00c900860208013001a0084011864d2121008e6398021002600340a140218042008c1a38a948047002460d4021801200bc1a38aaf149e305c01186590cc200845ac4023805e0d1c0048c170f2e0d3c52786e1155e004c8c7895d0782193425792110cf6305446188bb0fde22cca578c0b00462b142c482c88047004c0048022805f002453683c10c9a004c00484af0f322abc527834f120a1b848c78a91005e220c9088de311762a3c50988b3295e2a14011c59102360f4401189de805f19643308021146d))) (q (ReplayFast.packedGroup 4 0x41958041001a09dc00cc007004a04c2000c041004a00f40b5802d00ba17ac3108051000200bc56940178656012c4b940119512192462c400f804e001c00786a9065e003c7618c1b068e2f02000ca790022005c9fa93ad088601242268001276a0064006818f16da23143c88053045500669d6844d00024ed423a804e802f016c00c4011804e001a004c8f7017d001e003803d1e1d001e0038009002217b422692990002432c02d8156800f001c856803500de004400b84e70836217440284a11fa6006c84882351312021c89a90cf214241fc2f588ad0131006e01080108007000c02284a102d64d344b94017800e42b46138503219e00b40119090800f00442f692992196113422180110bda321c00090b30022013486384e90a66005c02380071861005e62a8d9f0115004600895631fa600f47878f5f002e42b401690cf156a08a481a830109be051c469855302da41fc99c8cee802f4fd47e98f5f002200b48678301089a015c0004011807a3d7c7879091028a005c0088443216500467af803d1e1e42440a2803100aa00447e982f527a608d467f85b10b5e022430790ad0fb61edc86387ab26ea14c40494011807a3d7c7879091028a004400bc00914f100469f7803d1e1e01542138f5f2122051430787b70f5600449ba91bd0bfa) (q (ReplayFast.packedGroup 3 0x3e0008041000e09ec68e9094801b0004020832b001a000c23a801880070cac00089730136005c001817b023a060c02c87b10056023a006c32b000225cc04d8041000e003400a80170006004c26b922b074a003c01d84f0801f0094020801118220d540074015801a006c0008041000e0094195803908ea007c8e280630f8a004462c8649002a00747e28fc71f9e16e4455401f80020cac01d8972801b0cac0008973003e00ec006401f808a35aa006c041000e00940068a1a803b0004020800704f642546e2822300ea007c499401b80020104003832b214609ec7ea400d80020cac01c8041000e2e4c13d928e8003) (ReplayFast.packedGroup 2 0x9432a832b000225cc04d800500020cac4b98037008a00e402080070006193453c8009028e1192001c001065625cc04d8005001a0cac0008973013601040038025005a017426b822308f6139c001803900be010c54c864b0c8a003c7e288c71dba3f1c929800b0369)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35541 : (runProg 6 (evenMask 217) (s35541,get4 s35541 0) p35541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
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
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h22 h44 h48 h70 h76 h86 h88 h90 h100 h102 h108 h112 h116 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35541 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,Z7247,(R u1 Z3 1)⟩,⟨Z938,(R (R Z4890 u48 48) u112 112),Z938,Z938⟩,⟨Z1655,(R Z5723 u102 102),Z1655,Z1655⟩,⟨(R Z2619 u52 52),Z6447,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R Z167 u36 36),Z3691,(R Z7500 u88 88),(R Z167 u36 36)⟩,⟨(R u22 (R Z1101 u6 6) 22),(R Z5030 u76 76),(R u22 (R Z1101 u6 6) 22),(R u22 (R Z1101 u6 6) 22)⟩,⟨Z1932,Z5915,Z1932,Z1932⟩,⟨Z2912,Z6598,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z449 65),(R Z4040 u120 120),Z7648,(R u65 Z449 65)⟩,⟨Z1308,Z5246,Z1308,Z1308⟩,⟨(R u44 Z2149 44),Z6139,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u116 Z3115 116),Z6791,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z707,(R (R Z4680 u48 48) u112 112),Z707,Z707⟩,⟨Z1478,(R (R Z5518 u90 90) u120 120),Z1478,Z1478⟩,⟨Z2358,Z6264,Z2358,Z2358⟩,⟨(R u127 Z3254 127),Z7131,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3560,(R Z7293 u88 88),(R u65 Z27 65)⟩,⟨Z969,(R Z4930 u76 76),Z969,Z969⟩,⟨Z1737,(R (R (R Z5792 u48 48) u102 102) u112 112),Z1737,Z1737⟩,⟨(R u116 (R u100 Z2693 100) 116),Z6480,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩⟩,⟨⟨(R u65 Z233 65),Z3741,(R Z7520 u88 88),(R u65 Z233 65)⟩,⟨(R u22 Z1184 22),Z5066,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2019,Z5978,Z2019,Z2019⟩,⟨Z2969,Z6628,Z2969,Z2969⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4322,Z7696,(R (R Z506 u76 76) u90 90)⟩,⟨Z1381,Z5285,Z1381,Z1381⟩,⟨Z2181,Z6170,Z2181,Z2181⟩,⟨Z3175,Z6837,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4748 u76 76) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u22 Z1502 22),(R (R (R (R Z5555 u48 48) u90 90) u102 102) u112 112),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2401,Z6323,Z2401,Z2401⟩,⟨(R u127 Z3291 127),Z7177,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,Z7397,(R u65 Z64 65)⟩,⟨(R u116 Z1006 116),(R (R Z4967 u76 76) u90 90),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u100 Z1845 100),(R Z5816 u102 102),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2753,Z6527,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z331 79),Z3830,(R Z7550 u88 88),(R u79 Z331 79)⟩,⟨Z1202,Z5137,Z1202,Z1202⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),Z6008,(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨Z3002,Z6696,Z3002,Z3002⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4408 u48 48) u90 90) u112 112),Z7768,(R Z562 u76 76)⟩,⟨Z1403,(R Z5424 u90 90),Z1403,Z1403⟩,⟨(R Z2238 u108 108),Z6199,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3212,Z7056,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z755 79),Z4800,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u22 Z1518 22),(R (R (R Z5583 u48 48) u90 90) u112 112),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2528 113),(R Z6368 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,(R Z7202 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,Z7434,(R u65 Z118 65)⟩,⟨(R Z1071 u86 86),(R Z4990 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1894,(R Z5851 u120 120),Z1894,Z1894⟩,⟨(R u63 Z2815 63),Z6563,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u70 Z390 70),Z3874,Z7587,(R u70 Z390 70)⟩,⟨Z1292,Z5215,Z1292,Z1292⟩,⟨Z2133,(R Z6115 u88 88),Z2133,Z2133⟩,⟨(R u127 Z3051 127),Z6752,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4542 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1429,(R (R (R Z5477 u48 48) u102 102) u112 112),Z1429,Z1429⟩,⟨Z2328,Z6230,Z2328,Z2328⟩,⟨(R u63 Z3232 63),(R Z7094 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4845 u48 48) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5648 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2548 49),Z6404,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3418,Z7223,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3500,Z7256,(R u1 Z8 1)⟩,⟨Z943,(R (R Z4900 u48 48) u112 112),Z943,Z943⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5730,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6454,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨Z179,Z3701,(R Z7504 u88 88),Z179⟩,⟨Z1153,(R Z5041 u76 76),Z1153,Z1153⟩,⟨Z1941,Z5958,Z1941,Z1941⟩,⟨(R u49 Z2932 49),Z6604,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z459,(R (R Z4110 u76 76) u120 120),Z7665,Z459⟩,⟨Z1343,Z5260,Z1343,Z1343⟩,⟨Z2153,Z6146,Z2153,Z2153⟩,⟨(R u63 Z3127 63),(R Z6796 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u70 Z714 70),(R (R (R Z4712 u48 48) u112 112) u120 120),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1482,(R (R (R Z5528 u48 48) u90 90) u112 112),Z1482,Z1482⟩,⟨Z2368,Z6290,Z2368,Z2368⟩,⟨(R u127 Z3258 127),Z7144,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,(R Z7308 u88 88),(R u65 Z31 65)⟩,⟨Z973,(R Z4935 u76 76),Z973,Z973⟩,⟨(R Z1786 u36 36),(R (R Z5799 u102 102) u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2707 49),Z6491,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u70 Z275 70),Z3756,(R Z7525 u88 88),(R u70 Z275 70)⟩,⟨Z1189,(R (R Z5098 u48 48) u112 112),Z1189,Z1189⟩,⟨Z2027,Z5984,Z2027,Z2027⟩,⟨Z2981,Z6647,Z2981,Z2981⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4354 u48 48) u112 112),Z7710,(R Z510 u90 90)⟩,⟨Z1390,(R (R Z5294 u48 48) u112 112),Z1390,Z1390⟩,⟨(R Z2185 u108 108),(R Z6178 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3196,Z6879,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z743 79),Z4757,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1506,(R (R (R Z5562 u48 48) u90 90) u112 112),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6342,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,Z7186,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3616,(R Z7402 u88 88),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u116 Z1016 116),(R (R Z4972 u76 76) u90 90),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u100 Z1851 100),(R (R Z5828 u48 48) u112 112),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u22 Z2768 22),Z6536,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z341 79),Z3847,(R Z7556 u88 88),(R u79 Z341 79)⟩,⟨Z1260,(R (R (R Z5161 u48 48) u102 102) u112 112),Z1260,Z1260⟩,⟨Z2107,Z6023,Z2107,Z2107⟩,⟨Z3012,Z6712,Z3012,Z3012⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4456 u48 48) u112 112),Z7806,(R u44 Z581 44)⟩,⟨Z1407,Z5436,Z1407,Z1407⟩,⟨(R u44 Z2246 44),Z6204,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3217,(R Z7068 u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z761 15),(R Z4810 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1530,Z5600,Z1530,Z1530⟩,⟨(R u113 Z2532 113),(R Z6375 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3392,(R Z7206 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,Z7442,(R u65 Z129 65)⟩,⟨(R u22 Z1077 22),(R Z5004 u76 76),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1913,(R (R Z5859 u48 48) u112 112),Z1913,Z1913⟩,⟨(R u127 Z2849 127),Z6568,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z406,Z3879,Z7610,Z406⟩,⟨Z1296,(R Z5223 u90 90),Z1296,Z1296⟩,⟨(R u44 Z2137 44),Z6122,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3062 127),Z6760,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4606 u48 48) u102 102) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5489,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2339,(R Z6238 u88 88),Z2339,Z2339⟩,⟨(R u63 Z3238 63),Z7098,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u22 Z875 22),Z4853,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5659 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6411,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3452,Z7228,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3527,Z7270,(R u65 Z19 65)⟩,⟨Z951,(R (R Z4912 u76 76) u102 102),Z951,Z951⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5737,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z6462,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3719,(R Z7510 u88 88),(R u1 Z206 1)⟩,⟨Z1171,(R (R (R (R Z5051 u48 48) u76 76) u112 112) u120 120),Z1171,Z1171⟩,⟨Z1978,Z5963,Z1978,Z1978⟩,⟨(R u113 Z2947 113),Z6614,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z478,Z4212,Z7677,Z478⟩,⟨Z1364,Z5266,Z1364,Z1364⟩,⟨Z2167,Z6155,Z2167,Z2167⟩,⟨(R u127 Z3152 127),(R Z6805 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z720,Z4732,Z720,Z720⟩,⟨Z1492,(R Z5535 u90 90),Z1492,Z1492⟩,⟨Z2381,Z6298,Z2381,Z2381⟩,⟨(R u127 Z3262 127),Z7159,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,(R Z7313 u88 88),(R u1 Z37 1)⟩,⟨Z981,(R Z4954 u76 76),Z981,Z981⟩,⟨Z1791,(R (R (R Z5803 u48 48) u102 102) u112 112),Z1791,Z1791⟩,⟨(R u113 Z2732 113),Z6496,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u86 86) u102 102),Z3773,(R Z7532 u88 88),(R (R (R u70 Z296 70) u86 86) u102 102)⟩,⟨(R u22 Z1193 22),(R Z5108 u90 90),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2033,Z5992,Z2033,Z2033⟩,⟨Z2986,Z6659,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z519 15),Z4366,Z7721,(R u15 Z519 15)⟩,⟨Z1395,(R (R (R Z5307 u48 48) u112 112) u120 120),Z1395,Z1395⟩,⟨Z2189,Z6186,Z2189,Z2189⟩,⟨Z3200,Z7041,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z747 79),(R Z4770 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1510,(R (R (R Z5568 u48 48) u90 90) u112 112),Z1510,Z1510⟩,⟨(R u49 Z2511 49),(R Z6354 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,Z7191,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z7412,Z88⟩,⟨(R u22 Z1027 22),(R (R Z4977 u76 76) u90 90),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5836 u120 120),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6544,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨Z353,Z3858,Z7567,Z353⟩,⟨(R Z1282 u90 90),(R Z5175 u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2112,Z6102,Z2112,Z2112⟩,⟨(R Z3016 u90 90),Z6736,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z618,(R (R Z4500 u48 48) u112 112),Z618,Z618⟩,⟨Z1411,(R (R Z5450 u48 48) u112 112),Z1411,Z1411⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),Z6210,(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨Z3222,(R Z7083 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z786 79),(R Z4815 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5606,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2536 113),(R Z6386 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3397,(R Z7211 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z147,Z3666,Z7472,Z147⟩,⟨(R u22 Z1083 22),(R Z5010 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z1920 u102 102),(R (R (R Z5869 u48 48) u112 112) u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2869,Z6575,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z426 1),Z3885,Z7632,(R u1 Z426 1)⟩,⟨Z1300,(R (R (R Z5231 u48 48) u90 90) u112 112),Z1300,Z1300⟩,⟨Z2141,Z6128,Z2141,Z2141⟩,⟨(R u44 Z3087 44),Z6767,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4634 u48 48) u112 112),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1452,(R (R Z5504 u48 48) u112 112),Z1452,Z1452⟩,⟨Z2345,Z6247,Z2345,Z2345⟩,⟨(R u63 Z3244 63),Z7107,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z888,Z4858,Z888,Z888⟩,⟨Z1628,(R (R Z5683 u48 48) u112 112),Z1628,Z1628⟩,⟨(R u113 Z2572 113),Z6423,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3458,Z7237,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,Z7281,(R u65 Z23 65)⟩,⟨Z964,(R (R Z4923 u76 76) u90 90),Z964,Z964⟩,⟨(R Z1733 u36 36),(R (R Z5748 u48 48) u112 112),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u116 (R u100 Z2683 100) 116),Z6468,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3730,(R Z7514 u88 88),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1179 u88 88),(R (R Z5055 u76 76) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2007,Z5968,Z2007,Z2007⟩,⟨(R u113 Z2956 113),Z6623,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z484,(R (R Z4240 u48 48) u112 112),Z7689,Z484⟩,⟨Z1371,(R (R (R Z5281 u48 48) u102 102) u112 112),Z1371,Z1371⟩,⟨Z2171,Z6164,Z2171,Z2171⟩,⟨(R u127 Z3163 127),Z6822,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4739 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1497,(R Z5540 u90 90),Z1497,Z1497⟩,⟨(R (R Z2396 u102 102) u112 112),Z6311,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3268 63),Z7172,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,Z7330,(R u1 Z44 1)⟩,⟨(R Z995 u52 52),(R (R Z4963 u76 76) u120 120),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R u100 Z1799 100),(R (R (R (R Z5811 u48 48) u102 102) u112 112) u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2743 113),Z6508,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z300,Z3826,(R Z7544 u88 88),Z300⟩,⟨(R u22 Z1197 22),Z5127,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R (R Z2051 u36 36) u48 48),Z5999,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨Z2991,Z6670,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z551 79),(R Z4394 u90 90),Z7750,(R u79 Z551 79)⟩,⟨Z1399,(R Z5311 u120 120),Z1399,Z1399⟩,⟨Z2230,Z6194,Z2230,Z2230⟩,⟨Z3208,Z7046,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4780 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u22 Z1514 22),(R (R (R Z5573 u48 48) u90 90) u112 112),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2524 49),(R Z6363 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,Z7195,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,Z7424,(R u1 Z104 1)⟩,⟨Z1064,(R Z4984 u76 76),Z1064,Z1064⟩,⟨Z1873,(R (R (R Z5847 u48 48) u112 112) u120 120),Z1873,Z1873⟩,⟨Z2806,Z6554,Z2806,Z2806⟩⟩,⟨⟨(R Z377 u6 6),Z3863,Z7578,(R Z377 u6 6)⟩,⟨Z1287,(R (R Z5188 u48 48) u112 112),Z1287,Z1287⟩,⟨Z2121,Z6108,Z2121,Z2121⟩,⟨(R u63 Z3037 63),Z6748,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4528,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1415,(R (R Z5460 u48 48) u112 112),Z1415,Z1415⟩,⟨Z2300,Z6220,Z2300,Z2300⟩,⟨Z3226,(R Z7088 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4827,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5628 u48 48) u112 112),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2540 113),(R Z6395 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3410,Z7216,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3682,(R Z7490 u88 88),(R Z163 u36 36)⟩,⟨(R u22 Z1091 22),(R (R (R (R Z5025 u48 48) u76 76) u102 102) u112 112),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z1926,Z5874,Z1926,Z1926⟩,⟨(R Z2882 u52 52),Z6586,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u65 Z440 65),Z4008,Z7641,(R u65 Z440 65)⟩,⟨Z1304,(R Z5238 u102 102),Z1304,Z1304⟩,⟨Z2145,Z6134,Z2145,Z2145⟩,⟨(R u116 Z3106 116),Z6777,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z4660 u48 48) u112 112),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1468,(R Z5509 u90 90),Z1468,Z1468⟩,⟨Z2354,Z6255,Z2354,Z2354⟩,⟨(R u127 Z3250 127),Z7121,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z922,(R (R Z4879 u48 48) u112 112),Z922,Z922⟩,⟨Z1644,(R (R (R Z5702 u48 48) u112 112) u120 120),Z1644,Z1644⟩,⟨(R u113 Z2576 113),Z6436,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3465,Z7241,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,Z7249,(R u1 Z4 1)⟩,⟨Z939,(R (R Z4894 u48 48) u112 112),Z939,Z939⟩,⟨(R Z1656 u88 88),(R Z5724 u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6448,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨Z173,Z3696,(R Z7501 u88 88),Z173⟩,⟨Z1129,(R (R (R Z5032 u48 48) u76 76) u112 112),Z1129,Z1129⟩,⟨Z1935,Z5918,Z1935,Z1935⟩,⟨(R u49 Z2920 49),Z6599,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4062 u76 76),Z7650,(R u65 Z450 65)⟩,⟨Z1309,(R (R Z5254 u48 48) u112 112),Z1309,Z1309⟩,⟨(R u44 Z2150 44),Z6140,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3120 u108 108),(R Z6793 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z4694 u48 48) u112 112),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1479,(R Z5519 u90 90),Z1479,Z1479⟩,⟨Z2365,Z6272,Z2365,Z2365⟩,⟨(R u127 Z3255 127),Z7133,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3563,Z7296,(R u65 Z28 65)⟩,⟨Z970,(R Z4931 u76 76),Z970,Z970⟩,⟨(R u100 Z1753 100),(R Z5796 u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R u116 Z2695 116) u120 120),Z6486,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3742,(R Z7521 u88 88),(R u65 Z237 65)⟩,⟨(R u22 Z1185 22),(R (R Z5069 u48 48) u112 112),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2022,Z5980,Z2022,Z2022⟩,⟨Z2972,Z6631,Z2972,Z2972⟩⟩,⟨⟨(R Z507 u76 76),Z4326,Z7703,(R Z507 u76 76)⟩,⟨Z1382,(R (R Z5288 u48 48) u112 112),Z1382,Z1382⟩,⟨Z2182,Z6172,Z2182,Z2182⟩,⟨Z3177,Z6841,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z739 15),(R Z4749 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1503,(R (R (R Z5556 u90 90) u102 102) u120 120),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6327,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3294 127),Z7178,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R Z7399 u88 88),(R u65 Z65 65)⟩,⟨Z1010,(R (R Z4968 u76 76) u90 90),Z1010,Z1010⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5819 u48 48) u112 112),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u22 Z2757 22),Z6528,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u79 Z334 79),Z3831,(R Z7551 u88 88),(R u79 Z334 79)⟩,⟨Z1235,(R Z5139 u102 102),Z1235,Z1235⟩,⟨Z2083,Z6014,Z2083,Z2083⟩,⟨Z3003,Z6699,Z3003,Z3003⟩⟩,⟨⟨(R u44 Z574 44),(R Z4420 u90 90),Z7774,(R u44 Z574 44)⟩,⟨Z1404,(R (R (R Z5427 u48 48) u90 90) u112 112),Z1404,Z1404⟩,⟨(R Z2240 u108 108),Z6200,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3214,Z7058,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z757 79),Z4801,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1519,(R (R Z5585 u90 90) u120 120),Z1519,Z1519⟩,⟨(R u113 Z2529 113),(R Z6370 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3363,(R Z7203 u88 88),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,Z7435,(R u65 Z126 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z4998 u48 48) u76 76) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1897,(R (R Z5853 u48 48) u112 112),Z1897,Z1897⟩,⟨(R u63 Z2826 63),Z6564,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u70 Z392 70),Z3875,Z7595,(R u70 Z392 70)⟩,⟨Z1293,(R (R Z5218 u48 48) u112 112),Z1293,Z1293⟩,⟨Z2134,(R Z6116 u88 88),Z2134,Z2134⟩,⟨(R u127 Z3056 127),Z6753,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4544 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1438,(R (R Z5478 u102 102) u120 120),Z1438,Z1438⟩,⟨Z2329,Z6231,Z2329,Z2329⟩,⟨(R u63 Z3234 63),Z7095,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4846 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5650 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),Z6406,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3420,Z7225,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3505,Z7263,(R u1 Z9 1)⟩,⟨Z948,(R Z4901 u120 120),Z948,Z948⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5734 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z6456,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3703,(R Z7505 u88 88),(R u100 Z180 100)⟩,⟨Z1154,(R (R (R Z5043 u48 48) u76 76) u112 112),Z1154,Z1154⟩,⟨(R Z1948 u6 6),Z5959,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u113 Z2940 113),Z6606,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z471,Z4130,Z7671,Z471⟩,⟨Z1355,Z5263,Z1355,Z1355⟩,⟨Z2154,Z6147,Z2154,Z2154⟩,⟨(R u63 Z3128 63),(R Z6799 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z4714 u48 48) u112 112),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1483,(R (R Z5529 u90 90) u120 120),Z1483,Z1483⟩,⟨(R Z2369 u48 48),Z6291,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3259 127),Z7148,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R Z7309 u88 88),(R u65 Z32 65)⟩,⟨Z975,(R Z4936 u76 76),Z975,Z975⟩,⟨(R Z1787 u36 36),(R Z5800 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2719 49),Z6492,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u70 Z284 70),Z3763,(R Z7527 u88 88),(R u70 Z284 70)⟩,⟨Z1190,(R Z5099 u120 120),Z1190,Z1190⟩,⟨Z2028,Z5988,Z2028,Z2028⟩,⟨Z2982,Z6648,Z2982,Z2982⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4356 u48 48) u112 112),Z7714,(R (R Z511 u76 76) u90 90)⟩,⟨Z1392,(R Z5295 u120 120),Z1392,Z1392⟩,⟨(R Z2186 u108 108),(R Z6179 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3197,Z7038,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4764 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1507,(R (R Z5563 u90 90) u120 120),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6343,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,(R Z7188 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3617,(R Z7404 u88 88),(R u65 Z69 65)⟩,⟨(R Z1017 u88 88),(R (R Z4973 u76 76) u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R (R Z5832 u48 48) u112 112) u120 120),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u22 Z2769 22),Z6539,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u79 Z343 79),Z3848,(R Z7562 u88 88),(R u79 Z343 79)⟩,⟨Z1273,(R (R Z5162 u102 102) u120 120),Z1273,Z1273⟩,⟨Z2108,Z6026,Z2108,Z2108⟩,⟨(R Z3013 u90 90),Z6731,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u44 Z583 44),Z4470,Z7813,(R u44 Z583 44)⟩,⟨Z1408,(R (R Z5439 u48 48) u112 112),Z1408,Z1408⟩,⟨(R u44 Z2252 44),Z6206,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3218,Z7070,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z763 15),Z4811,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1536,Z5601,Z1536,Z1536⟩,⟨(R u113 Z2533 113),(R Z6376 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3393,(R Z7207 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,Z7443,(R u65 Z130 65)⟩,⟨(R u22 Z1078 22),(R Z5006 u76 76),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z1917,(R (R (R Z5863 u48 48) u112 112) u120 120),Z1917,Z1917⟩,⟨(R u127 Z2850 127),Z6570,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3880,Z7617,(R u1 Z414 1)⟩,⟨Z1297,(R Z5224 u90 90),Z1297,Z1297⟩,⟨(R u44 Z2138 44),Z6123,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3063 127),Z6762,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z669,(R (R (R Z4608 u48 48) u102 102) u112 112),Z669,Z669⟩,⟨(R Z1445 u76 76),(R (R Z5490 u48 48) u112 112),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2342,Z6242,Z2342,Z2342⟩,⟨(R u63 Z3239 63),Z7100,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u22 Z877 22),(R (R Z4855 u48 48) u112 112),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1606,Z5662,Z1606,Z1606⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6412,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3454,Z7230,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,Z7274,(R u65 Z20 65)⟩,⟨Z960,(R (R (R Z4917 u48 48) u76 76) u112 112),Z960,Z960⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5739 u48 48) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z6463,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3725,(R Z7511 u88 88),(R u1 Z213 1)⟩,⟨Z1174,(R (R (R Z5052 u48 48) u76 76) u112 112),Z1174,Z1174⟩,⟨Z2001,Z5964,Z2001,Z2001⟩,⟨(R u113 Z2952 113),Z6615,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z481,(R (R Z4237 u48 48) u112 112),Z7683,Z481⟩,⟨Z1366,Z5267,Z1366,Z1366⟩,⟨Z2168,Z6156,Z2168,Z2168⟩,⟨(R u127 Z3153 127),Z6806,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4736 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1494,(R Z5536 u90 90),Z1494,Z1494⟩,⟨Z2384,Z6300,Z2384,Z2384⟩,⟨(R u127 Z3263 127),Z7162,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,(R Z7316 u88 88),(R u1 Z38 1)⟩,⟨Z982,(R Z4955 u76 76),Z982,Z982⟩,⟨(R u100 Z1796 100),(R Z5805 u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2733 113),Z6499,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R (R u70 Z297 70) u86 86) u102 102),Z3791,(R Z7537 u88 88),(R (R (R u70 Z297 70) u86 86) u102 102)⟩,⟨(R u22 Z1194 22),(R (R (R Z5111 u48 48) u90 90) u112 112),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2034,Z5995,Z2034,Z2034⟩,⟨Z2988,Z6660,Z2988,Z2988⟩⟩,⟨⟨(R u15 Z524 15),(R Z4374 u90 90),Z7728,(R u15 Z524 15)⟩,⟨Z1396,(R (R Z5308 u48 48) u112 112),Z1396,Z1396⟩,⟨(R u44 Z2191 44),Z6188,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3201,Z7042,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z748 79),Z4772,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u22 Z1511 22),(R (R Z5569 u90 90) u120 120),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2513 49),(R Z6358 u88 88),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3327,Z7192,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,Z7416,(R u1 Z91 1)⟩,⟨(R u22 Z1031 22),(R (R Z4978 u76 76) u90 90),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5838,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6546,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z359,Z3859,Z7571,Z359⟩,⟨(R Z1283 u90 90),(R (R Z5179 u48 48) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2113,Z6103,Z2113,Z2113⟩,⟨(R Z3017 u90 90),Z6744,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4518 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1412,(R Z5451 u120 120),Z1412,Z1412⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6211,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3223,(R Z7084 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z787 79),(R Z4819 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1549 u90 90),Z5607,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2537 113),(R Z6387 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3399,(R Z7213 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z155,Z3671,Z7484,Z155⟩,⟨(R u22 Z1085 22),(R Z5011 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z1922 u102 102),(R (R (R Z5870 u48 48) u112 112) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2875,Z6576,Z2875,Z2875⟩⟩,⟨⟨Z429,Z3886,Z7633,Z429⟩,⟨Z1301,(R (R Z5232 u90 90) u120 120),Z1301,Z1301⟩,⟨Z2142,Z6130,Z2142,Z2142⟩,⟨(R Z3093 u52 52),Z6769,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z694,(R (R Z4636 u48 48) u112 112),Z694,Z694⟩,⟨Z1464,(R (R Z5505 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2347,Z6248,Z2347,Z2347⟩,⟨(R u63 Z3247 63),Z7114,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z914 u90 90),(R (R (R Z4872 u48 48) u102 102) u112 112),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1629,Z5688,Z1629,Z1629⟩,⟨(R u113 Z2573 113),Z6424,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3460,Z7238,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3539,Z7288,(R u65 Z24 65)⟩,⟨Z965,(R Z4924 u76 76),Z965,Z965⟩,⟨(R Z1734 u36 36),(R (R Z5749 u48 48) u112 112),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6470,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3735,(R Z7515 u88 88),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1180 u88 88),(R Z5059 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2010,(R Z5974 u88 88),Z2010,Z2010⟩,⟨(R u113 Z2958 113),Z6624,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z485,(R Z4244 u120 120),Z7690,Z485⟩,⟨Z1375,(R (R Z5282 u102 102) u120 120),Z1375,Z1375⟩,⟨Z2172,Z6166,Z2172,Z2172⟩,⟨(R u127 Z3164 127),Z6827,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4740 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1499,(R Z5541 u90 90),Z1499,Z1499⟩,⟨(R Z2397 u112 112),Z6312,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3269 63),Z7173,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,Z7336,(R u1 Z45 1)⟩,⟨Z998,(R Z4964 u76 76),Z998,Z998⟩,⟨(R u100 Z1800 100),(R (R (R Z5812 u48 48) u102 102) u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2744 113),Z6512,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3827,(R Z7545 u88 88),(R u15 Z308 15)⟩,⟨(R u22 Z1198 22),(R Z5129 u102 102),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R (R Z2052 u36 36) u48 48),Z6000,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨Z2992,Z6671,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z555 79),(R Z4396 u90 90),Z7755,(R u79 Z555 79)⟩,⟨Z1400,(R Z5418 u90 90),Z1400,Z1400⟩,⟨Z2231,Z6195,Z2231,Z2231⟩,⟨Z3209,Z7051,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z752 79),(R Z4781 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u22 Z1515 22),(R (R (R Z5577 u48 48) u90 90) u112 112),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2525 113),(R Z6364 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3353,Z7198,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,Z7426,(R u65 Z115 65)⟩,⟨Z1065,(R (R (R Z4987 u48 48) u76 76) u112 112),Z1065,Z1065⟩,⟨Z1880,(R (R Z5848 u48 48) u112 112),Z1880,Z1880⟩,⟨(R u63 Z2808 63),Z6555,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z378,Z3866,Z7581,Z378⟩,⟨Z1289,(R (R Z5189 u48 48) u112 112),Z1289,Z1289⟩,⟨Z2122,Z6110,Z2122,Z2122⟩,⟨(R u127 Z3045 127),Z6749,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4536,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1418,(R Z5461 u120 120),Z1418,Z1418⟩,⟨Z2318,Z6226,Z2318,Z2318⟩,⟨Z3227,(R Z7089 u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4834 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5636,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,(R Z6398 u88 88),Z2541,Z2541⟩,⟨Z3412,Z7217,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3686,(R Z7491 u88 88),(R Z164 u36 36)⟩,⟨(R u22 Z1094 22),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z1927,Z5883,Z1927,Z1927⟩,⟨Z2883,Z6587,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4034 u48 48) u112 112),Z7642,(R u65 Z441 65)⟩,⟨Z1305,(R (R Z5243 u48 48) u112 112),Z1305,Z1305⟩,⟨Z2146,Z6135,Z2146,Z2146⟩,⟨(R u116 Z3108 116),(R Z6779 u88 88),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u70 Z702 70),Z4668,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1469,(R Z5510 u90 90),Z1469,Z1469⟩,⟨Z2355,Z6256,Z2355,Z2355⟩,⟨(R u127 Z3251 127),Z7126,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z925,(R (R Z4885 u48 48) u112 112),Z925,Z925⟩,⟨Z1645,(R (R Z5703 u48 48) u112 112),Z1645,Z1645⟩,⟨(R u113 Z2577 113),Z6442,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3467,Z7242,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,Z7253,(R u1 Z5 1)⟩,⟨Z940,(R (R (R Z4898 u48 48) u112 112) u120 120),Z940,Z940⟩,⟨(R Z1657 u88 88),(R (R Z5728 u48 48) u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6450,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u100 Z174 100),Z3697,(R Z7502 u88 88),(R u100 Z174 100)⟩,⟨Z1130,(R (R (R Z5038 u48 48) u76 76) u112 112),Z1130,Z1130⟩,⟨Z1936,Z5947,Z1936,Z1936⟩,⟨(R u49 Z2921 49),Z6600,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4106 u48 48) u76 76) u112 112),Z7651,(R u65 Z452 65)⟩,⟨Z1311,(R Z5255 u120 120),Z1311,Z1311⟩,⟨(R u44 Z2151 44),Z6143,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3124,(R Z6794 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u70 Z711 70),(R (R Z4696 u48 48) u112 112),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1480,(R Z5521 u90 90),Z1480,Z1480⟩,⟨Z2366,Z6279,Z2366,Z2366⟩,⟨(R u127 Z3256 127),Z7135,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3564,Z7305,(R u65 Z29 65)⟩,⟨Z971,(R (R (R Z4933 u48 48) u76 76) u112 112),Z971,Z971⟩,⟨(R Z1763 u102 102),(R Z5797 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2700,Z6488,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z238 65),Z3745,(R Z7523 u88 88),(R u65 Z238 65)⟩,⟨(R u22 Z1186 22),Z5072,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2024,Z5982,Z2024,Z2024⟩,⟨Z2977,Z6632,Z2977,Z2977⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4334 u102 102),Z7705,(R (R Z508 u76 76) u90 90)⟩,⟨Z1388,(R Z5289 u120 120),Z1388,Z1388⟩,⟨(R Z2183 u108 108),Z6174,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3194,Z6856,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z741 15),Z4751,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1504,(R (R Z5558 u90 90) u102 102),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6328,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3297 127),Z7181,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3614,(R Z7400 u88 88),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u116 Z1011 116),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R u100 Z1848 100),(R (R Z5824 u48 48) u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u22 Z2766 22),Z6532,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3832,(R Z7553 u88 88),(R u79 Z335 79)⟩,⟨Z1236,(R (R Z5144 u48 48) u112 112),Z1236,Z1236⟩,⟨Z2104,Z6015,Z2104,Z2104⟩,⟨Z3005,Z6700,Z3005,Z3005⟩⟩,⟨⟨Z579,Z4428,Z7796,Z579⟩,⟨Z1405,(R (R Z5428 u90 90) u120 120),Z1405,Z1405⟩,⟨Z2241,Z6202,Z2241,Z2241⟩,⟨Z3215,Z7064,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z759 15),Z4802,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u22 Z1520 22),Z5591,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2530 113),(R Z6372 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3365,(R Z7204 u88 88),Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,Z7436,(R u65 Z127 65)⟩,⟨(R Z1074 u86 86),(R (R Z4999 u76 76) u120 120),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1911,(R (R (R Z5857 u48 48) u112 112) u120 120),Z1911,Z1911⟩,⟨(R u127 Z2846 127),Z6566,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u70 Z394 70),Z3876,Z7596,(R u70 Z394 70)⟩,⟨Z1294,(R Z5219 u120 120),Z1294,Z1294⟩,⟨Z2135,Z6118,Z2135,Z2135⟩,⟨(R u127 Z3057 127),Z6754,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4548,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5484 u48 48) u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2330,Z6232,Z2330,Z2330⟩,⟨(R u63 Z3235 63),Z7096,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4850 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5654 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),Z6408,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,Z7226,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3506,Z7264,(R u1 Z12 1)⟩,⟨Z949,(R Z4902 u120 120),Z949,Z949⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5735 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z6458,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3704,(R Z7506 u88 88),(R u100 Z186 100)⟩,⟨Z1167,(R Z5045 u76 76),Z1167,Z1167⟩,⟨(R Z1949 u6 6),Z5960,(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨(R u113 Z2943 113),Z6607,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z472,Z4194,Z7672,Z472⟩,⟨Z1356,(R (R Z5264 u48 48) u112 112),Z1356,Z1356⟩,⟨Z2155,Z6148,Z2155,Z2155⟩,⟨(R u63 Z3140 63),(R Z6802 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z716,(R (R Z4716 u48 48) u112 112),Z716,Z716⟩,⟨Z1490,(R Z5531 u90 90),Z1490,Z1490⟩,⟨(R Z2371 u48 48),Z6292,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 Z3260 127),Z7150,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,(R Z7310 u88 88),(R u65 Z34 65)⟩,⟨Z976,(R (R Z4952 u76 76) u90 90),Z976,Z976⟩,⟨(R Z1788 u36 36),(R Z5801 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2727 113),Z6494,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3765,(R Z7529 u88 88),(R (R u70 Z294 70) u86 86)⟩,⟨Z1191,(R Z5103 u90 90),Z1191,Z1191⟩,⟨Z2029,Z5990,Z2029,Z2029⟩,⟨Z2983,Z6652,Z2983,Z2983⟩⟩,⟨⟨Z512,(R Z4358 u120 120),Z7716,Z512⟩,⟨Z1393,(R (R Z5299 u48 48) u112 112),Z1393,Z1393⟩,⟨Z2187,Z6182,Z2187,Z2187⟩,⟨Z3198,(R Z7039 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z745 79),(R Z4765 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u22 Z1508 22),(R Z5566 u90 90),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6350 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,Z7189,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R Z7407 u88 88),(R u65 Z70 65)⟩,⟨Z1023,(R (R (R (R Z4975 u48 48) u76 76) u90 90) u112 112),Z1023,Z1023⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z5833 u48 48) u112 112),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u22 Z2773 22),Z6540,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u79 Z344 79),Z3849,(R Z7563 u88 88),(R u79 Z344 79)⟩,⟨Z1274,(R (R Z5168 u48 48) u112 112),Z1274,Z1274⟩,⟨Z2109,Z6027,Z2109,Z2109⟩,⟨(R Z3014 u90 90),(R Z6734 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u44 Z585 44),Z4472,Z7828,(R u44 Z585 44)⟩,⟨Z1409,(R Z5440 u120 120),Z1409,Z1409⟩,⟨(R u44 Z2258 44),Z6207,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3220,Z7080,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z764 15),Z4812,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1542,(R (R Z5604 u48 48) u112 112),Z1542,Z1542⟩,⟨(R u113 Z2534 113),(R Z6378 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3394,(R Z7208 u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z139,Z3663,Z7451,Z139⟩,⟨(R u22 Z1080 22),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R Z1918 u102 102),(R (R Z5864 u48 48) u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2852 127),Z6571,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3881,Z7628,(R u1 Z415 1)⟩,⟨Z1298,(R (R Z5226 u90 90) u102 102),Z1298,Z1298⟩,⟨(R u44 Z2139 44),Z6124,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3068,Z6763,Z3068,Z3068⟩⟩,⟨⟨Z671,(R (R Z4610 u102 102) u120 120),Z671,Z671⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5495 u48 48) u112 112),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2343,Z6244,Z2343,Z2343⟩,⟨(R u63 Z3241 63),Z7105,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z879,(R Z4856 u120 120),Z879,Z879⟩,⟨Z1617,(R Z5673 u102 102),Z1617,Z1617⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6416,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3455,Z7231,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,Z7276,(R u65 Z21 65)⟩,⟨Z961,(R (R Z4918 u76 76) u120 120),Z961,Z961⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5743 u48 48) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6464,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩⟩,⟨⟨(R Z218 u6 6),Z3726,(R Z7512 u88 88),(R Z218 u6 6)⟩,⟨(R Z1176 u88 88),(R (R (R Z5053 u48 48) u76 76) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2004,Z5966,Z2004,Z2004⟩,⟨(R u113 Z2953 113),Z6616,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z482,(R (R Z4238 u48 48) u112 112),Z7684,Z482⟩,⟨Z1369,(R Z5277 u102 102),Z1369,Z1369⟩,⟨Z2169,Z6162,Z2169,Z2169⟩,⟨(R u127 Z3154 127),Z6816,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4737 u76 76) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1495,(R (R (R Z5538 u48 48) u90 90) u112 112),Z1495,Z1495⟩,⟨Z2393,Z6302,Z2393,Z2393⟩,⟨(R u63 Z3265 63),Z7168,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,(R Z7318 u88 88),(R u1 Z39 1)⟩,⟨Z984,(R Z4958 u76 76),Z984,Z984⟩,⟨(R u100 Z1797 100),(R (R (R Z5807 u48 48) u102 102) u112 112),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2738 113),Z6500,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R (R u70 Z298 70) u86 86) u102 102),Z3792,(R Z7539 u88 88),(R (R (R u70 Z298 70) u86 86) u102 102)⟩,⟨(R u22 Z1195 22),(R (R Z5112 u90 90) u120 120),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2040,Z5996,Z2040,Z2040⟩,⟨Z2989,Z6667,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z531 15),(R Z4378 u90 90),Z7729,(R u15 Z531 15)⟩,⟨Z1397,(R (R Z5309 u48 48) u112 112),Z1397,Z1397⟩,⟨Z2215,Z6190,Z2215,Z2215⟩,⟨Z3202,Z7043,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z749 79),Z4773,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1512,(R Z5571 u90 90),Z1512,Z1512⟩,⟨(R u49 Z2515 49),(R Z6360 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3328,Z7193,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,Z7421,(R u1 Z92 1)⟩,⟨(R u22 Z1032 22),(R Z4980 u76 76),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R Z5839 u48 48) u112 112),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6547,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z372,Z3860,Z7576,Z372⟩,⟨(R Z1285 u90 90),(R (R Z5183 u48 48) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2115,Z6104,Z2115,Z2115⟩,⟨Z3018,Z6746,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z622 15),(R Z4520 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1413,(R Z5455 u102 102),Z1413,Z1413⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),Z6212,(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,⟨Z3224,(R Z7085 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z792 79),(R (R (R Z4822 u48 48) u90 90) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1550 u86 86),(R (R (R Z5621 u48 48) u102 102) u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2538 113),(R Z6388 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3405,(R Z7214 u88 88),Z3405,Z3405⟩⟩⟩,⟨⟨⟨Z158,Z3675,Z7488,Z158⟩,⟨(R u22 Z1087 22),(R (R Z5022 u76 76) u102 102),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z1923,(R (R Z5871 u48 48) u112 112),Z1923,Z1923⟩,⟨(R Z2880 u52 52),Z6579,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3990,Z7635,(R u65 Z434 65)⟩,⟨Z1302,(R Z5234 u90 90),Z1302,Z1302⟩,⟨Z2143,Z6131,Z2143,Z2143⟩,⟨(R u116 Z3099 116),Z6772,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R Z695 u6 6),Z4656,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1465,(R Z5506 u120 120),Z1465,Z1465⟩,⟨Z2348,Z6252,Z2348,Z2348⟩,⟨(R u127 Z3248 127),Z7116,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z4873 u102 102) u120 120),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1630,(R (R Z5689 u48 48) u112 112),Z1630,Z1630⟩,⟨(R u113 Z2574 113),Z6428,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3463,Z7239,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3553,Z7289,(R u65 Z25 65)⟩,⟨Z966,(R Z4926 u76 76),Z966,Z966⟩,⟨(R Z1735 u36 36),(R Z5750 u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u116 Z2688 116),Z6472,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3737,(R Z7516 u88 88),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1181,Z5062,Z1181,Z1181⟩,⟨Z2015,(R Z5975 u88 88),Z2015,Z2015⟩,⟨Z2961,Z6626,Z2961,Z2961⟩⟩,⟨⟨Z492,(R Z4314 u90 90),Z7693,Z492⟩,⟨Z1376,(R Z5283 u102 102),Z1376,Z1376⟩,⟨Z2179,Z6167,Z2179,Z2179⟩,⟨(R u127 Z3165 127),Z6828,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4743 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1500,(R (R Z5552 u90 90) u102 102),Z1500,Z1500⟩,⟨(R (R Z2398 u102 102) u112 112),Z6315,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3271 63),(R Z7174 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3593,Z7351,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u116 Z1000 116),(R Z4965 u76 76),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1808,(R (R (R Z5813 u48 48) u102 102) u112 112),Z1808,Z1808⟩,⟨(R u113 Z2745 113),Z6519,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3828,(R Z7546 u88 88),(R u15 Z320 15)⟩,⟨Z1200,(R (R Z5134 u48 48) u112 112),Z1200,Z1200⟩,⟨(R Z2053 u36 36),Z6003,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2994,Z6672,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4406 u48 48) u90 90) u112 112),Z7758,(R u79 Z556 79)⟩,⟨Z1401,(R Z5419 u90 90),Z1401,Z1401⟩,⟨(R Z2236 u108 108),Z6196,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3210,Z7052,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z753 79),Z4783,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1516,(R (R (R (R Z5581 u48 48) u90 90) u112 112) u120 120),Z1516,Z1516⟩,⟨(R u113 Z2526 113),(R Z6366 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3355,Z7200,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,Z7430,(R u65 Z116 65)⟩,⟨Z1069,(R (R Z4988 u76 76) u120 120),Z1069,Z1069⟩,⟨Z1892,(R (R Z5849 u48 48) u112 112),Z1892,Z1892⟩,⟨(R u63 Z2811 63),Z6556,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u70 Z380 70),Z3868,Z7584,(R u70 Z380 70)⟩,⟨Z1290,(R Z5191 u120 120),Z1290,Z1290⟩,⟨Z2130,Z6112,Z2130,Z2130⟩,⟨(R u127 Z3049 127),(R Z6750 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4538 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1425,Z5462,Z1425,Z1425⟩,⟨Z2319,Z6227,Z2319,Z2319⟩,⟨Z3228,(R Z7091 u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4835 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5639 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6399 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3413,Z7218,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3689,(R Z7494 u88 88),(R Z165 u36 36)⟩,⟨(R u22 (R Z1097 u6 6) 22),(R (R Z5027 u76 76) u102 102),(R u22 (R Z1097 u6 6) 22),(R u22 (R Z1097 u6 6) 22)⟩,⟨Z1929,Z5907,Z1929,Z1929⟩,⟨(R Z2884 u52 52),Z6588,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4036 u48 48) u112 112),Z7644,(R u65 Z446 65)⟩,⟨Z1306,(R Z5244 u120 120),Z1306,Z1306⟩,⟨(R u44 Z2147 44),Z6136,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3110,Z6781,Z3110,Z3110⟩⟩,⟨⟨(R u70 Z705 70),Z4672,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1470,(R Z5514 u90 90),Z1470,Z1470⟩,⟨Z2356,Z6260,Z2356,Z2356⟩,⟨(R u127 Z3252 127),Z7127,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z926,(R Z4886 u120 120),Z926,Z926⟩,⟨(R Z1653 u88 88),(R (R (R Z5721 u48 48) u102 102) u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2594,Z6444,Z2594,Z2594⟩,⟨Z3488,Z7244,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,Z7255,(R u1 Z6 1)⟩,⟨Z941,(R (R Z4899 u48 48) u112 112),Z941,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5729 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6452,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u100 Z177 100),Z3699,(R Z7503 u88 88),(R u100 Z177 100)⟩,⟨Z1150,(R Z5040 u76 76),Z1150,Z1150⟩,⟨Z1938,Z5951,Z1938,Z1938⟩,⟨(R u49 Z2930 49),Z6603,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z455,(R (R (R Z4108 u48 48) u76 76) u112 112),Z7663,Z455⟩,⟨Z1341,(R Z5259 u102 102),Z1341,Z1341⟩,⟨(R u44 Z2152 44),Z6144,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3125 63),(R Z6795 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u70 Z712 70),(R (R (R Z4710 u48 48) u112 112) u120 120),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1481,(R Z5525 u90 90),Z1481,Z1481⟩,⟨Z2367,Z6280,Z2367,Z2367⟩,⟨(R u127 Z3257 127),Z7136,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,(R Z7307 u88 88),(R u65 Z30 65)⟩,⟨Z972,(R (R Z4934 u76 76) u120 120),Z972,Z972⟩,⟨Z1765,(R (R (R Z5798 u48 48) u102 102) u112 112),Z1765,Z1765⟩,⟨(R u49 Z2706 49),Z6490,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3746,(R Z7524 u88 88),(R u65 Z239 65)⟩,⟨Z1187,(R Z5088 u90 90),Z1187,Z1187⟩,⟨Z2025,Z5983,Z2025,Z2025⟩,⟨Z2978,Z6639,Z2978,Z2978⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4346,Z7708,(R (R Z509 u76 76) u90 90)⟩,⟨Z1389,Z5292,Z1389,Z1389⟩,⟨(R Z2184 u108 108),Z6176,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3195,Z6867,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z742 79),Z4753,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u22 Z1505 22),(R Z5560 u90 90),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6336,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3316 u112 112) u120 120),Z7184,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3615,(R Z7401 u88 88),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u116 Z1012 116),(R (R Z4971 u76 76) u90 90),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5825 u120 120),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2767,Z6535,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z340 79),Z3842,(R Z7555 u88 88),(R u79 Z340 79)⟩,⟨Z1259,Z5147,Z1259,Z1259⟩,⟨Z2105,Z6016,Z2105,Z2105⟩,⟨Z3008,Z6711,Z3008,Z3008⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4454 u48 48) u112 112),Z7799,(R u44 Z580 44)⟩,⟨Z1406,(R Z5430 u90 90),Z1406,Z1406⟩,⟨(R u44 Z2245 44),Z6203,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3216,Z7066,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4809 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1529,(R Z5599 u102 102),Z1529,Z1529⟩,⟨(R u113 Z2531 113),(R Z6374 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3368,(R Z7205 u88 88),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,Z7437,(R u65 Z128 65)⟩,⟨Z1075,(R (R Z5003 u76 76) u102 102),Z1075,Z1075⟩,⟨Z1912,(R (R Z5858 u48 48) u112 112),Z1912,Z1912⟩,⟨(R u127 Z2847 127),Z6567,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z404 u88 88),Z3878,Z7604,(R Z404 u88 88)⟩,⟨Z1295,(R Z5222 u90 90),Z1295,Z1295⟩,⟨Z2136,Z6120,Z2136,Z2136⟩,⟨(R u127 Z3061 127),Z6757,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4552,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5486,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2338,Z6236,Z2338,Z2338⟩,⟨(R u63 Z3237 63),Z7097,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z864,Z4852,Z864,Z864⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5656,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),Z6410,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3451,Z7227,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3510,Z7268,(R u1 Z18 1)⟩,⟨Z950,(R Z4904 u76 76),Z950,Z950⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5736,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z6460,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3706,(R Z7508 u88 88),(R Z188 u76 76)⟩,⟨Z1168,(R (R (R Z5047 u48 48) u76 76) u112 112),Z1168,Z1168⟩,⟨Z1977,Z5962,Z1977,Z1977⟩,⟨(R u113 Z2946 113),Z6608,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z475,Z4210,Z7676,Z475⟩,⟨Z1363,(R Z5265 u120 120),Z1363,Z1363⟩,⟨Z2156,Z6154,Z2156,Z2156⟩,⟨(R u127 Z3151 127),(R Z6804 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u70 Z717 70),(R (R Z4720 u48 48) u112 112),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1491,(R (R Z5533 u90 90) u102 102),Z1491,Z1491⟩,⟨Z2380,(R Z6294 u88 88),Z2380,Z2380⟩,⟨(R u127 Z3261 127),Z7157,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z35,Z3575,(R Z7311 u88 88),Z35⟩,⟨Z978,(R Z4953 u76 76),Z978,Z978⟩,⟨(R Z1789 u36 36),(R Z5802 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2731 113),Z6495,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),Z3771,(R Z7530 u88 88),(R (R u70 Z295 70) u102 102)⟩,⟨Z1192,(R Z5104 u90 90),Z1192,Z1192⟩,⟨Z2030,Z5991,Z2030,Z2030⟩,⟨Z2984,Z6658,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z518 15),Z4362,Z7717,(R u15 Z518 15)⟩,⟨Z1394,(R (R Z5303 u48 48) u112 112),Z1394,Z1394⟩,⟨(R Z2188 u108 108),Z6184,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3199,Z7040,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z746 79),Z4769,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u22 Z1509 22),(R Z5567 u90 90),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2509 49),(R Z6352 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,Z7190,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R Z7409 u88 88),(R u65 Z71 65)⟩,⟨(R u22 Z1025 22),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u100 Z1857 100),(R (R Z5834 u48 48) u112 112),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6543,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z346 79),Z3854,(R Z7566 u88 88),(R u79 Z346 79)⟩,⟨Z1280,(R (R Z5174 u48 48) u112 112),Z1280,Z1280⟩,⟨Z2110,Z6028,Z2110,Z2110⟩,⟨(R Z3015 u90 90),Z6735,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z586,(R (R Z4498 u48 48) u112 112),Z7839,Z586⟩,⟨Z1410,Z5447,Z1410,Z1410⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),Z6208,(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨Z3221,(R Z7082 u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z766 15),(R Z4813 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5605 u120 120),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2535 113),(R Z6380 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,(R Z7209 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z141,Z3665,Z7466,Z141⟩,⟨(R u22 Z1081 22),(R (R Z5009 u76 76) u120 120),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z1919 u102 102),(R (R Z5865 u48 48) u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2855 u120 120),Z6572,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u1 Z424 1),Z3882,Z7629,(R u1 Z424 1)⟩,⟨Z1299,(R Z5228 u90 90),Z1299,Z1299⟩,⟨(R u44 Z2140 44),Z6126,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3071,(R Z6765 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z690,(R Z4618 u102 102),Z690,Z690⟩,⟨Z1447,(R (R (R Z5503 u48 48) u112 112) u120 120),Z1447,Z1447⟩,⟨Z2344,Z6246,Z2344,Z2344⟩,⟨(R u63 Z3242 63),Z7106,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u22 Z882 22),Z4857,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1627,(R (R (R Z5676 u48 48) u102 102) u112 112),Z1627,Z1627⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6420,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3456,Z7236,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,Z7277,(R u65 Z22 65)⟩,⟨Z963,(R Z4922 u76 76),Z963,Z963⟩,⟨Z1712,(R (R (R Z5747 u48 48) u112 112) u120 120),Z1712,Z1712⟩,⟨(R u116 Z2682 116),Z6466,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3729,(R Z7513 u88 88),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1177 u88 88),(R (R Z5054 u76 76) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2006,Z5967,Z2006,Z2006⟩,⟨(R u113 Z2955 113),Z6622,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z483,(R (R Z4239 u48 48) u112 112),Z7687,Z483⟩,⟨Z1370,(R Z5278 u102 102),Z1370,Z1370⟩,⟨Z2170,Z6163,Z2170,Z2170⟩,⟨(R u127 Z3162 127),Z6817,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4738 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1496,(R (R Z5539 u90 90) u120 120),Z1496,Z1496⟩,⟨(R (R Z2395 u102 102) u112 112),Z6310,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3266 63),Z7169,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3586,(R Z7319 u88 88),(R u1 Z43 1)⟩,⟨Z987,(R (R (R Z4962 u48 48) u76 76) u112 112),Z987,Z987⟩,⟨(R u100 Z1798 100),(R (R Z5808 u102 102) u120 120),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2739 113),Z6504,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R (R u70 Z299 70) u86 86) u102 102),Z3823,(R Z7542 u88 88),(R (R (R u70 Z299 70) u86 86) u102 102)⟩,⟨(R u22 Z1196 22),(R Z5114 u90 90),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2046,Z5998,Z2046,Z2046⟩,⟨Z2990,Z6668,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z550 79),(R Z4380 u90 90),Z7732,(R u79 Z550 79)⟩,⟨Z1398,(R Z5310 u120 120),Z1398,Z1398⟩,⟨Z2229,Z6192,Z2229,Z2229⟩,⟨Z3203,Z7044,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z750 79),(R Z4775 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1513,(R Z5572 u90 90),Z1513,Z1513⟩,⟨(R u49 Z2518 49),(R Z6362 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3351,Z7194,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,Z7423,(R u1 Z100 1)⟩,⟨Z1063,(R (R Z4982 u76 76) u102 102),Z1063,Z1063⟩,⟨Z1871,(R (R Z5843 u48 48) u112 112),Z1871,Z1871⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6548,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R Z374 u6 6),Z3861,Z7577,(R Z374 u6 6)⟩,⟨(R Z1286 u90 90),(R (R (R Z5187 u48 48) u112 112) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2116,Z6106,Z2116,Z2116⟩,⟨(R u63 Z3025 63),Z6747,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4524,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1414,Z5456,Z1414,Z1414⟩,⟨Z2295,Z6218,Z2295,Z2295⟩,⟨Z3225,(R Z7087 u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4823 u90 90) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5622 u102 102) u120 120),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2539 113),(R Z6394 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3408,Z7215,Z3408,Z3408⟩⟩⟩,⟨⟨⟨Z162,Z3677,(R Z7489 u88 88),Z162⟩,⟨(R u22 Z1089 22),(R (R Z5023 u76 76) u102 102),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z1925,(R Z5872 u120 120),Z1925,Z1925⟩,⟨(R Z2881 u52 52),Z6580,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u65 Z437 65),Z4006,Z7636,(R u65 Z437 65)⟩,⟨Z1303,Z5236,Z1303,Z1303⟩,⟨Z2144,Z6132,Z2144,Z2144⟩,⟨Z3101,Z6775,Z3101,Z3101⟩⟩,⟨⟨(R Z696 u6 6),(R (R Z4658 u48 48) u112 112),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1467,(R Z5507 u120 120),Z1467,Z1467⟩,⟨Z2353,Z6254,Z2353,Z2353⟩,⟨(R u127 Z3249 127),Z7117,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z917,Z4877,Z917,Z917⟩,⟨Z1631,(R (R Z5694 u48 48) u112 112),Z1631,Z1631⟩,⟨(R u113 Z2575 113),Z6435,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3464,Z7240,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3555,Z7292,(R u65 Z26 65)⟩,⟨Z967,(R (R Z4928 u76 76) u102 102),Z967,Z967⟩,⟨(R Z1736 u36 36),(R Z5751 u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u116 (R u100 Z2689 100) 116),Z6479,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩⟩,⟨⟨(R u65 Z232 65),Z3739,(R Z7518 u88 88),(R u65 Z232 65)⟩,⟨(R u22 Z1183 22),(R Z5064 u102 102),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2016,(R Z5976 u88 88),Z2016,Z2016⟩,⟨Z2965,Z6627,Z2965,Z2965⟩⟩,⟨⟨Z503,Z4318,Z7695,Z503⟩,⟨Z1377,(R Z5284 u102 102),Z1377,Z1377⟩,⟨Z2180,Z6168,Z2180,Z2180⟩,⟨(R u127 Z3166 127),Z6832,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1501,(R (R Z5553 u90 90) u102 102),Z1501,Z1501⟩,⟨(R (R Z2400 u102 102) u112 112),Z6319,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3273 63),Z7176,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,Z7368,(R u65 Z63 65)⟩,⟨(R u116 Z1005 116),(R (R Z4966 u76 76) u90 90),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1817,(R (R Z5814 u102 102) u120 120),Z1817,Z1817⟩,⟨Z2750,Z6520,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z328 79),Z3829,(R Z7548 u88 88),(R u79 Z328 79)⟩,⟨Z1201,(R Z5135 u120 120),Z1201,Z1201⟩,⟨(R u100 Z2063 100),Z6007,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2997,Z6695,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4407 u48 48) u90 90) u112 112),Z7765,(R u79 Z557 79)⟩,⟨Z1402,(R Z5420 u90 90),Z1402,Z1402⟩,⟨(R Z2237 u108 108),Z6198,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3211,(R Z7054 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z754 79),(R Z4799 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u22 Z1517 22),(R (R (R Z5582 u48 48) u90 90) u112 112),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2527 113),(R Z6367 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,Z7201,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,Z7432,(R u65 Z117 65)⟩,⟨(R Z1070 u86 86),(R Z4989 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1893,(R Z5850 u120 120),Z1893,Z1893⟩,⟨(R u63 Z2814 63),Z6562,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u70 Z383 70),Z3873,Z7586,(R u70 Z383 70)⟩,⟨Z1291,Z5211,Z1291,Z1291⟩,⟨Z2131,(R Z6114 u88 88),Z2131,Z2131⟩,⟨(R u127 Z3050 127),Z6751,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4540 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1427,(R Z5474 u102 102),Z1427,Z1427⟩,⟨Z2326,Z6228,Z2326,Z2326⟩,⟨Z3229,(R Z7093 u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4836,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5647 u48 48) u112 112) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6400 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3417,Z7220,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3690,(R Z7499 u88 88),(R Z166 u36 36)⟩,⟨(R u22 (R Z1100 u6 6) 22),(R (R Z5028 u76 76) u102 102),(R u22 (R Z1100 u6 6) 22),(R u22 (R Z1100 u6 6) 22)⟩,⟨Z1930,Z5911,Z1930,Z1930⟩,⟨(R Z2885 u52 52),Z6595,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4038 u120 120),Z7646,(R u65 Z447 65)⟩,⟨Z1307,Z5245,Z1307,Z1307⟩,⟨(R u44 Z2148 44),Z6138,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u116 Z3112 116),Z6782,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u70 Z706 70),(R (R Z4678 u48 48) u112 112),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1471,(R (R (R Z5517 u48 48) u90 90) u112 112),Z1471,Z1471⟩,⟨Z2357,Z6263,Z2357,Z2357⟩,⟨(R u127 Z3253 127),Z7129,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z934,Z4888,Z934,Z934⟩,⟨(R Z1654 u88 88),(R (R Z5722 u102 102) u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2610 49),Z6446,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3489,Z7246,Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35541 ok35541)
