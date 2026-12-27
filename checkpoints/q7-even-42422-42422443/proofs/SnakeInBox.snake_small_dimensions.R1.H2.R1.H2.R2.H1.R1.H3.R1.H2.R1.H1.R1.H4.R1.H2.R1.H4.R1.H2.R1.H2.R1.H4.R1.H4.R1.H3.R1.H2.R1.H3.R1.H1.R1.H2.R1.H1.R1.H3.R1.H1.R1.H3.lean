import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s31678 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 102816082649227) (lf 9150666010240467468316) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929465358) (lf 16375513183) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7718199347) (lf 115461338054716) (lf 7718199347) (lf 7718199347))) (node (node (lf 1138699) (lf 837759151358033948) (lf 1138699) (lf 1138699)) (node (lf 103915996995733) (lf 1116994970222805036) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804116164759) (lf 1004423677276291154) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641238713) (lf 9002857885863061717048) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3422724115) (lf 1080971125033140276) (lf 3422724115) (lf 3422724115)) (node (lf 1126003273486385306) (lf 8855365009061525962828) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 778319) (lf 828739304498331660) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 909835983628353606) (lf 1958111) (lf 1958111))) (node (node (lf 33537050976269) (lf 136354475827320) (lf 33537050976269) (lf 33537050976269)) (node (lf 13356277897) (lf 14966423564) (lf 13356277897) (lf 13356277897)) (node (lf 13282196226605860044840) (lf 9002902902068126203924) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3326259))) (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594852366) (lf 837768490630152232) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1513254010252525584) (lf 1099000916571226162) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 68727597867061) (lf 13288276038) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 24740957921293) (lf 112163272884264) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407757334) (lf 136354475212844) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961290) (lf 127550597431391) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980598971) (lf 990893079266000952) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182836931262867980292) (lf 918836589504331834) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16980091067) (lf 9298276018015710412876) (lf 16980091067) (lf 16980091067)) (node (lf 1892581) (lf 909804095912099852) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 111057922883658) (lf 3187075) (lf 3187075))) (node (node (lf 121508719730829) (lf 810727101253910544) (lf 121508719730829) (lf 121508719730829)) (node (lf 129206509478091) (lf 14966489108) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250187) (lf 107763280150566) (lf 16846250187) (lf 16846250187)) (lf 3195205))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (node (lf 16107552912) (lf 1117004865827602472) (lf 16107552912) (lf 16107552912)) (node (lf 1089990970954113218) (lf 107758515585092) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863588) (lf 134154512400466) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 918813498284261508) (lf 15033720876) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 66524279136309) (lf 1008908583192444980) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 9127690248) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 1044938474622943292) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1499287) (lf 123158994116684) (lf 1499287) (lf 1499287)) (node (lf 581699) (lf 1080981565829988436) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 9003001976861882023948) (lf 7315726437) (lf 7315726437)) (node (lf 3408145) (lf 1099005860212703312) (lf 3408145) (lf 3408145))) (node (node (lf 1237135) (lf 1008919575892967440) (lf 1237135) (lf 1237135)) (node (lf 51132727140427) (lf 1044916484390510612) (lf 51132727140427) (lf 51132727140427)) (node (lf 1957999) (lf 115460130095146) (lf 1957999) (lf 1957999)) (lf 3359055))) (node (node (node (lf 11208351879) (lf 810737552788455440) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 123156979630124) (lf 1482805) (lf 1482805)) (node (lf 64327672078421) (lf 111057050468426) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577781975) (lf 9002893904764476096550) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842263877932630150) (lf 1080959579020197934) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33539064487979) (lf 1008918478931460150) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766861) (lf 108861046964236) (lf 139103053766861) (lf 139103053766861)) (node (lf 1056891) (lf 8117477227315245695044) (lf 1056891) (lf 1056891))) (node (node (lf 1269787) (lf 131954482479188) (lf 1269787) (lf 1269787)) (node (lf 1026932878448541828) (lf 1117024664016584816) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577798375) (lf 7231871355800711905300) (lf 16577798375) (lf 16577798375)) (lf 3309863)) (node (node (lf 127005875364007) (lf 1134992876326158364) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458639373) (lf 13556768842) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856946257) (lf 134152364916786) (lf 62129856946257) (lf 62129856946257)) (lf 3408215)))) (node (node (node (node (lf 548869) (lf 3309923) (lf 548869) (lf 548869)) (node (lf 1053944579064422562) (lf 98959536521256) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131405532717199) (lf 1044926379995160614) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 12617351228) (lf 16443662515) (lf 16443662515))) (node (node (lf 9597722763) (lf 107212853379100) (lf 9597722763) (lf 9597722763)) (node (lf 134702859493557) (lf 1117004865827602476) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108007568553951382) (lf 1099000918718709842) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315284664) (lf 882806687940509752) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10403094675) (lf 878304194132918326) (lf 10403094675) (lf 10403094675)) (node (lf 33539064504349) (lf 1080976068271833164) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 846753701128798220) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 8117513257211776352326) (lf 8658034801) (lf 8658034801))) (node (node (lf 85835946946058649289785356) (lf 1135039058432458864) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13289160840) (lf 1004413776973873164) (lf 13289160840) (lf 13289160840)) (node (lf 16712016103) (lf 8117513229723985657876) (lf 16712016103) (lf 16712016103)) (lf 3424567))) (node (node (node (lf 1335435) (lf 3457393) (lf 1335435) (lf 1335435)) (node (lf 16040452267) (lf 981883680853491752) (lf 16040452267) (lf 16040452267)) (node (lf 50033618231379) (lf 1004413780195098684) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676557187077582389300) (lf 127556905664586) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 80999653353768227677749252) (lf 15033983016) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101717107859607) (lf 810743596075876398) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139091) (lf 91268592222216) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 1098979471933669432) (lf 16846250171) (lf 16846250171))) (node (node (lf 83418980840616371454885892) (lf 123157785894970) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16980091061) (lf 1008923978100293710) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 909804097791148044) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 1044946171472969802) (lf 3318163) (lf 3318163))) (node (node (lf 990895282651873420) (lf 1116971880478507024) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 129206375243915) (lf 1004410478975811604) (lf 129206375243915) (lf 129206375243915)) (node (lf 68727060930667) (lf 11140792358) (lf 68727060930667) (lf 68727060930667)) (lf 3342661))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (node (lf 92487031319405306755432466) (lf 15033073704) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8929206034056095482002) (lf 107759388057668) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135041812513980596) (lf 16375513176) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1171471) (lf 136350381572140) (lf 1171471) (lf 1171471)) (node (lf 1405189058262892584) (lf 1008919578308886580) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 68725718605901) (lf 74774039101448) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067245757) (lf 990895278289256508) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159239) (lf 113262784577614) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 131956428636244) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 97866467393556) (lf 7315693637) (lf 7315693637)) (node (lf 3178773) (lf 1098993765584666706) (lf 3178773) (lf 3178773))) (node (node (lf 2214830097) (lf 1008926172962832400) (lf 2214830097) (lf 2214830097)) (node (lf 59928551710789) (lf 14966636582) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194347) (lf 11409391658) (lf 16175194347) (lf 16175194347)) (lf 3539279))) (node (node (node (lf 13356032135) (lf 963877532305375248) (lf 13356032135) (lf 13356032135)) (node (lf 33538661834773) (lf 918833285130780716) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327403610133) (lf 1044946171204460618) (lf 64327403610133) (lf 64327403610133)) (node (lf 2039929) (lf 93464394596394) (lf 2039929) (lf 2039929))) (node (node (lf 18143082815497) (lf 1135014320159031342) (lf 18143082815497) (lf 18143082815497)) (node (lf 103916399648923) (lf 1008923976489680950) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890863261) (lf 120955675049996) (lf 123709890863261) (lf 123709890863261)) (node (lf 1007727) (lf 107759387934788) (lf 1007727) (lf 1007727))) (node (node (lf 10537361555) (lf 123159664943190) (lf 10537361555) (lf 10537361555)) (node (lf 12027736550504854511682) (lf 666607518017028104) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911015) (lf 7748434233061047418900) (lf 16040911015) (lf 16040911015)) (lf 3309867)) (node (node (lf 1035927981061849222) (lf 1008905283046899740) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 1826896) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510992464) (lf 111063023042616) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3211609)))) (node (node (node (node (lf 286739) (lf 3228009) (lf 286739) (lf 286739)) (node (lf 33538124898317) (lf 113254932512808) (lf 33538124898317) (lf 33538124898317)) (node (lf 1071978770998050958) (lf 122606955724842) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 13153992772) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476787339) (lf 1080953531236483100) (lf 11476787339) (lf 11476787339)) (node (lf 1098981675520925874) (lf 136347495596076) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1549304248486510676) (lf 7248535640) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2056315) (lf 909828287046959160) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 981884785264377910) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860061) (lf 8855401037858544992332) (lf 68723570860061) (lf 68723570860061)) (node (lf 17181712606) (lf 7453367388276404027404) (lf 17181712606) (lf 17181712606)) (node (lf 2105597) (lf 111056580640842) (lf 2105597) (lf 2105597))) (node (node (lf 103914386186389) (lf 6641530507245635469328) (lf 103914386186389) (lf 103914386186389)) (node (lf 15570862216) (lf 76972190007308) (lf 15570862216) (lf 15570862216)) (node (lf 16712081641) (lf 1044916484390453268) (lf 16712081641) (lf 16712081641)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 3178869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218744414351) (lf 100061195714600) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020456222141603906) (lf 122608163848252) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676557187076642734132) (lf 14764703824) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 112709673787531) (lf 98966985670700) (lf 112709673787531) (lf 112709673787531)) (node (lf 135801968320663) (lf 123156979941422) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003542139035) (lf 103363220307976) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732019261) (lf 8117450201319434911804) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10537312389) (lf 1116994973108994106) (lf 10537312389) (lf 10537312389)) (node (lf 516155) (lf 9150566958536455831630) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 945832893468000268) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 1098993765584617552) (lf 3211529) (lf 3211529))) (node (node (lf 221207) (lf 9150404794865009737744) (lf 221207) (lf 221207)) (node (lf 129207314768011) (lf 1004413777510744084) (lf 129207314768011) (lf 129207314768011)) (node (lf 62129722466349) (lf 134151559610406) (lf 62129722466349) (lf 62129722466349)) (lf 3260743))) (node (node (node (lf 1543577607) (lf 3506557) (lf 1543577607) (lf 1543577607)) (node (lf 133603213615283) (lf 123159932780584) (lf 133603213615283) (lf 133603213615283)) (node (lf 48933972369429) (lf 1004418178912763974) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147447) (lf 15570141288) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956875) (lf 810743601377476654) (lf 9731956875) (lf 9731956875)) (node (lf 1515703) (lf 1135006070466052148) (lf 1515703) (lf 1515703)) (node (lf 68725718556701) (lf 666609716570521612) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224522429) (lf 9003002003250161090620) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12416376981) (lf 1080977167783411747) (lf 12416376981) (lf 12416376981)) (node (lf 11953940565911115702338) (lf 9150566962934502342742) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16443547845) (lf 108861583835156) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 1098993765584830546) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 1135030261064368144) (lf 1368227) (lf 1368227)) (node (lf 59928551710733) (lf 14966734898) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943823) (lf 107764085456946) (lf 16040943823) (lf 16040943823)) (lf 3260753))) (node (node (node (lf 1188959098322862084) (lf 107212853018652) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 64325524332597) (lf 837769590141796396) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327135043605) (lf 122609640030288) (lf 64327135043605) (lf 64327135043605)) (node (lf 66527500640313) (lf 7748515314347014651954) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10035389081661512728588) (lf 878304193998700596) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 138001394393243) (lf 9298276005921082507318) (lf 138001394393243) (lf 138001394393243)) (node (lf 1008927827197264028) (lf 765688907835981836) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2105591) (lf 945863681135755332) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 1135024766928781398) (lf 12550627475) (lf 12550627475)) (node (lf 14430101703) (lf 122604673957896) (lf 14430101703) (lf 14430101703)) (node (lf 9076870068535266164902) (lf 846758099712180244) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359023)) (node (node (lf 57727112241161) (lf 1008918477186629660) (lf 57727112241161) (lf 57727112241161)) (node (lf 990904631520952460) (lf 1826904) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194345) (lf 120958627840056) (lf 16175194345) (lf 16175194345)) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 1204357) (lf 1204357)) (node (lf 11068532865973856059404) (lf 131948911886376) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535523155985) (lf 122607492530226) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727597867123) (lf 127556503011396) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13624500363) (lf 10939105320) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 1117010363385823276) (lf 1499191) (lf 1499191)) (node (lf 189124053770324) (lf 120953527591004) (lf 189124053770324) (lf 189124053770324)) (node (lf 8255135803) (lf 1098979471933440056) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 1116992774085738550) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570745373) (lf 1080987069562355788) (lf 68723570745373) (lf 68723570745373)) (node (lf 876647) (lf 8117450174931155845132) (lf 876647) (lf 876647)) (node (lf 17248952545) (lf 945866978328461386) (lf 17248952545) (lf 17248952545))) (node (node (lf 121508719730843) (lf 79167790317584) (lf 121508719730843) (lf 121508719730843)) (node (lf 99739700883462732043010058) (lf 76973062479884) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742763) (lf 93469628776486) (lf 7315742763) (lf 7315742763)) (lf 3309885))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 1433745) (lf 123157785034792) (lf 1433745) (lf 1433745)) (node (lf 133605361377491) (lf 1004413780731969604) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028069) (lf 14093582418) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 112710479126669) (lf 102265520603180) (lf 112710479126669) (lf 112710479126669)) (node (lf 1107986675685179542) (lf 1135030263077634094) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8191345281055680184474) (lf 9127460872) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 891816086218522684) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237015) (lf 112163272949836) (lf 1237015) (lf 1237015)) (node (lf 2105533) (lf 1135030265225117774) (lf 2105533) (lf 2105533)) (node (lf 1990851) (lf 1044912086343942156) (lf 1990851) (lf 1990851)) (node (lf 3195149) (lf 134148203937872) (lf 3195149) (lf 3195149))) (node (node (lf 86441664369572614215221262) (lf 9150503874056812068880) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058123378647646346) (lf 81370236518420) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110016382146554406048989228) (lf 107763548586026) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3195211))) (node (node (node (lf 9597689991) (lf 3408255) (lf 9597689991) (lf 9597689991)) (node (lf 8929061901273753084066) (lf 1135039055815114792) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135158341) (lf 1044943972181205062) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 9002776811174164250662) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706443) (lf 95668451049518) (lf 13892706443) (lf 13892706443)) (node (lf 16711622837) (lf 1080987067951743028) (lf 16711622837) (lf 16711622837)) (node (lf 12839492372788972978204) (lf 97865930522636) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 9445872513900345000124) (lf 891820485607211076) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10067542152) (lf 117660831105108) (lf 10067542152) (lf 10067542152)) (node (lf 97926681115943859833552900) (lf 1135030265761988694) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 120956211920916) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 1044956067077619804) (lf 3473695) (lf 3473695))) (node (node (lf 30239724216359) (lf 819740897712603164) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625501773) (lf 13154115652) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040714415) (lf 11946098738) (lf 16040714415) (lf 16040714415)) (lf 3195219))) (node (node (node (lf 9731907719) (lf 810737553593761820) (lf 9731907719) (lf 9731907719)) (node (lf 93091568025198314593337364) (lf 1116992771199516716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 134155384815696) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554745) (lf 846777890921480248) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731940489) (lf 981891933230809140) (lf 9731940489) (lf 9731940489)) (node (lf 138001260044443) (lf 1008926175781404730) (lf 138001260044443) (lf 138001260044443)) (node (lf 1135030266232406172) (lf 828739302619283468) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2056431) (lf 1098986069003272260) (lf 2056431) (lf 2056431))) (node (node (lf 14698373275) (lf 1117012567442522202) (lf 14698373275) (lf 14698373275)) (node (lf 14430036103) (lf 990866691188293640) (lf 14430036103) (lf 14430036103)) (node (lf 66528037642281) (lf 882786896731209748) (lf 66528037642281) (lf 66528037642281)) (lf 3506479)) (node (node (lf 32438747504683) (lf 1008926173768138780) (lf 32438747504683) (lf 32438747504683)) (node (lf 120960037978252) (lf 15571083368) (lf 120960037978252) (lf 120960037978252)) (node (lf 7986913395) (lf 107764756545596) (lf 7986913395) (lf 7986913395)) (lf 3539291))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 90117) (lf 90117)) (node (lf 129205167055019) (lf 9298239962830412316700) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929432590) (lf 16376389748) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896691) (lf 12617187388) (lf 16577896691) (lf 16577896691))) (node (node (lf 2885787659) (lf 878304192388087836) (lf 2885787659) (lf 2885787659)) (node (lf 134702859460787) (lf 112155823800364) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804116066455) (lf 1044950569250971730) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956185273) (lf 7453367412465659838520) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570207763) (lf 1135006073083625524) (lf 5570207763) (lf 5570207763)) (node (lf 1126002723126591642) (lf 9150512914241415659596) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843423) (lf 9002839847275296391180) (lf 1843423) (lf 1843423)) (node (lf 1153058960071049438) (lf 990900775847329862) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 51129237020685) (lf 138553498820732) (lf 51129237020685) (lf 51129237020685)) (node (lf 15637995657) (lf 882782499154460684) (lf 15637995657) (lf 15637995657)) (node (lf 13282196226605860028456) (lf 81369766690836) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3375413))) (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 11142328850567594819598) (lf 918833285130780712) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12396716465226540220432) (lf 1004410481391730744) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 66528305913909) (lf 13288439878) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 42333143965709) (lf 13086916648) (lf 42333143965709) (lf 42333143965709)) (node (lf 101717107957927) (lf 138553498501164) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 134155384815724) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 8560280143281303289912) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981046450943836164) (lf 918841538850160698) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399665309) (lf 981897974504915022) (lf 103916399665309) (lf 103916399665309)) (node (lf 1925349) (lf 7748542315054057996300) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 1098989367538155594) (lf 3219847) (lf 3219847))) (node (node (lf 846763051944411276) (lf 918813493921415184) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 113813212455051) (lf 1004393986301149204) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250155) (lf 108862791794726) (lf 16846250155) (lf 16846250155)) (lf 3227973))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (node (lf 1466419) (lf 1135019264605519912) (lf 1466419) (lf 1466419)) (node (lf 981902380672499858) (lf 122608700555332) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9298276040563618513076) (lf 14764703832) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 918820095555379338) (lf 15033983020) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 66524279136297) (lf 918833285667848244) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398294605) (lf 134149546344456) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672658288700) (lf 945859281747066940) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1761431) (lf 1080976073842098252) (lf 1761431) (lf 1761431)) (node (lf 614467) (lf 1117010363385823316) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 9003056020057410568204) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 134148204101712) (lf 3457297) (lf 3457297))) (node (node (lf 1826967) (lf 9150512881256066826256) (lf 1826967) (lf 1826967)) (node (lf 59928820162635) (lf 81371108990996) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584211023) (lf 11409227818) (lf 7584211023) (lf 7584211023)) (lf 3408207))) (node (node (node (lf 13355835527) (lf 819744752043212816) (lf 13355835527) (lf 13355835527)) (node (lf 33538930286643) (lf 1116988373152940076) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133264076821) (lf 122609103208522) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781943) (lf 990883183661350950) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 1116988376039227438) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550665754) (lf 9150503894947532996662) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733389981) (lf 9395896332) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056887) (lf 909834884116725828) (lf 1056887) (lf 1056887))) (node (node (lf 3959660571) (lf 136352529055828) (lf 3959660571) (lf 3959660571)) (node (lf 1630279) (lf 1135039062526099568) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 747678907909849108) (lf 15638257863) (lf 15638257863)) (lf 3457321)) (node (node (lf 819750800901554310) (lf 810733698323677212) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551661581) (lf 14966931530) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856913489) (lf 103366441533496) (lf 62129856913489) (lf 62129856913489)) (lf 3424599)))) (node (node (node (node (lf 90119) (lf 3342691) (lf 90119) (lf 90119)) (node (lf 1053937981793255562) (lf 100059182366760) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405532684431) (lf 1099000915765919782) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880275) (lf 134153036005436) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403029131) (lf 963877533110681628) (lf 10403029131) (lf 10403029131)) (node (lf 134702591025301) (lf 123159127375916) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553853078) (lf 120952655151192) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1121531563521933496) (lf 8117450199120411656248) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013707411) (lf 918841538581725238) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860085) (lf 1117004865827668044) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101313244) (lf 846753701665669132) (lf 15101313244) (lf 15101313244)) (node (lf 17249050873) (lf 9002956972751445442630) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663781805736280084) (lf 1135039060579942512) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127556637982856) (lf 122604942393356) (lf 127556637982856) (lf 127556637982856)) (node (lf 136905372803301) (lf 945837292856688660) (lf 136905372803301) (lf 136905372803301)) (lf 3309881))) (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 11745419407) (lf 123157382332456) (lf 11745419407) (lf 11745419407)) (node (lf 63227623530515) (lf 122608163618876) (lf 63227623530515) (lf 63227623530515)) (node (lf 112434676557187077582258228) (lf 13556875338) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 81000834017446539126980612) (lf 131952334995496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802102669479) (lf 1008905284254859310) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439131) (lf 93467615510536) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 7305793462074738245692) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981059645553156100) (lf 123158390063162) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16980091037) (lf 8855401038958056620110) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 76971720179724) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 9003056054142271029322) (lf 3326211) (lf 3326211))) (node (node (lf 990895282651824268) (lf 6715425569931664982032) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 129207314800843) (lf 891794096455729172) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792478797) (lf 120957419880486) (lf 68726792478797) (lf 68726792478797)) (lf 3162439))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (node (lf 102816619602099) (lf 136347495596072) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133264076883) (lf 122608700719172) (lf 51133264076883) (lf 51133264076883)) (node (lf 1135043461982748852) (lf 127558113624156) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3154255887) (lf 136352529055788) (lf 3154255887) (lf 3154255887)) (node (lf 12416639157) (lf 963869282075836468) (lf 12416639157) (lf 12416639157)) (node (lf 68725718605853) (lf 1098953083654373384) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067049149) (lf 1044938474623008828) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14429642887) (lf 963883583041880142) (lf 14429642887) (lf 14429642887)) (node (lf 1663171) (lf 136354475212884) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 101165002326036) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 990907373990936658) (lf 3293461) (lf 3293461))) (node (node (lf 319523) (lf 8855419019271705673744) (lf 319523) (lf 319523)) (node (lf 42336231399437) (lf 11409285162) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 134151828045866) (lf 16175194343) (lf 16175194343)) (lf 3178833))) (node (node (node (lf 7305658333200028598407) (lf 123156242235408) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325524299827) (lf 98961684070444) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045637) (lf 111057922941002) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077785) (lf 990885382684606506) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 44531361882121) (lf 819754099167117364) (lf 44531361882121) (lf 44531361882121)) (node (lf 138001394393267) (lf 1008926175512969270) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218653) (lf 127552744914956) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007711) (lf 1098986069003206724) (lf 1007711) (lf 1007711))) (node (node (lf 10537361547) (lf 123159665205334) (lf 10537361547) (lf 10537361547)) (node (lf 12027664488512300269574) (lf 1004384089891045384) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781959) (lf 9002812830075578630164) (lf 16577781959) (lf 16577781959)) (lf 3326251)) (node (node (lf 8486322024707295297670) (lf 8855256896282189807644) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849485) (lf 14093639762) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577380161132323242064) (lf 12348686392) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3277145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260777) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723179) (lf 5637505064) (lf 59927477723179) (lf 59927477723179)) (node (lf 1071978770998018190) (lf 1099000916034355242) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16309182643) (lf 115461874925636) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624270987) (lf 1080971123422527516) (lf 13624270987) (lf 13624270987)) (node (lf 1098979476296319124) (lf 138546787287084) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 189121973370964) (lf 14966161496) (lf 189121973370964) (lf 189121973370964)) (node (lf 8389615707) (lf 101160975990840) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013756563) (lf 123158390030390) (lf 12013756563) (lf 12013756563)) (node (lf 33538661785629) (lf 9150548943038434689100) (lf 33538661785629) (lf 33538661785629)) (node (lf 843877) (lf 882782498147827724) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 1044946171204337738) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506572230805) (lf 702640712344371216) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663051) (lf 122604942458892) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 81371108933652) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3440955))) (node (node (node (lf 1089541) (lf 3195253) (lf 1089541) (lf 1089541)) (node (lf 131403384971431) (lf 123157516566568) (lf 131403384971431) (lf 131403384971431)) (node (lf 102157552558725185994768402) (lf 1099000917242314812) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028083) (lf 15570108496) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 112710479093899) (lf 107214463729708) (lf 112710479093899) (lf 112710479093899)) (node (lf 828762948696850582) (lf 1008923975952810030) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 138003407855819) (lf 107761266884616) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889558125) (lf 882808888305942588) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12147990677) (lf 1135009371618508858) (lf 12147990677) (lf 12147990677)) (node (lf 516151) (lf 9298140911126400680014) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 945832894810177548) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 120952453791824) (lf 3293449) (lf 3293449))) (node (node (lf 221199) (lf 1008908580776525840) (lf 221199) (lf 221199)) (node (lf 8634058124478226456770) (lf 122605479264276) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68726792233005) (lf 97867943788586) (lf 68726792233005) (lf 68726792233005)) (lf 3293511))) (node (node (node (lf 2617319431) (lf 3539325) (lf 2617319431) (lf 2617319431)) (node (lf 102816619585683) (lf 131956428636200) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995625029) (lf 108858027212870) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 134155988795496) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956871) (lf 819750800632234030) (lf 9731956871) (lf 9731956871)) (node (lf 16711622839) (lf 1008923976355463220) (lf 16711622839) (lf 16711622839)) (node (lf 68725718491165) (lf 9002677717688710758412) (lf 68725718491165) (lf 68725718491165)) (node (lf 139104664395965) (lf 9003056046445689634876) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12416376969) (lf 1080977173353726030) (lf 12416376969) (lf 12416376969)) (node (lf 11953868503918561476612) (lf 9298140915524447191126) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 134155989721284) (lf 9932767252) (lf 134155989721284) (lf 134155989721284)) (node (lf 3473693) (lf 1044956066809086040) (lf 3473693) (lf 3473693))) (node (node (lf 1400995) (lf 9150666003643397701648) (lf 1400995) (lf 1400995)) (node (lf 51132727140421) (lf 14966784056) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943791) (lf 108863597101106) (lf 16040943791) (lf 16040943791)) (lf 3293521))) (node (node (node (lf 9740061023700435124228) (lf 89620667007004) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 64325255864341) (lf 918834384642424876) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 14965997648) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943320) (lf 9002893911361545863218) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10035389081661512728584) (lf 918841538447507508) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 102816351084699) (lf 1008919578711539770) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232520860) (lf 7231952416195958210572) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105583) (lf 9002956971651933814852) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 123159933378650) (lf 14698111123) (lf 14698111123)) (node (lf 15503843527) (lf 945830694914506760) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 846758101054357524) (lf 1908841) (lf 1908841)) (lf 3408175)) (node (node (lf 57728185999369) (lf 1008919576698273820) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713499443340) (lf 14764728412) (lf 112713499443340) (lf 112713499443340)) (node (lf 17248952553) (lf 127555697705016) (lf 17248952553) (lf 17248952553)) (lf 3440987)))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 1335429) (lf 1335429)) (node (lf 1351139265865949196) (lf 136347495268392) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 62127843434513) (lf 1004418177570586674) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528306159701) (lf 13154222148) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7453250302387237781643) (lf 95668450738216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 123159932780588) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 122610311331932) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 945857082723811384) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 1116999922186387510) (lf 1220629) (lf 1220629)) (node (lf 95509714816837451367415836) (lf 1117015866581385292) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 942183) (lf 882782500026875916) (lf 942183) (lf 942183)) (node (lf 2105585) (lf 8117513259410799607882) (lf 2105585) (lf 2105585))) (node (node (lf 103914386137229) (lf 819734300642836496) (lf 103914386137229) (lf 103914386137229)) (node (lf 99740291179273090748661770) (lf 122604942622732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181262891) (lf 97867675353126) (lf 7181262891) (lf 7181262891)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3375481) (lf 1409392645) (lf 1409392645)) (node (lf 1974447) (lf 1135009369000722472) (lf 1974447) (lf 1974447)) (node (lf 120410953375891) (lf 122608700489796) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028021) (lf 120960372670546) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 112710479093893) (lf 112163272884268) (lf 112710479093893) (lf 112710479093893)) (node (lf 1107986125593821334) (lf 819754093865517108) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956933029675162) (lf 9127526408) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 909830484728037436) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838921751) (lf 963882483530252364) (lf 5838921751) (lf 5838921751)) (node (lf 2105529) (lf 9150666037728258162766) (lf 2105529) (lf 2105529)) (node (lf 1990819) (lf 76973062422540) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 120953527566416) (lf 3293453) (lf 3293453))) (node (node (lf 1269911) (lf 927820693713305616) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 122605479329812) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824881924623630434348) (lf 108863060230186) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3244363))) (node (node (node (lf 10134560903) (lf 3473791) (lf 10134560903) (lf 10134560903)) (node (lf 8929043885775664726162) (lf 1135043453861691432) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 46734814781461) (lf 1099000917913403462) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 6936777503711955402790) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222791) (lf 107214061338670) (lf 11745222791) (lf 11745222791)) (node (lf 16711622837) (lf 1117015864970772532) (lf 16711622837) (lf 16711622837)) (node (lf 123709890977997) (lf 101164465455116) (lf 123709890977997) (lf 123709890977997)) (node (lf 1153060609606779068) (lf 909834882237677636) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12349259924) (lf 119859854393428) (lf 12349259924) (lf 12349259924)) (node (lf 15369609413) (lf 1080987070501879898) (lf 15369609413) (lf 15369609413)) (node (lf 7047274535) (lf 127553281785876) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 9003056064037875679324) (lf 3490079) (lf 3490079))) (node (node (lf 88859811084653856798556166) (lf 837755296490520604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140365) (lf 14966882372) (lf 51132727140365) (lf 51132727140365)) (node (lf 8855513644349823500462) (lf 120958225186866) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277139))) (node (node (node (lf 1122439) (lf 878300893853155356) (lf 1122439) (lf 1122439)) (node (lf 103916265447603) (lf 1135007169977434156) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038389123694614) (lf 115455096979538) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775456441) (lf 8117414170323392626744) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 79724123619464) (lf 123157383241780) (lf 79724123619464) (lf 79724123619464)) (node (lf 846779546229620890) (lf 1080987068354396218) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1826911) (lf 828739303156154380) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 990899677409542212) (lf 2056415) (lf 2056415))) (node (node (lf 8043618171440365453450) (lf 1135026965952036954) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023109831) (lf 1044909887320743944) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860044900) (lf 8117450179329202356244) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162419)) (node (node (lf 90068884532267570048622626) (lf 1080987066341130268) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1695823) (lf 884799) (lf 1695823) (lf 1695823)) (node (lf 8255348851) (lf 108864268189756) (lf 8255348851) (lf 8255348851)) (lf 3244381))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 155653) (lf 155653)) (node (lf 129204361715851) (lf 9298275991627431346204) (lf 129204361715851) (lf 129204361715851)) (node (lf 131405532717255) (lf 882796792805621798) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 120958896275516) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033271307) (lf 918841536836894748) (lf 5033271307) (lf 5033271307)) (node (lf 134702322573461) (lf 123158993141804) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553951430) (lf 115455969452114) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284712) (lf 882806687403638840) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5570453523) (lf 1135014320561684532) (lf 5570453523) (lf 5570453523)) (node (lf 1548349) (lf 981896874993287244) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 7305757406889440149516) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 108858899562566) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569877) (lf 138553499082876) (lf 51131384569877) (lf 51131384569877)) (node (lf 15637979273) (lf 1004410478438940684) (lf 15637979273) (lf 15637979273)) (node (lf 136905372803303) (lf 1098959680724140052) (lf 136905372803303) (lf 136905372803303)) (lf 3424565))) (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (node (lf 11745452199) (lf 98961684070440) (lf 11745452199) (lf 11745452199)) (node (lf 1513271052884082704) (lf 122607895248952) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 68727329169461) (lf 13556645962) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 42334217707533) (lf 119857706909736) (lf 42334217707533) (lf 42334217707533)) (node (lf 101717107957911) (lf 1117024657037197356) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 76974940848136) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 990893080339775544) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981059645553156114) (lf 927848738104918074) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 139100906021021) (lf 123159127425102) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990885) (lf 909804096448970764) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 990902975944425546) (lf 3285391) (lf 3285391))) (node (node (lf 990878240020267148) (lf 79170474704912) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129207314784459) (lf 846758100181942292) (lf 129207314784459) (lf 129207314784459)) (node (lf 15772246187) (lf 111061815083046) (lf 15772246187) (lf 15772246187)) (lf 3260741))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 32439284441139) (lf 123159127375912) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089988771729391762) (lf 990899676537126980) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982863540) (lf 15570108504) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 918820095354028164) (lf 131952334995500) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 66524279119913) (lf 1008918478797242420) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605909) (lf 7231952413996934955016) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672121417788) (lf 8117513251714218213436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159251) (lf 1117004870861127756) (lf 12282159251) (lf 12282159251)) (node (lf 680003) (lf 123159932780628) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 91269397528596) (lf 7047258181) (lf 7047258181)) (node (lf 3490065) (lf 990907372917162066) (lf 3490065) (lf 3490065))) (node (node (lf 1826959) (lf 123154966675472) (lf 1826959) (lf 1826959)) (node (lf 44535388921869) (lf 122605479493652) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210991) (lf 120957688315946) (lf 7584210991) (lf 7584210991)) (lf 3457359))) (node (node (node (lf 11208417415) (lf 918841536031588368) (lf 11208417415) (lf 11208417415)) (node (lf 31339638579221) (lf 819754091852234796) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610181) (lf 990902975072010314) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577650871) (lf 1098969576328855590) (lf 16577650871) (lf 16577650871))) (node (node (lf 9346855575561) (lf 1116999921649516590) (lf 9346855575561) (lf 9346855575561)) (node (lf 94905178124558541550600218) (lf 123157516812342) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766813) (lf 115458116829196) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056879) (lf 107758045757508) (lf 1056879) (lf 1056879))) (node (node (lf 6107144219) (lf 138551552344148) (lf 6107144219) (lf 6107144219)) (node (lf 56630687948871) (lf 1135043460572610680) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257831) (lf 9002758786880050085908) (lf 15638257831) (lf 15638257831)) (lf 3162411)) (node (node (lf 1035927981531652258) (lf 123155771654172) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59929625468941) (lf 655423) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722695761) (lf 107764488110136) (lf 62129722695761) (lf 62129722695761)) (lf 3490135)))) (node (node (node (node (lf 155655) (lf 3178857) (lf 155655) (lf 155655)) (node (lf 1053944578863022218) (lf 102258474057768) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998051014) (lf 1004410480452206634) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880243) (lf 108864805060676) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476770955) (lf 123156242333724) (lf 11476770955) (lf 11476770955)) (node (lf 134702859460757) (lf 1117005965339246636) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798001593970114710) (lf 122610311200856) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315186360) (lf 882806689282687032) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161191059) (lf 927848737836482614) (lf 14161191059) (lf 14161191059)) (node (lf 33539064438813) (lf 1135019264605585484) (lf 33539064438813) (lf 33539064438813)) (node (lf 140752589668572) (lf 8117414146134136815628) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249050865) (lf 990900775847395398) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127663781805736280076) (lf 1135043458626453624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127556637982856) (lf 945832893937762316) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175145189) (lf 9002956945263654748180) (lf 16175145189) (lf 16175145189)) (lf 3326265))) (node (node (node (lf 1335443) (lf 3506545) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 1135006070465789992) (lf 16040452263) (lf 16040452263)) (node (lf 63228026216531) (lf 1004418178241675324) (lf 63228026216531) (lf 63228026216531)) (node (lf 112434528969722038816768052) (lf 14093533264) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 81000834017453136196747268) (lf 138549404860456) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 100617327796375) (lf 1008906383766503470) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139083) (lf 97865662087176) (lf 138003542139083) (lf 138003542139083)) (node (lf 9298289549712696230074) (lf 7748515319844572790844) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537312403) (lf 1080966176089964602) (lf 10537312403) (lf 10537312403)) (node (lf 139100905971869) (lf 1008926177123582030) (lf 139100905971869) (lf 139100905971869)) (node (lf 1990887) (lf 990868890010124300) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 115454627168336) (lf 3350935) (lf 3350935))) (node (node (lf 270351) (lf 7527082309176361648144) (lf 270351) (lf 270351)) (node (lf 120410416439435) (lf 1004411578487455764) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930637) (lf 127554489745446) (lf 68727060930637) (lf 68727060930637)) (lf 3211591))) (node (node (node (lf 882786900221427845) (lf 3416479) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 133602945179827) (lf 138546787287080) (lf 133602945179827) (lf 133602945179827)) (node (lf 48933972369477) (lf 1099000917779185732) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 14764834908) (lf 2023543) (lf 2023543))) (node (node (lf 5301739535) (lf 138549404860460) (lf 5301739535) (lf 5301739535)) (node (lf 12416639157) (lf 123157382594612) (lf 12416639157) (lf 12416639157)) (node (lf 68725718556749) (lf 9002956938666584981512) (lf 68725718556749) (lf 68725718556749)) (node (lf 141304224719069) (lf 1098981670956761148) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429905047) (lf 123159128072270) (lf 14429905047) (lf 14429905047)) (node (lf 1728707) (lf 138553498501204) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 103364025614356) (lf 16443580645) (lf 16443580645)) (node (lf 3326229) (lf 9003002015344788996178) (lf 3326229) (lf 3326229))) (node (node (lf 352291) (lf 1080987065535823888) (lf 352291) (lf 352291)) (node (lf 59929625469003) (lf 14966669354) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194319) (lf 101167015591986) (lf 16175194319) (lf 16175194319)) (lf 3211601))) (node (node (node (lf 1122313) (lf 123158389719056) (lf 1122313) (lf 1122313)) (node (lf 64324987412501) (lf 123157382332460) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995510293) (lf 122609103372362) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077753) (lf 846774591849726002) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10035172900632860393480) (lf 878301994975412276) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 103916399583387) (lf 1135030263614505014) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053652125) (lf 9396125708) (lf 139103053652125) (lf 139103053652125)) (node (lf 115457138689183988937637950) (lf 945863679793578052) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 1080981571400237142) (lf 12550643867) (lf 12550643867)) (node (lf 12027736546106338197510) (lf 14966390792) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781927) (lf 828743701202665492) (lf 16577781927) (lf 16577781927)) (lf 3391789)) (node (node (lf 31338833174537) (lf 9150404801462079504412) (lf 31338833174537) (lf 31338833174537)) (node (lf 121509793800333) (lf 14966997074) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577380161132323209296) (lf 115461069619256) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3342681)))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 59926403964941) (lf 119852807585832) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092016033906830) (lf 846774592856358962) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 13154058308) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476885643) (lf 1116999920441557020) (lf 11476885643) (lf 11476885643)) (node (lf 1098981675319574676) (lf 981902372551442476) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1549304248486510676) (lf 134155384815704) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 8389615675) (lf 1044936275599687736) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 1080963977066709046) (lf 14161240211) (lf 14161240211)) (node (lf 68723570810925) (lf 1008926176989364300) (lf 68723570810925) (lf 68723570810925)) (node (lf 876645) (lf 7748515293456293724172) (lf 876645) (lf 876645)) (node (lf 17249018081) (lf 111057922818122) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914386186381) (lf 1008892088101863440) (lf 103914386186381) (lf 103914386186381)) (node (lf 50033081294923) (lf 990868890211549196) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925227) (lf 1098959680724205588) (lf 1925227) (lf 1925227)) (lf 3473723))) (node (node (node (lf 872488965) (lf 3277173) (lf 872488965) (lf 872488965)) (node (lf 131403384971407) (lf 1135007169977434152) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438002440724053245970) (lf 1004411581708681284) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641320629) (lf 884816) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 86321394720901) (lf 100066497314860) (lf 86321394720901) (lf 86321394720901)) (node (lf 1107986675685277862) (lf 1008926174976098350) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138003407790235) (lf 108860778528776) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889492541) (lf 9002893916859104002108) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12147925125) (lf 1135014320964337722) (lf 12147925125) (lf 12147925125)) (node (lf 516143) (lf 1080987069696573518) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 9002956940865608237068) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 127550328864848) (lf 3326217) (lf 3326217))) (node (node (lf 778267) (lf 918813494458548240) (lf 778267) (lf 778267)) (node (lf 8043708269824413548682) (lf 945837291984273428) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110016824881924623630630988) (lf 101166478721066) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3342663))) (node (node (node (lf 4764803079) (lf 3359103) (lf 4764803079) (lf 4764803079)) (node (lf 133603213598867) (lf 136354475212840) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045651) (lf 122608834773062) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130803) (lf 16375513196) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892722831) (lf 837765199141748782) (lf 13892722831) (lf 13892722831)) (node (lf 16711622839) (lf 8855401024664405458996) (lf 16711622839) (lf 16711622839)) (node (lf 12839492372788973043788) (lf 91268860657676) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 1153060609606975708) (lf 1098981670956924988) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12416360585) (lf 1117005970372755534) (lf 12416360585) (lf 12416360585)) (node (lf 11953940561512599404548) (lf 1080987070233444438) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892455) (lf 115458653700116) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 1098999263142838360) (lf 3490077) (lf 3490077))) (node (node (lf 1466531) (lf 85764860084252) (lf 1466531) (lf 1466531)) (node (lf 59928820162629) (lf 12617244732) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911055) (lf 11946033202) (lf 16040911055) (lf 16040911055)) (lf 3342673))) (node (node (node (lf 1188972292462395396) (lf 107212853051420) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 64325524299797) (lf 100061195714604) (lf 64325524299797) (lf 64325524299797)) (node (lf 48934106587207) (lf 122610311200848) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445145505848) (lf 97862441107506) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10035389081661512712200) (lf 927848737702264884) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 138001260109995) (lf 123157785247802) (lf 138001260109995) (lf 138001260109995)) (node (lf 9298167940976811278492) (lf 7305739392490930634764) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2105567) (lf 990899676335767620) (lf 2105567) (lf 2105567))) (node (node (lf 12550627467) (lf 123159933640794) (lf 12550627467) (lf 12550627467)) (node (lf 13893165191) (lf 1004418174752014344) (lf 13893165191) (lf 13893165191)) (node (lf 62129454243881) (lf 882786896194338836) (lf 62129454243881) (lf 62129454243881)) (lf 3440943)) (node (node (lf 10920940896786378440712) (lf 123155771981852) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 120960038027404) (lf 14967079004) (lf 120960038027404) (lf 120960038027404)) (node (lf 140753663541480) (lf 12348915768) (lf 140753663541480) (lf 140753663541480)) (lf 3473755)))) (node (node (node (node (lf 1597573) (lf 3260781) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 138546786959400) (lf 1433647) (lf 1433647)) (node (lf 62127843418129) (lf 1044932977064927282) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727597867109) (lf 134153572876356) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1155085) (lf 98966985670696) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 1117012562409111596) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 1098999263142838335) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 8117513249515194957880) (lf 16980599019) (lf 16980599019))) (node (node (lf 29139004465157) (lf 1135007172595253302) (lf 29139004465157) (lf 29139004465157)) (node (lf 12685107381) (lf 1135030265090900044) (lf 12685107381) (lf 12685107381)) (node (lf 942187) (lf 7453376395475658784780) (lf 942187) (lf 942187)) (node (lf 2105569) (lf 945866979670638666) (lf 2105569) (lf 2105569))) (node (node (lf 121506572181645) (lf 918813493921382416) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291233316286277107722) (lf 1099000914021089292) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943819) (lf 101166210285606) (lf 16040943819) (lf 16040943819)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3424633) (lf 4630618117) (lf 4630618117)) (node (lf 16174669969) (lf 123158993141800) (lf 16174669969) (lf 16174669969)) (node (lf 133605092909203) (lf 945863680263340100) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641205941) (lf 127557442535506) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 702640716170477700) (lf 113262784528428) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1515577) (lf 7896026217641687826484) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 120955406614536) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 9002920938456868274236) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237139) (lf 981896882039767116) (lf 1237139) (lf 1237139)) (node (lf 17181409464) (lf 981902372551442516) (lf 17181409464) (lf 17181409464)) (node (lf 8929278100447367282850) (lf 1098955282677694476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326221) (lf 1098999263142838352) (lf 3326221) (lf 3326221))) (node (node (lf 1269903) (lf 7896134284241535614992) (lf 1269903) (lf 1269903)) (node (lf 1679437) (lf 990873288258060308) (lf 1679437) (lf 1679437)) (node (lf 110016824868412175078228012) (lf 111062083518506) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3293515))) (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (node (lf 8929061900174174208146) (lf 810743593928343596) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327135158293) (lf 122609103142986) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 846767996659007526) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706439) (lf 123156980588590) (lf 13892706439) (lf 13892706439)) (node (lf 2039993) (lf 1135030263480287284) (lf 2039993) (lf 2039993)) (node (lf 139103322218715) (lf 103363488743436) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548161054572732) (lf 7748542345840383574084) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12349259912) (lf 15033720916) (lf 12349259912) (lf 12349259912)) (node (lf 13758931077) (lf 1117015867520909402) (lf 13758931077) (lf 13758931077)) (node (lf 6912794663) (lf 9932996628) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 1098999263142969436) (lf 3522847) (lf 3522847))) (node (node (lf 88859811120682653817520134) (lf 918820090991149084) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162573) (lf 13288333382) (lf 59928820162573) (lf 59928820162573)) (node (lf 1974385) (lf 127555295051826) (lf 1974385) (lf 1974385)) (lf 3293523))) (node (node (node (lf 1122437) (lf 819744752848519196) (lf 1122437) (lf 1122437)) (node (lf 101716973740181) (lf 102260219002924) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164807) (lf 122609640079442) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283625) (lf 8560136028093227171896) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1204243) (lf 123158390014004) (lf 1204243) (lf 1204243)) (node (lf 1126003273486450858) (lf 1135030263882940474) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 778331) (lf 8117396131735627300876) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 9003002007648207601732) (lf 2023663) (lf 2023663))) (node (node (lf 1286173) (lf 131956429054064) (lf 1286173) (lf 1286173)) (node (lf 8486466157489704943750) (lf 666609717040283660) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282160193960349040680) (lf 882786898073387028) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3227955)) (node (node (lf 90068884478223274941366282) (lf 1117015863360159772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523139655) (lf 884831) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 111063291478076) (lf 7852679251) (lf 7852679251)) (lf 3277149))))) (node (node (node (node (node (lf 286725) (lf 3260771) (lf 286725) (lf 286725)) (node (lf 837765199679471754) (lf 95660598984744) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 113813078204559) (lf 91265841168422) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 127555966140476) (lf 16443662547) (lf 16443662547))) (node (node (lf 5033517067) (lf 927848736091652124) (lf 5033517067) (lf 5033517067)) (node (lf 103916265447573) (lf 1080976068271767596) (lf 103916265447573) (lf 103916265447573)) (node (lf 999917328870719638) (lf 122609640243282) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445854497302812360888) (lf 7748515317645549535288) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10134659219) (lf 837769597188259894) (lf 10134659219) (lf 10134659219)) (node (lf 33539064504365) (lf 123158993207372) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827031) (lf 7453331359479384997900) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 1098987168514834502) (lf 8658067569) (lf 8658067569))) (node (node (lf 51131384569869) (lf 1117024662070427760) (lf 51131384569869) (lf 51131384569869)) (node (lf 15570878660) (lf 1004411577950584844) (lf 15570878660) (lf 15570878660)) (node (lf 16175145191) (lf 945837291514511380) (lf 16175145191) (lf 16175145191)) (lf 3359031))) (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 11745452175) (lf 963869282075574312) (lf 11745452175) (lf 11745452175)) (node (lf 1728595) (lf 882808887433527356) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389332) (lf 13556711498) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 42334217805837) (lf 15033720872) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669491) (lf 1135043453861691436) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439179) (lf 81372987424776) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 9003002001051137835064) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981059645083369476) (lf 107214866645050) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12685058205) (lf 1080977167783460942) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 8117477196528920117260) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 9003002010946742485066) (lf 3293443) (lf 3293443))) (node (node (lf 990895282651873428) (lf 123154966347792) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 120410282221707) (lf 882786897200971796) (lf 120410282221707) (lf 120410282221707)) (node (lf 1126030764498567338) (lf 11140726822) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3293509))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 92487031301390908245950482) (lf 1117005965339246632) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1089990970752647314) (lf 1044942872669577284) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1117027414004498612) (lf 884824) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 918820095555379332) (lf 131954482479148) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1405154423445291048) (lf 9298077846437966217268) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 51133398294557) (lf 846751502105542664) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245789) (lf 9002956967253887303740) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642899) (lf 1135019269370642508) (lf 14429642899) (lf 14429642899)) (node (lf 1614019) (lf 1117012562409111636) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 93468420816916) (lf 7852630117) (lf 7852630117)) (node (lf 3522833) (lf 115455969394770) (lf 3522833) (lf 3522833))) (node (node (lf 122056126677134) (lf 1008923973939544080) (lf 122056126677134) (lf 122056126677134)) (node (lf 51132458688581) (lf 1099000914557960212) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449731119) (lf 127554758180906) (lf 7449731119) (lf 7449731119)) (lf 3490127))) (node (node (node (lf 13355901063) (lf 107212048072720) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864371) (lf 837768490630152236) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972254741) (lf 1004423676739420234) (lf 48933972254741) (lf 48933972254741)) (node (lf 9150697582724241866934) (lf 8117414162626811232298) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 44531361898509) (lf 1135002774548742190) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916399648939) (lf 1116992771199762486) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218701) (lf 9395961868) (lf 139103322218701) (lf 139103322218701)) (node (lf 1056863) (lf 990899676335702084) (lf 1056863) (lf 1056863))) (node (node (lf 6107389979) (lf 981902379597906006) (lf 6107389979) (lf 6107389979)) (node (lf 47834057990151) (lf 9298276037806919712880) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911047) (lf 7231925398996240449556) (lf 16040911047) (lf 16040911047)) (lf 3244331)) (node (node (lf 1035923583015338118) (lf 810733700471226396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849541) (lf 778320) (lf 121509793849541) (lf 121509793849541)) (node (lf 70926084153425) (lf 108863999754296) (lf 70926084153425) (lf 70926084153425)) (lf 3178841)))) (node (node (node (node (lf 155659) (lf 3211625) (lf 155659) (lf 155659)) (node (lf 8633913991695749628042) (lf 112155286667304) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 999912930287337614) (lf 1004418177033715754) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 111063828348996) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624254603) (lf 123158389817372) (lf 13624254603) (lf 13624254603)) (node (lf 846777897163571348) (lf 15033073708) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 66526426882133) (lf 127550328922200) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410180968632) (lf 909828285167910968) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12013723795) (lf 107214598209590) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860077) (lf 1008923977966075980) (lf 68723570860077) (lf 68723570860077)) (node (lf 140752589668572) (lf 7305793435686459179020) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249050849) (lf 9003002008747719229510) (lf 17249050849) (lf 17249050849))) (node (node (lf 86322065875085) (lf 702640709391581200) (lf 86322065875085) (lf 86322065875085)) (node (lf 15570878600) (lf 1004418175020449804) (lf 15570878600) (lf 15570878600)) (node (lf 16712016101) (lf 990873288056700948) (lf 16712016101) (lf 16712016101)) (lf 3359035))) (node (node (node (lf 1597587) (lf 3539313) (lf 1597587) (lf 1597587)) (node (lf 16040452239) (lf 918834384642424872) (lf 16040452239) (lf 16040452239)) (node (lf 63228026183699) (lf 103361341546556) (lf 63228026183699) (lf 63228026183699)) (node (lf 112434676543674628493180980) (lf 720976) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 86321394720907) (lf 95668450738220) (lf 86321394720907) (lf 86321394720907)) (node (lf 135801968418983) (lf 1008908582789791790) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733373595) (lf 101164197019656) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 882808886963765308) (lf 2072701) (lf 2072701))) (node (node (lf 12147925139) (lf 1080971125435793466) (lf 12147925139) (lf 12147925139)) (node (lf 1135011022429913244) (lf 8855419053356566134862) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1892547) (lf 76973062357004) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 990907372917112912) (lf 3178761) (lf 3178761))) (node (node (lf 778273) (lf 1008905282241593360) (lf 778273) (lf 778273)) (node (lf 129206509461643) (lf 909808494965243924) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727060930605) (lf 11140956198) (lf 68727060930605) (lf 68727060930605)) (lf 3227975))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (node (lf 102816485367955) (lf 123159664312360) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327403610195) (lf 122608834707526) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147479) (lf 134155183489116) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301985295) (lf 138551552344108) (lf 5301985295) (lf 5301985295)) (node (lf 136901614297269) (lf 1080962874132299828) (lf 136901614297269) (lf 136901614297269)) (node (lf 51132995575837) (lf 81373255860236) (lf 51132995575837) (lf 51132995575837)) (node (lf 141304224719037) (lf 990895279363031100) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10134659209) (lf 123159128334414) (lf 10134659209) (lf 10134659209)) (node (lf 1613893) (lf 1008926177660452950) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 107762072190996) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 9003056058540317540434) (lf 3375389) (lf 3375389))) (node (node (lf 417827) (lf 1117015862554853392) (lf 417827) (lf 417827)) (node (lf 51132458688525) (lf 11946156082) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194287) (lf 103366038880306) (lf 16175194287) (lf 16175194287)) (lf 3244369))) (node (node (node (lf 22541129293831) (lf 89620666974236) (lf 22541129293831) (lf 22541129293831)) (node (lf 33538930286613) (lf 1135006070465789996) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327672045589) (lf 1099000918181838922) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528305946681) (lf 846774593728774194) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10035389073414974177288) (lf 837768497676632116) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 138001394393259) (lf 9150666024534118629430) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266232520908) (lf 134149814779916) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2105595) (lf 8117513256112264724548) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 1117010368419266646) (lf 14698127515) (lf 14698127515)) (node (lf 12027736550504384708614) (lf 1004413776705437704) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 9002839851673342902292) (lf 15503777959) (lf 15503777959)) (lf 3522861)) (node (node (lf 57728185999399) (lf 918820091528314908) (lf 57728185999399) (lf 57728185999399)) (node (lf 120960038027460) (lf 778328) (lf 120960038027460) (lf 120960038027460)) (node (lf 13577380161132188991568) (lf 12348751928) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3359067)))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 1138821) (lf 1138821)) (node (lf 59927477723149) (lf 15032746024) (lf 59927477723149) (lf 59927477723149)) (node (lf 62127843434573) (lf 1004410480989077554) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007157) (lf 120959433146436) (lf 2007157) (lf 2007157))) (node (node (lf 13624369291) (lf 1135014318951071772) (lf 13624369291) (lf 13624369291)) (node (lf 1098981675520925844) (lf 123159664312364) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 189124053770326) (lf 1044956066809110620) (lf 189124053770326) (lf 189124053770326)) (node (lf 8255332443) (lf 101162318168120) (lf 8255332443) (lf 8255332443))) (node (node (lf 14161436819) (lf 1080971125167358006) (lf 14161436819) (lf 14161436819)) (node (lf 68723570810909) (lf 8855419052257054507084) (lf 68723570810909) (lf 68723570810909)) (node (lf 942181) (lf 882782498684698636) (lf 942181) (lf 942181)) (node (lf 2105593) (lf 1098989367538090058) (lf 2105593) (lf 2105593))) (node (node (lf 121506572230797) (lf 9150287701274697891856) (lf 121506572230797) (lf 121506572230797)) (node (lf 99740291233317385855918146) (lf 1044912086343999500) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742795) (lf 9003001981259928535060) (lf 7315742795) (lf 7315742795)) (lf 3506491))) (node (node (node (lf 1409359877) (lf 3309941) (lf 1409359877) (lf 1409359877)) (node (lf 1071952929991475342) (lf 918836583665713192) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102158438020455122562727954) (lf 909834883244310596) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664576181) (lf 16375513168) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 112709673787525) (lf 107214597963820) (lf 112709673787525) (lf 112709673787525)) (node (lf 1107986675685277846) (lf 1117015864568119342) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224371956933029675210) (lf 111059801817096) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 891816085681651772) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 810733704834072708) (lf 927853686511222860) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548473) (lf 1117015866715603022) (lf 1548473) (lf 1548473)) (node (lf 1925283) (lf 990868890010189836) (lf 1925283) (lf 1925283)) (node (lf 3178765) (lf 7248478288) (lf 3178765) (lf 3178765))) (node (node (lf 188431) (lf 1008918476381323280) (lf 188431) (lf 188431)) (node (lf 8634004080183119200394) (lf 1004418175557320724) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824881924623630630956) (lf 103365502009386) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3162443))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (node (lf 6863008549520194945170) (lf 138553498501160) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51132995624981) (lf 990900776048754758) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130791) (lf 6936741474914936373286) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222795) (lf 918841538044854318) (lf 11745222795) (lf 11745222795)) (node (lf 1515701) (lf 1008926175378751540) (lf 1515701) (lf 1515701)) (node (lf 12839352759550854397980) (lf 93467883945996) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 1153060609606975676) (lf 7453376426261984362564) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 101165137297544) (lf 1135020368882270286) (lf 101165137297544) (lf 101165137297544)) (node (lf 11953940565910645915652) (lf 1117015867252473942) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986815079) (lf 9932832788) (lf 7986815079) (lf 7986815079)) (node (lf 3522845) (lf 134148204101720) (lf 3522845) (lf 3522845))) (node (node (lf 1368103) (lf 810733698323644444) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 14966816828) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 115460666966066) (lf 16040911023) (lf 16040911023)) (lf 3162451))) (node (node (node (lf 9731907719) (lf 783715955829489692) (lf 9731907719) (lf 9731907719)) (node (lf 11363716799950966136882) (lf 123157516566572) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 65426915254343) (lf 14966161488) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775554793) (lf 9002956961756329164850) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9731956877) (lf 107214463991860) (lf 9731956877) (lf 9731956877)) (node (lf 138001260109979) (lf 1008923976758116410) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135028616763637916) (lf 7453313345080875483148) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2056439) (lf 107759388000324) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 1080983770423492698) (lf 14698111115) (lf 14698111115)) (node (lf 15503909063) (lf 74773166751752) (lf 15503909063) (lf 15503909063)) (node (lf 66527500738601) (lf 7748515297854340235284) (lf 66527500738601) (lf 66527500738601)) (lf 3457327)) (node (node (lf 1400875) (lf 1008923974744850460) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 15570108511) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1990771) (lf 134152767569976) (lf 1990771) (lf 1990771)) (lf 3490139)))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 1138823) (lf 1138823)) (node (lf 11142112669538808283150) (lf 819754091852234792) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1513271052884099148) (lf 97863783407666) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 68727597867093) (lf 13288210502) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15944059559941) (lf 102265520603176) (lf 15944059559941) (lf 15944059559941)) (node (lf 93696104730989123407855638) (lf 131956428636204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 50033349713947) (lf 1099000919389798492) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599003) (lf 9002956965054864048184) (lf 16980599003) (lf 16980599003))) (node (node (lf 46732801187861) (lf 1135014320695902262) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107357) (lf 9150666036628746534988) (lf 12685107357) (lf 12685107357)) (node (lf 106994141370981130044981282) (lf 891789699281633292) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 990902974870650954) (lf 3162371) (lf 3162371))) (node (node (lf 121508719730837) (lf 123154966315024) (lf 121508719730837) (lf 121508719730837)) (node (lf 120410416455883) (lf 9932890132) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943787) (lf 103365233573926) (lf 16040943787) (lf 16040943787)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 1974417) (lf 1080976068271767592) (lf 1974417) (lf 1974417)) (node (lf 133605361344659) (lf 1004418178778546244) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104664461493) (lf 14093746258) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7526974222789667537028) (lf 13086916652) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339772813353) (lf 1008906384169156660) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956382669815962) (lf 127552476479496) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 103359999246396) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237127) (lf 123158993854540) (lf 1237127) (lf 1237127)) (node (lf 565315) (lf 123159664312404) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 990868891083964428) (lf 1876069) (lf 1876069)) (node (lf 3375377) (lf 127550597431376) (lf 3375377) (lf 3375377))) (node (node (lf 1826971) (lf 8043708236831480463376) (lf 1826971) (lf 1826971)) (node (lf 44535388921925) (lf 1004423673115541524) (lf 44535388921925) (lf 44535388921925)) (node (lf 110016824881924623227781164) (lf 11409162282) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3342667))) (node (node (node (lf 13355786375) (lf 783715955024183312) (lf 13355786375) (lf 13355786375)) (node (lf 8929061901273685835922) (lf 837765192095219756) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133264076869) (lf 1004418179181199434) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880247) (lf 882796792335859750) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892968591) (lf 123158389964846) (lf 13892968591) (lf 13892968591)) (node (lf 1531963) (lf 7896125297933001785398) (lf 1531963) (lf 1531963)) (node (lf 123709890977949) (lf 107761535320076) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609204125884) (lf 909834882774548548) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12349243528) (lf 15033983060) (lf 12349243528) (lf 12349243528)) (node (lf 15369543813) (lf 1135030266030424154) (lf 15369543813) (lf 15369543813)) (node (lf 16040927463) (lf 134150351650836) (lf 16040927463) (lf 16040927463)) (lf 3162407)) (node (node (lf 100617059360903) (lf 123155771621404) (lf 100617059360903) (lf 100617059360903)) (node (lf 59929625468997) (lf 14966898758) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129856946281) (lf 11946262578) (lf 62129856946281) (lf 62129856946281)) (lf 3342675))) (node (node (node (lf 1187977) (lf 878301993364799516) (lf 1187977) (lf 1187977)) (node (lf 134702591025331) (lf 123157785034796) (lf 134702591025331) (lf 134702591025331)) (node (lf 118211661586583) (lf 990907373118521426) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283577) (lf 846777892263657528) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1543675923) (lf 1080962877555081268) (lf 1543675923) (lf 1543675923)) (node (lf 1126003273486450842) (lf 1008919579919499340) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 778327) (lf 8560117989505461846028) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 1098986069003436100) (lf 2023647) (lf 2023647))) (node (node (lf 15944730714125) (lf 131956429316208) (lf 15944730714125) (lf 15944730714125)) (node (lf 15637995717) (lf 9396019212) (lf 15637995717) (lf 15637995717)) (node (lf 13282196222757368004648) (lf 9002893894868871446548) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3309875)) (node (node (lf 90068884532266470469812234) (lf 1135030261869674524) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028197556295) (lf 1826924) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 12617121852) (lf 7852679219) (lf 7852679219)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p31678 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10a425150718d420bf270bd0711c26353c22b8e16a14f123c52750a58b96172429e50a382820aca41ec83f107942862b28592a13f35fc77c84511de542766cb8efd08b63d3284dc6f10dee1b52819c33f007e049c8198356888b184c22250998a0e19841bb848aa12f141c76d907b0cc2122a222c117088942564fe84cf1635424e1a585a50a7942460238faa8a1b140c387850c9f6b01247da508f8376055a3b5c79b0ed50d861f38360a11b06ec0d3508b821a111a844ca9d20f5421e2288bf0a10b4214229844b1c29421671c845f1c25420e5fa908197da112c5f8507f84be00c41008175060141f637986daa0f701740f450798a0a141c2204a9d8ada15a43814247839e091a54cca9908522a7283ac34d021a1112839d07320e941de35082fea0eb3b142288ec8a0e7118c22b81851d8541c68388d5508a63562838c46d08b638ea7f3c70d1fcd41be388833ca0db0d34222506b8ab201542bf906980ea419e40a87338ffe1cca832c1410571418e0e8856503c94186194833ca0bf032c111505d8d420c0282dc16d035141662d280990419415e2a2857ea0ab175c2e9853ca0a711d424a4353867e0d4a288c7190a2140fe10a903e9a4f349c8298d19079234fa829cd2720a60f1c68d5053879a349e6948d2707be3442828c599039a020c81081ff1f321cda827c6f70dde1a32826c7070d85412e0a18488a0930f3c1e58efaa08f00f4820504583760562821c1cd010e07fa820c54906b140fe1f185490b320cfc0e68083007a07fc3b283588f4f1ffc3d3503d8376057281dc7ff0e9540e62f985f10e0540de0ea813f021e07a4296825aa06b1b4c32250338f521d363cd874ca06314ac29686ac9db715bc76d502f823e062a816c71d067940ae38886daa053171419a80cb0441409e425884d104d40962e285af0bd5408e19f83d50a920d52810c0831fa11d262ff84690202049c123877b0e91407e063870b0e0540761a485090a0e0df280dc71d0b7d406633d86830e05405e2348126a02b021c0fe477b908a1dea809d0130b5e16c458e5013950a16b4551501181aa03ea807cde503da3682806ce1b0a8e38727a1cda903da37ba774d00d1dd2152c7a1500d8a8e1524775500b822e112214fc333053d402601c835500e2401e39887a0a00b00e41aa50038692018c06f837c83cf0744034822d03cd40061518eda9fff023c1da4ffd8a0e3e040188169038d1dc642b87708ea321343a84ffb828605727f8c6511fe1031e34e869b0a79030e0618017018d3dee0e881e69e2b023c1db4edb83a23dea690cd211dd2344c76d4d219a420f2c1e48d2e9a433c541f18d209ff3153434085929fef06cc0784ff58d3e139436d4d1387a20f2468944118a12037c2084ff3811e0ee2773cee71dd20f846974ee787be0f946894d2d9a5a3cec1f18ee69fe30ccc0ec85c5044606dc1504fef808e041c0184fed82820b440ae4feb8d32059c1714fe98d523f9e2e487029fcb141435587029fc7184c08b825a9fc3180c29e86570c8d3f3628f8fcd0b793f7e1368471020204a27eec55d00ae0dba398c8470e613f6e0238fd9833604da7ebc05500e91a3e10e80e304811a2e34786f10d153f5638686d49fa71adc1f285bc9fa300d41ee80eb01553f3e390879e9f9b205c42288029f97165c2dc4fc9808203e40604fc78b3208542dc4fc58d7214527e1c0bd031e071a7e0c3550b7a3efe3d1881b9072206a7ddc6b90c5d1d967dd87648e4b1c9441a862e9f7b19940a682b68f6f1edc7ddc8450f3d3ee60a781c69f6f152c01f847106b13ed61f683609f6719940a684889f631edc42287369f5f19dc33e8702907719d43c3885710753eb634f84ba9f57023405e4fa583a632aa2dfc5030a21000e1e180028b770d2c7d245158b7e14542dd4fa982a2071a7d3c597079a16f27d2c5a501320eda7c6c53d0bb618143814007800e00147d24f79811a089410541078212041c0e344838906199a208c5d908211b7e1098dc48dbb1b7437786de801307541428f78800700240018f8c9f4b17fc1234fa38a1210427c9c2131f253e867bf81c68f671ffc3d94f9f844a09027cec8450f6d1eae1a383608e431c843d54f9b9c6e1ef61a387bc9b7b16642cb8dbc9f3321143b24f97804e04da7cac7ad0f713e4e00380030b3207f23c6c143038d1cb6396878c8fb71c943ed4f91801200047c7c55906d9203e2bf87238e46203a3d6c7230f593e362cb839a9f171ca43b44f898b7a1edc42288169f0f15342a78e1c8f7b15441b0477d821604da394c7290f791d7e422875e8ecf1df441c87669f0b156c2bf4f83821a04da3a1c82b0e853e060a3814b006105160a4814500613dfe09f813d00613df634f816f09753dee03481e89d3714141cf84108c9709f4085825a8c8b192c29286449d13074411882069d0f3a24225845f1d0d3a2674484531d353de6085860904b53dde0a0815c9edb05ac0b783b89ed706f40d44f699ed23db47b54f759bd637fc1318dd49edb3db47054f699ed209c41318de09ee724f4214893a9ee31bbc7b7c16d05fd3db61338dce9d7b0d341a583471d6a3af47638ed1078e127449e4f6b9bc63da66fb826b1b993d9e0308065038d3d7e0248f5e9ecb011c09b4f63889a117c6c44f619ec23d8c01a8cce9ec7329c7b0c037007632927afc3e906c1) (ReplayFast.packedGroup 6 0x5a40b58030a24f181c83a4759838e0ab411b47438e861d623e1c7f10f85449641285eaa24705b482e51218aa2191a88fc6f10dee1b6a88ec73d1041446e32e8702a2330e5488bc5c70801445630687028443171c11050cda19a0fda889c03d0159444606585c5105d443e0b1869505c91c6638c850e8f1b141c3c651038262440a875c16f21d544363918818a2171c3c273850e894b1a641ca84a4a2131aac25f47ef808e02fa12ac6a502e20954181474f8fde1d3a883c6c510a71d5c4294753831a1d4c078510582ce1292881c12d006144060e08158a1ff159487d50fd86e614f287dc05d1ef53fde7fb818ca1f3173c2fa50f78aca3dea87ac75301d943ce0b784bca1e3170c20050ef89d2142a876c1bd01f5437634984a495b72b6c38e90dca1d70e7c25e50e980fe4042873c39f0821435634a8d2d0b8a07e441287710f1e435411050e5873e1b960bc86ab097917be37e848a8bd317bc37285e88dd31b1437485eaa1c7180c32350e180fe03ea86fc4eb0a1d43762df8adaa1b7046c0ac50d982c6063286bc08f018943560d982e4a1a705943498429094543462e382228e8f159483d40f381e61d1c2f650cf831a03d43a9c7430ea5431e3ed87a4a1831a4c25150bda04e1b12854c8351015427e0e0815ca12f1e9c3ad50898ed61d7283fc3f907e60e7c279505f9c9607bc6d5505180b2016c0e350498e4e1d6a3b7c76f10a506e60dc88089e873d0c65d482f81e217ac3a3c747105d411e2e68412a083152c85e451f9046147a81bc5cd0be940961b8848aa04303340795017822e184c12e5015802a008409b500983aa41fa7e1c0471f853f0619f8fc0a00b07448634ff183a243027f3c1d121111d260e787489fbf0cfc8044fd385863fc27c7c1d1212d3de66b1909e9dcf00dc80b4d2d8e0e4092689c5471fa521767738d2c90b713f4854485987a2412242bc21520a121561f19046909b1a747f3436186960d82425c33520bd211e0a09036908b0cfc820483f867e401241cc59b202920ae10a902090030d047c747ff8786344a3fbc03f1fbd1e760e98f7884430cd411041fb839a07ea0ffc1cd03fd07f60e681fc86d30d041b4436f86820dba150c333054107760e581dc83b7072c0ed4223866a088a10fc335043d0e6e1a1839a8493073c1244355867e0d521a8c33f06a10d6619f8358886b0d1421a436b86820daa1b6c34106d910c61a2843088670d1421944a589fa1292200c5010801128627e84a08e571e74395476f8f3a1dba3a3c79d0e8d06e640081b88eab20043aa47c790021f1a3cdc8010fed1d16400874480271e6c009473d8f361cf239ac79b0e691e063cd87808e4f1ffc39347d38ffe1f4a39dc7ff0e751f763ff87dc905320ac41447c590561f123bbc82b0eed1d8e41587628f0b20fc3c247e3907e1f8a41ac84d10951fc642687f08f2321343c8476d909a1db2403c857100d1fbe42b87ee8f83215c3e0478f90ae1e3a3c3c8570f0d208e41188348ffb208c3fe47eb90461faa3fdc8390ff51f3e41c87ce8f7720e43dd47e9908e1fa23e6c8470f99200e42288028e3f211438f47d7908a1f5a376c85b0dd9202e42c86ec90132174376480790aa1bb228fc8070a3d2016402851e9007200c28f475d9016147a3adc8090a3d06e63ad81b88eb31d640dc472b8eba06e2009c72b00251c9e39380128e3f1c7c00950cd87f20ee2865c04b0f550b8e19882e285cb0cc417244a389fa128a23cc4ff08f111ee27f847a88071404201439986860e621cec34307390e5e1a18396886f0d1421b4f6388ce3d8a85bc1d3216d3eb62828fac8a23140c288507d8df241f283dc1d120f53ed61a38fb4a097141c825509383a6424a845c34d2115418616b9060a00315bc80050438b36410a7ffc34b1ffd402e309900a9fe70d2c7f94fb7867e3eda7f5c3311fd53c561a58f149fbb0d047ee4f7d89ca3df220ac5090829081e0e982068417074c105420983a608227afc34b1ebd12de28284b687770d2c1dd43b586960ed21d9c34b0765192e0ea864a881f1424207440d8a121032209c509082511061a6844083d307440f441e583a207920f5c1d103d508360e9820c9d130244744425783aa095a12dc1d504b511261a6844888870d3422141e383a2078a246c5070919122e283848a8913141c244425f83aa097a12cc1d504b109760ea825c841f074c107437d86920df21dbc34b076d0ee61a583b8888f0d3422344858a0e1212243c507090d3a6e2e68e9a897f141425f44bb8a0a12ea25cc505097112f628284bc9edb0d2c7b6450b8a06142a287c5030a1d42be1a490ae9cbf0b5472f5079869a41e282cc1d320b13ece2838fb29fc707547f150c980961ef2863cedb03d215941c64e658bca37aa0f3c56f03cd39866b08d651cca119c73050c5807e0d5a3a5c7ff0e96049a861c52d0c8543060a1909702b11f9640087e48f1320fc3c450bf82aa0e4285ec62d06ae42ee3d38836a173040481950b7844e024410550b5a07620da859c56d0aca1a1a858c05d00d20e32857c0690ade0df206dc0db01ae00c21abc33f06ad397e32d8d8782820ada6b1cd63089e11a42328d769ac7358c22e84591af1358e6c384711dd911161a684449ac3358472f84711ac5358623484651ac142b60a19098a157117477747578f3a1d5a854c1670d32)) (q (ReplayFast.packedGroup 6 0x1154954c5031695485693b8c3e962f12745a24b11893a2d1a584c10b04b92c1663392af24ee32045fc87010dea141c2828c9b07a231d42fa85e5162e2c442148b08879f2fe495492b117ea2f8c93a86fb079e4acc5ed8545007a2c141aa87a3242a321a582c45316094ace04e83f0a42b1eec90a52b1a1924abe04e83f4a55b1274955c5030a0a2d12954cbb1177e49d45db809d0df64aa41fa8b04a55349d45db844b17754a9e281850515354a96391857aa5471824085828504b948562cb921517d949ce8f08503037e14148649272a54311d459f529f87d63ffa94ec0570aba0db294dd0790a4a1eaa80ec5070a0a110c83c80210a5a40724dfc7bb248926f628385050a1226f421489bea533017c80e52978df61bd4281850507da13bc27881a10dad1c9639287a4a52b00642214d13842a344a1dac5070a0a14241da83b3004e14cc22452938a062d32948c5050a124a3e04c85a507754a36304825ca5170f9c94152898da613ca943c6af09e54a1600f80bca507141428483b50766005c29187aaa503208c313527f8a0e1414805527d8db60a2436a4221819e088293dc7e90f4149e638086f50be943860e285030a0e14245948b55083643844e352778a0e141493852758c0e41e2939c1a309e149c60868442a0170d3480548378d5605e418040078a9620c441b877b0f4e001c1ab526f8e261a32936d14b0af915fe33881ef0afd478e2a191e2a4d715949255215810a0f3c90a5269995a09b465352678a6608324ddc3fd137549961739058a4c71bf42fa4b05884e130458252618d3e12da582c4b7093a0f3c582525f893a2c1292ec6270b5a15ea92dc52b1ef549662d283b8a4af0f742f285b8a4ab08947bd5253810a0f44055525189de05bc27c524f82de12fa8ffc5970bca47fa926c2e704b9491604285972489492e15181e8a4931a8436b52478ab215fa922c3d10735490e151825aa483050c243523f87c60d5291ec63f0dad48ee04b80990601468e33291a2a4730df402f83909f1302142cb83d11f120e6a8c2c285230948de0238137004e031291ac4a7211548ce1448644886f04143008436a4630f242cb85bca45f0404090522d801e092240ec823103947a61f591e88ebb09243c0875c8f331ecc3cc522b8f521d3409152298c5e1d2c41b52278a4614cc3205225893a10da911c7a90e9a049a910c019004e030290fc5990b71487600f80c0a437006401380be9f7711742fe8fbaa43316b441752178cda18b2689c5991a25485624e839ca42717942be4f9180e6419c2be400387fa000c7ca8f90a42315642be520f9f2a0e6a906c60720d9482e0818126a41311cc83652078f521cd403a47658eca0d528f7c20923de081a902c1050e3d42e623890b8a40719b456d52018b4a026410751ff878616e28a8d1510afd47f62cc8802a3f7166c1cd51f984c209628fbc0150f5542d6080826d23e63b9e85a8ee6a3e7150c13691f2a3eb10d43edc7db0f6147ce2ff91e2a3e3164434251ef8a56007c0f551ed803e02fa8f5c54f219547a62538ff2a3cf021c2cd839ca3cb021405651e38cd611a431651e18aa23ed28efc6070c81477608b861304bd476e2a791d980921eaa3bfc5ff02021dfc1618127216a18b28ebc60904b1475688e80aca3a7020c05651d1833a3d928e7c66b15b547360468206a397180408284348eff091c3a5877ea39317fc31651c78c0e422a8e2c05d03c5470e2e285eaa3830cc434a8806a37f10f424651bd88520e542618f1aa22b184488a51bb8d2a1b1288bc0cf222d43f67d18413075643f28dcc14302b146de049808907e546d605c81a8a00f014c01c8075200e0d4a8d9c1790d5612ea8d8c0d101a600c28d7c7150a1d46b60b191ab8d2a0b8a8d4c65302760a82887c31903f2443a8d2c7890f25441e18891069fdf02340e98feea02746948098a9ea34f132c2638b4ca34b404c5b185b3163133460c2818719a1468e0a6848ca34305a40d14f259a4e216477083e31e49467e08a8111038d46767908d3b07963bda8cdc5b10b5a2a9a8cccd8702820a040ad5197939e106459b519582da071a8c9c16d060146460b783a50979463e5b089cf08362cda8c6c5d901be104a8b4c13b22d145368a68354a2470c94891518b8d3244128c3d187139d46260b69076a30f2d8420e8b1aa30b1824323518382ca131c8175125900e44927fbc1c90e8a1d547fb47438e8603c28c0c041017945de8bb817304ad45de7f1917704b145fe2d1820ca2fb06c4172517b8d261b128bcd15d031545de30884baa2eb0acc32f825ca2e709147f551718216095a8b7c14d091545b60a1848aa2d70d341a584b8a2b707e4814915b05c945a6329829ea2cf0e9c0bb84bca2c70e7c8b151658e0e07242d780a1105d06e609d86530371458e37786f3097a45860de8fa2a2bf214c0c6515d8eaa1e5a8adc7910ee5441e0b18695220e06328acc0470179455e0a19024a2ab05942515153837a12f28a8c7231009453e39e87a8a29b15fc8a5c7230f4145261b88412a28f010c8288030a28b0dc4206514387060562767c2151d9d450676d838ea27f16c471a513d8282056a89dc70f0b7d44e629185330c8d44de34e820ca26b0dc41c3513383f236fa898c1f7060144be2d78e34a25b1534323512b842634ba86fc70f21bd3ff605a8ffca253) (ReplayFast.packedGroup 6 0x197497452178a86485a5d6c54717593eee13a8fbaa4af150492b5199859a466286ac30f21a91d261368748a5e7119497652f181f24602912c457244948c62a49230a233033c88c44a582ce1292869c4c721a507f610a81fca37f19748df51ad862246b28c8c4e3232143ae27190ea90ab0cfc42a4839839a20e2830c71120c13df62828f7ca5df151441f50d780920fa486b41fd810616640fe52ed8a960d5a975c4a707714ba629d85391f0200c41bc848aa5cf041c09b52e587460364207516f8cca45ba971c55f0ac21c0a970c60904fe191a92ac56524a90a7e328829ea5bf05bc25d52db8d464b6a96ec1bb03494b6e0b7843909c612ea96cc59d0775018e03181c6a5af355c1348dd8a5ab2a747b381e8a5a7445412e52d189fe2d5a13cc24504f14b3e2e8853ca59b136c8b1850ea5871be47d152c18b5e1c1c2f54403819a106c2e18402a56b1824320529b812e12bc1dc5295811a083264dc70b0d093236228846908ce4b0c6264b0187860ff45804c1398de4a446094c8184da2f42633c5070a0a4a5494d4b2f962206fc2b992c1165e319c5c980030236421c64081a50ae6000c64681830a0627d2640c7010dea14242b9928b18c6324c2fa92b518e5319e59792c124ea2c4438086f50a1215cc6338c9b171e3204001928b210e317c64385f518e24ad61fe85e5164d326e5888b2f0ae611d464d811b000649e48708b8a99372c4423a85030a0e2e848438b3e98cf2c44633844b08ea140c2838b3e98cf130459792750a0606fc2b98b8f0006060c08d9087034a27d2597d2c124ea2cbc58891e118cd31d62a891d898cf3f3438086f50a0e14242b985f5256a31d46408c6719364b262f283fd08ea2caa95ac7010dea15cc2fa85030a124b245db92cd18be4ad463852cd8a0e11d4225849d1682179462e52c9a5921c0437a85730bea140c2828c8718e24b2e2f28b5aa593141c282847508962cf2597d2c123c23f3493a8b110a0a14242b98c63191a31f424e9279192631cc2f283fd165d48960819224a58f09fc12d52c585a2056a961d275187d4b0658883630ae60e1a95fc19b21214af65d0927717d94aee5fa818517ad4ae60468225040d4ade80e8be2a52f478494b52b58bca0ff459a52af882e2912952d27517d9421e8438bf117da11a493a8c02a53b11bc2318c94a4e700dc7eb525f8dae13ca4dec0fb13792c4628385091621484e08d81c302b147fe0cd9158a3fb040c22881268ebf1174316472f8ebe1cba5a3c5070a122d1a8a7c08d0415420e0aa8b6c878f114c1e3925ea03b1414284808f07753f36282850907d23ffa7c4c80d0af5327e2ac8fcc98671c847ee4bc5839a15048fe4bbf9946327c35e8c32976f31b424e8c86885b0414300875c80072e845ff800317f21c0437a8503085a49dc84185f517d217945a44bb189962d12216d291179a4a2c2168bda8b5316a42bd442d87c600f42a083550b32085404183e3007a10b25d6c6b70c4d2dc68a5835496df10a459248219f7e0d52217c3fd253910b6281850516e10f3e95287a080070f3c217842d17fe2f8c1e88597010a000c5fc854124ee027438086f50a06141441086af1f1216f440f873b24a602b40be84f117d217d41f980eb07fa2dbc5bac38117bd20861e7842d17fe2fe42a0800317c602141e885030a0a13cc0be80ad0e7a20848ff8be896e31ea43d1873d103602b42de817d250d076e2ad805303e2076a5b7c5410a06141c5b78b7516e202142cb85e523fe205c7ce839d169210a45aa400397c600d401e8bff17f22f6c0018b6c974715141aa442d885a2ffa4a8c19f0a061414944442d97c6085c5f483d10b2e0f3c2179277013a2fe438086f50a0617942fa842d12a20fcc58c495197f217942a085030a0e14142848bd717be067c857838109e62f245b686af0ab607c42da910d0af910b62f285970686150428385050a1215641fe92451656254459787290eb610b45f6400387022f7c0018be896d705545e94b478ab61564588cbc9215e2f7a30dd14f06a910be5fc8bb1085e186c5d48545007a0f2c1aa879f1f3a2ecc1fe92451789272e281850524e61b4c277461b86862fe495787010dea141c282850917660f141fe89cb178a17d42a085970bca49144a88b2f16561ee47ce872906b61c8c40b875b164e15ec2da85f7085a186c33486af20f219046c649cb8a06142457f442f97622fe45d689cb16222ea45e285090a0e42bc5d1838116d6014c0f88035203a2edc0e5808506864abc2a08597085e20349098bb2885f1c7c217880296232f145d88bf907960d3c04e87010dea140c2fa8bb307e6179458c4b0581422a2a4e5cbad160a2ea41c08b6b013a2fe438081c50dea14145d980fb178a17d407585e513952c165fc80850a8a00f41e583550f3e3e74588839c879f0f3c5828b47177d4abe28385090ab615645d190af17594ab6342866b16952d1e5e38bf90dea140c37f8bbb0d0a19ac95a4b118b2e2f12582c3cf160a4abc9568b10937b0ff407589bc962349dc37a86ff0a0a1a1458892b7093a112c5a352b78a06322495ac46116954ac65ba838118a12c462828c9518fa115458852ad960a0f3c95792770a0614149568c9519122c5e2258b16a55b2fe43358c7d08aa4ab2957cbf918de4ac4957866b18c54ac637a86ff0d094abe637927718be))) (q (q (ReplayFast.packedGroup 6 0x3a341eb8d00a7db16d47df83509d070f0c74153eb9dc638229ead3d51c694fa620b894ca7cf337c10a8db89dc74fa49f34d299a520f141eb8ee29a53346c1df8d28a7d3085c1098cd6a7cf4f4466e53e582a6071a6d6c07f1b594f8e1b8916e9ef33de46b18467089a36329f0c05d27711fee3fd87a2986730cc3cf53df99aa08446cc53b1a762357a9b1c03f1aa54abe52992af147936b66d686c526c605729e7d3cf1c8d4f5e9eb8df4a6c736b436281590df21bcc1459362a7bb06046ad4e4b9c9632f29edc56903c942262cd90891071215e1708856a7b319c452542338ad208ca9ebcdb5042a336a9eacce3042a36fa9e9cdf5198207b46d753d1842a085c6db53cda79a32929e7cdc3042a339a9e6c215195534463ff83dd07aa34429e5c3dd078634929e3c417166d4f169e38cc0a3f7021c8fd537d88a2118c7a6536983da36c2992cceb03e23352725ce4b03e236aa987ce3b1ab21174727527d9efe055a6d6cdad0df21c0437e80f720724f141a39325261e47849d4871924fa32fc453530f80921be438086f30dae1b541f6930f038e4da437986f90daa0fb49be85cd02864e541c753c99c5207c46d253c79b5e07c4728532580920d1c2e786f90de607449dc914b2752007c19693250da94f1637c86fd0e0240e41c853c38206116c81953c180724be26d6c6f90de636b419493438dae478436d4dad8de64d0c37c83291b594efe7bc8d631c8211347244dad8dae18ec9678390997f36b465f8ca903de32ba6d6d3bf03e607b46d653bf9b3a07c46f953bd8a92151472853bb877e0f5471553b98ad23dea9dbce35079238929dac569045a3dea9d9c03920814ec622d8e40a75f38646d081f119654eb66588e0703e2367a9d5c28b02b14ea631f93a8a2971be437986d722964ea631b90a4a74f37ac9d2ccb903da369a7abcf5719714e8e6e381f11b313d5e71981f11b4d3d467bf815c999b11342328ccc9dff3d4477b8eff089e3bc27a8cf57089a11947a84f579eae11647a353a1807e11c4820539d8c264e729cfc54920194dbe31f8552a65f1be437986d722964cba93ec6f90de649f2997c6371b151e5668083c51d2108863ca8777044149b68cf8442a2bb006c01480c49b13362422c8d7a9fd741c49b790768d8b070407d418b83161b12792c567265d349e180926d05f91e161848feb22ba460a13cc78504f10b8e0dd81c101363dfa14fc29f03620b8a42ccd271e4a21641f283e11dc5077602b81dca133426429e4f358986129274cc41916693a5674a866b1d313a4e7498f390cda3cd29cec117088d4e6e0998156a6ff04cc14b424b84964dfc17f51ed802a47b29ccc5991f814d3e37c86fd269d4e5e32386d4a72b159c1be53938c12096a9c8c0d5081d4e3e0329380a6c314849c75357a6c24d5a1e3cf111dca3cb41e38f32a71f148c2ed4abd8c9e2af29c0c6f90e021bcc9c0538d8b3a0eda9c5c08b0112071a9c4c04901794e1e08982e904ad4e162cf820aa70702540e35381953a07aa9bacf7f26ea00c29bfc1bb056d4df600a801f01894dee3368f54a6f3167c1044f6f8df21bcc36b4251864609447b75239a4720e1a9bbc37d07114dd60978156849b0b3412653738a5a14cc2ed44a58a02129434c880aa6e30adc15a81491ef54bd617e92f505fd4dbe0ba820a90a71344429442d839e10b2817c163061240ba9b6c1d103aa0ad29b5c59f229d4da637c86f3065a1b5a9b3c4ff21a61a4c405c7f110154b3e2af8592a2f346b4188816322f1362e2ea92ce9afb362c2268d7ca6cb007401580c499a7188c08f80a319a54d8e14386d6a6c30d341a48484a6bf2324465853c91872304461853ca6bb050416a815c849b09346c3535b84ea39229acc26d1bb10b3e37986fd0c6a0b3c34453579f02122a9aac2430c294d4e3038646a6a303840e34a4d8c46188452651198122082a563cb210c462b1a3e1c4a50f8644629a7c4bf03761232429c6c30317214c0c5534d8c4a2b6a9a5c4291e614d2627686daa68f13948795345804e008407053438652452a9a0c13b08f14cfe1698686a673356c99c8e52a67b38dc6a9826d1ba94cee18e825f05254ce61368ddca66f0c84194825ca66b06ec15d50d9861a4362999c4bd096e05cc836533185e6071a997c3710bb54cb635e86b91d4d4cae0bc8171088d05360a682b8a65315441fb483d907a19ca8d4c3cd150920ee41d91a89cdb0914736531582264c5291ec16522be45ea8a5c6f90de648f282bd05722960d42993c06503d14936141924ca64b0fb406247b381161eca991c3ef01814c8694a831f1f554c7e18f9180a63b4c0470d83d719d941260809048a63701a47bd42a980ca0aa298cc5af0b62290a934d26919854c5e0bc816f065d4c56174825ca50b005494253139c6e099c6ea53119a8a09b46cd47b3832a02f23b0c7610f663f72154c2a903d14c3e045819501894c36176820ca617042c12d53098342030a983ca6b152618845485305804e02f284bd0971f6d4c0e1f58f14846708cc2ed530187aa0f7466f52ff9c220f8c67152fd811a030291bc19d246d2a9e3128623154d4bee087825a94b301040604a3f943228fc2d98a58a5f317fc820526d8226096a094d26d06a902b6094800f01594bde00f820aa5eb0254105442d868a10b23bfc2730efd3f062a48fc0a5d3) (ReplayFast.packedGroup 6 0x3002575d13b12e6300459e8485268e0dc45754b3d8de216fa591d40d0a7925ce27e84ff12e62c8c59e913b16a52cf64b984ff09fa2c8c60085bf0e2a2d44598c61f16792c8e4b98c0116460dc4598934715d52cc689d897296474d1c2df86f10de61c3c245941915d7140427e8b3116452ad62328c4692e713f45a284fd0a022cb426c918d156a13fc5a7916f15d602b46008973162a50745ad841d13924e4406a84130dfa167424583b9271e005c3d58a5103b2301c2328c04a83b136428084fd165a13fc5a785cd208e1034a0e81c101260ee45ae90250b42187c31186f116be2b5c84d86d7065a13c24b9c4fd0a022cb426c918d156a13fc5a7916f15d625cc1a692e528da07047c0814b08260d749c08389008629446b0c1d91ac151b6a1c90250dfa197420683a10a795176a2e8c3d08e22ed2a2ec45928b951ae206840f0dfa51a60e0848ca8cf103420786f9037a12faa32c4ff16aa13fc9c8915328c7271c270841d161d518627083eea8bf1a7c25f545d88ba2e9a8a9c40d081e1be48a95161896e12e437c9160a21305e4884545b89fa2d129a7c4ff167d2cc628084fd16611a9e9a7840c8d471a8c353853ca8af16b464c5235892647a662283d51931124e1e9849297df4d1c5a84b958dfa10142464b338ac2197429e4b319662187c59947d1844a4c6a24bc3bd07b20f743d58049172910866008bfd0bca2fbc2808421083e1f443f5849688432ff4600842117b22ff41ee8b7f077a02b48ec44218a860f542108bee9f8b43a44e34b6996ee11a45b44beb977a11a46454be188c211bc5dc47cf87b62e6226cc50109fa13fc5a78371165913560cf8281026d02b6056852318021f3c26a8bfd0bca3f1486384d917c23fcc8f48beb28ae2f5435c9235033a137c2728b9f08ba2d3291ad0c72469515e0d090d689b313645f950c78a020f0c8639265883e1ff63e687b889b3179428084fd07b21adc20f87cb0fa23e743fe90c709b205f491ad0d717c13f162f28501077a0fa420f87cb1f3a431c5f04fc18a0213fc59492d10b9a3e2638985f4979f146c2bd4a95811e3f2224bc66b09fe125a26ac50117fa2dfc2f283dd083e1f443f584ff09aa2fba3fbc7211f111f3e056854f17ed14fe10b8fc489ab19ac24b40ad815a2f62249c3d91891124604780c0884313fc232866b06a249ec24843998a0213f41cc40ad98022ff41ea853f015a1e7ca2b8350815b1f5c0568459086102b65fe83d51f3a431c292853f015a10841a884930f491086232846b0841124e3fe87eb09fe124c26a8421991631ec91a8c60815b2ff41ea8f9d218e1f3c291853f0a022f845f58b9f08e23edc01f84210f521e943d0874d0e7a1ff43e6841f09aa2fcc25391e916fe516c3fb8bd50302085c13a80ac8fef3edc3d4874d007e2a5405082150fee2f2c9328bce952b3f0454a85991795516e2ee8f990a4616bc54a8bcb03fa516610e8240952b13f427f809904160eeca078a9489ab13f426a47cf8f9e515e2328bee8f9f038c29f842107aa2ff2218c4fd09fe17f421844218a0210843e78350a8ab023c0185453811a00c226ac6b709a951463eb87e6a89f1fac3d8544d8112023c7d150c78a0213f42cb8396873302141cc4433807e116c1a990c709fa13fc0818432a89704340185099868e0d6c84c5207a40e0d52a24c6710b05511e32e916c80ef01dc0ae54458b2e0e72a21c37f07ce4e42095c6b90a8e16da067c0cf0255510620d8ac8a1130734844543f8c6618e46c5543d8cb61c0aa1dc5af1be9496604c92588b0b162c2c2853c9ecf3d9c0f554398cc2122a8bfc2ef22fd50de6a7826d1ba150d688a8258a86750cc4b2898d0c462412a19d34d12c6188447b534d8c3e4d32307c60f0c161c0a586c65d0e06183c2464b0b961a2b0c3108b0aa86315940f44785848a1e123e7c7cf0f4550be30286030e0550b60e4831901420632a15c6a1060550a634984c50d7d509e2c885f4a84b0bfc08c86ab0d4a1102868c0cf21a1309661281c69097076442554238cae195429e54218e2e0b64a0a541f85aa4192a0ec65928370dc481294198382104aa0bc59124dd3ec69298fb124893cae06f85d91e561042a0ac3270679504e2c4858f018d504638586d4a81f0dc48c6540d80520ee2a05c6331935502632c848aa80f0c8c8c951178ad61c0a526c5230a66445a525ca4d14954e5e098812d01b6071c0b59102a22f1a749cb4a4b95b6292c3128a5a9e9f074411b4f2ba0b208da111cf2b1eb612747a7412b8b8e445c0958222a80b13142148f4ca80705040ab540186960d1c1f753ff8c0e11029fec579058a37cc7288dc7066e4fee1098e06a7f3072418c80a124794fde19393f585ae0cf29f9c6f90dde17d2597c5870b1a031a3bcc58b0b0a031a095c7c70ef104965978bf8800b04ac00281248eb70b74394c2d70c8d10ae05c8fc280270d141cd87bf0e52004c215875a880306cc2004d21869234829f8cb5b16c6132c4fd4fbb8a8e3eea119c59f04654bce01c92f2a68f1c542df424d8cbe0932128c6a504a1199634f9346829b19940a6531b8ade4c6a8dfc147237d46463539190a3130c948c4475d839e1d723a5c1030e954fbe72281ef1b5134a61ee83c319ed34862b3853c9a23348467ccd111a5133ce9f78cf907aa0f746794cf999f20f8c74253ef9d2e)) (q (ReplayFast.packedGroup 6 0x322c1e983db18822e442a88f5e8f770e5c21c848d166212ce37b847d12e512360e084fb0e060dc424684b308191b661cb839f2289188e2a892348bab14a429d864089b3267c20e8a52892713ec2498703095a47a2255cc851892116c1eb8bc3008e2e6223fc4fb0e0612b45f9443f8c0e412a21cc397229110c61a58607094e14f4287893e88433124648844d08be32142538c9887330f542f28c4686f702b42a8837b18d60efc62443978dfa455a1bdc3c307aa30da1b9c6f30de2506a167c52d0a620dec59e40ada03613640568c010dd606d427f8397073210c45a9841108720d34167837106e625a455986a308423e8c37985cd16aa10fc5ab861f0c462d645698dad0baa107458784e121ca1b6457b830522b62a5a21fc6f30dfa0b74344442189fe0e5c167837112d20dcc21c834d086202b460084fb0816108483a860b087e2b4c311862525a2407c5ac443f88420e5c06c84ff059e0dc44b48439069a0dd40868135006110860e08431059e3004210839922862ad2167c439069a0e5c60084d9073210c45a9841108422ad405684fb09fe0e248a9840d081e12ac37e85cd03820364812946512d22acc5ac8d8b0c3e189421f92d115a6451c1678a4f0e8e35845744439980213641cc843116a60e5ca338c0109b20e642188b53072e4584260945d0236108455a80ad09fe0d241b8837506e60e0c4b486a312e612fc9278fa302ee05cc4fb85cd006210e45aa804716b243b4a314431872e13fc23f8430887313fc4b481af22123e8c57b86fd1b164d548bc443188620e5c27f8b7288630e5c26c80ad09fe0d3421c839709fe11fa1ccc39709b202b427f8399086211fc1a384ff08732cfc21c895d167910c627f839708420e6460084310f760dfc5b9cb31167d1eee27f838f08ff0dc459f44318a0213fc1c08385231a316464184310fb21eb41b48fdd0aaa43ec6044399884230041cc847f070a47da1cccc01015a13641cb87bb07320d1c2108b7316ee0dfc2069391081e1bf42ea81c101b2037481283970b9a0d1c26c80ad09fe25a46c58b55087e00c420e835d161d2dde647846917812dce3dd834709fe012c08687ab16e6454c1b8837512d200c4351916696e7043402584ff09c2138c09b8b5120da2d64305861f25a20b6c345868906fe2da6379840c96a30dc48ab86fd0819175627f886b138e0dc421c8b3c88ff300405684d9072e1eec21084ff0baa45847da90cb08fe2da42278c8316a22dca5b4c397084213fc6478b7716a30dfca2180eb1662271a3ddc39f0f56012c5f08beb094e17562ea846908ba31ea2eacbb9089e2ed223fcb8d089e2e421ccc347072e136405684ff0a5a14c41b985d5167a1034209839f01aa2c3c3d589c7008a10741c7858716a90e5ea06847f16f60dfc28080ad0842136427f8b29129a253c5a88c05164a300427e86a3283210e429e85950732314c5bb8c6100aa0dac3d787bb072e0f0c64843998a0202b426c8c0108fe2d44592846107322da45cb8b7887331404056842109b213fc594894d129e11fc6028b25180211a423086a3283210e429e859516f60dfc27e839918ca315c5f5805506d6012c3d787ab0f760ef41cb43998a0202b427f84d9180211fc6028b5116f60dfc7da8b9716fa2eac5d783c5073201547ca836a972f140486584e1271e2ce25bdc501015a108426c8b5108fe30145928c01191e2dec634846108d2325c5e08fb521962e5c2708ca101d600d459c90c70b5e3ec2a0cc4bf0376121c1bf91f7991e113c6414c058a0230145924c3d82e600c2602c47f16a214044a7894d09fe2ca426c8421015a300461e8c8f071e113c1bc8377180a320a61ec0ad08fe14044a7894d09fe2ca426c8c01187a10e4a06853d180a0e948fb540d89fe14048568b28987b11fc1bf850109fe49045944c05887610e4253853d076200c40258be117d511fe28084d918022c9423f8b5396a61194230844f188a129c61e4b53988211642358c7b094e322a23fcb530a022d441c484ff1652301423f815896a714045a884ff16521364602843b18022d4c00b938f167219948308136a71f140459284ff1652187c3128b371592301e16d8ffa96a714044a78b510712253427f8b2909b2301421d8c0106f22c940188c07167218945a952c386322a2a603c4ff0a022ca426c8c05087625344a78b5107120de401880470722158c05684390a7a2fbc6888afe980b140460080ad09b22d441c883890ac613fc5948379164a25344a786a328ba12fc0dd817702e612240188659166e188c5a9c13515912d4660080ad084213645a98501129e253427f8b2909f62c9455a838316a23014243848528ba06ec0a38b33097e0ec48a34ab5956a323a602c07d0a022c9427f8b29028630125a8c501129e253434f86a3167216245a84c05980202b421084d916a60e1c27f85011652253c4a6848b28121bc437b86fd16662cdc30f8b3917de2bfc60284a709ca01fc67c8fab0b4d30162808c01166e187c36a8b3897df0e94a304b538a0213fc5948381070a01146478b250f56118464b84e11672050ca048b518c3e2cda59ecd8b081a104c1d581c1287214f2575c1bb03824b0c25f4973837a101c25f44d98a0213f427f897315d62d3c59684d91663121c24281c10dfa104a575c4fd09fe2bac5f784ff09fa44ec5758b531662) (q (ReplayFast.packedGroup 6 0x2bfc1cc8396831705cc28080ad0aa2148c167930316fe27cc1b98b3509fa2cb425384c115161bac0da81af0dce0c642d780a7031632142198c4886e708fc58289c0859f02b42a881730a0213f459686170dd606d40d786e706f62bfc1f783f309c61304270809d13e62ce4961915f0d8505ce0b9837309660b3c0b986f30dde02b424986a722c60e7c3668fa30f7619040e091270cfe056a353c49309fe1a9c4b4896b09660b3c0b986f3015a2c3c38e8b55083a271c06a90fc8e3b1c4c386864089271a9c27f8173015a15440d781b50dd612cc2498b0f246a1b345ac837b167e1c7421044938c2e458c3668b5909261c6c5aa471d8b662a5a36cc399084112ce0b9871d02e613f427f8373169d0b3e0b9871d096613f40b986f10de602b430384ff169e0dc416744b3815a181c0b986f30dde1bc427f87bb073e12cc25d92df03761b643e78489156a2cfc4fb84cf18fe11442268bbd219231123e7c6d902e61bbc37980ad0c0e1eec1cf84b3097606f420984ff06e22c3a36cc50b096705cc05686cd0dde1bcc30387bb073e12cc353871b0db11eee20689731f451b6627f8b5516b22cfc3038b0f24a216b433284be8d4f1c740b946658842324464290c908a22f0a259c173015a181c378904a859f51a42094173815a19940b98607059e0dc4a3542cf815a05cc3038665059e050c5ca42cf89f650ba0b9c665015a05cc2a8854d226905ce33286d9096616fc0b984fb12ba0b3a259c34d06960d2435342cf9b160b3c59e86a30a7a0eac7d184b30e051b662df817328b519962df8173269d11fe169833c88730dc4598440987ba0e5e1eb8c4882e716fc21c8669072e02b427e84ff169e05cc204847f13ee12ac3208551246a2c3c1cf83ee8957181430392de88ff13fc5ac84fb09a21eec27f8b5909fa2d3c37581b5035e2d5423f9457161d11fe5ac8617073e43948b08af70c0e0c44320847f0aa24aca204c39709fe05cc5ac896912d613f45a780ad0c2e1bac27d81b5035e10242a8854d206e2d542498b0f24a20dec20e85ad075a129c4e384ab01aa3e82249c4c1073e138c1f989f7013a11fc182831115ee05e4884844516e511fe8af904c8813130421c8669015a05cc322839709fe2d6427e8b4f0c2e1bac32086050c0e1024587839f21ce138c25f9109156627dc0de8af71d360c445aa904d109e212412687890ee22ba47e98a4e881302b40b984390cd219043038605098213f427f8397169e13ec1de84f924a2493c2048f5f0f56011480889c7083a2d5a204c4fd09fe0e5c5a780ad0c0e181492783ad0c0605cc5ac896912d613ec23f85cd08122d542d684ab1f4105ce27e84ff072e2d3c05684fb0d3e19943e784e509c22c3c249837b02e63e8c20680d512e650bc836801924361eac688417389fe13f45a784e1161e0dec27289f7015a199434f896912d6362c997860715a612fc08f817310a647448648d10892713fc1cb84fd169e02b433287cf09c22c3c27289f7092615442a6936f15a6047c429903716aa48dc36c449389fa13fc1cb8b4f015a10e433486650f9e12bc2708b0f09ca27dc34f8b5310a643248c282ff15ee124c5698309184e0f54617449389fa13fc5a783ab0d3e25a44b580ad0c6e4cbc249853c96a713f427f8397169e0eac05686650f9e138458784e513ee1a7c4b4896b023e2b4c31b932f0a7a124c7af86d916aa161c2fa449389fa13fc5a784fb09264b8c2b585f508262d5406a841d138d214e0568bc307ba0f545be91e1174d1f3e27e84ff169e1a7c36d466589fa13fc5a7869f015a1b4c332839f161e48d42a88f5f0eb7125c3e78c988ccb4ccc303916088730e5c05686170dd613f427d81b5035e1b9c27f85bf169e25ac4b492d1087227dc3328ad3023e1d6c182885316b21a7ca1f86330c721b4c5a993328eb716fc27f8397087227dc3328ad3023e4b4427e8b4f015a13ec3ad8ba5224e2d7427e84ff169e2ba40048c15048a2bdc5bbc17916e71aac17f4b5d8cb6397c0a08609161205e48848fe50812071a3adc31716b218cc31c875b067919961cb85bf25a213fc21c89f7015a18ec5ac84d10cca0b6c19e466589fe02b431d8b590c2e1bac0da86e7060a1b0c42888490eaa1e3c18e8a9715ee50b488789c704722aca21cc5bf072e4b44a1085bf072e4b4421c862385ba0cf221cc3970b7e13fc27d80ad09fa2d3c4b5896925a2199421c8b59060a188c324860509fe16fc1cb92d1015a13ec27e8b4f12d625a43328b5908720c14311864921d64b7c58781a10db22d5e5aa85cd285d1b6627f841d1f89188e05684ff0aa2153436c8fc116aa188c642845b189110e627e84ff169e05bc96880ad09f6181c222906d0c92397c08885230a9a3f045aa84390d560c0c8ca80df2231199634f943f0c7218ec3328b5387563f8438146d9815a13fc2a8854d1f822d543118c49178630bc893819f190a114c64c462389fe16bc54b443989fe2bdc5698ae904b2091460e85e5183d0e5e21c81c1072e188c2df86d88f771734a1784310c811b6627e8b5d0cb24092311c439038202b4334837116ae4094301848d96a61902218c54d0be90e5e21c83970db212343dd84b3081a129c1d586610cb213ec056942f0c4610c45abc5510a9a0e1a311c0ad0c4614a42ea8b53a0c2191a311c34b015a188c59e4ab5815a) (ReplayFast.packedGroup 6 0x1a9c8574b53843a07f25a7c5a1095a0ee22c5c58b28451f6604c85a5041516a63078446802311d42ac83410cd6113c2fe87d9002200341b787b10e421eb4411880d100a16a431347d98bfa15642a384750cd610d43ec87d70e4620c492e4b3d8aa21922598c6071617129c2234a4b84c2292a582c65b283d2bde0b1831103192ba6265923c8c471c5c3114ac78e220cac9a44ab58a4614cc3244ab3834e47840d14aa587da432a4b9c03f244525a6283911a92bb445412f48a19ed22b6a429c70724311fc61158f7a835b010ca2540f5844a496c3ce40ef81de06b407a4791874a4cca3c4c6a120551dd65d08c81180511fe1038209004e1fc20dbc1d9036d0a860f281e30a564bda13bc30b04ed087e38b847e836f0c3c34a81f9043e06cc0db82e5234a0a823b9c20701224e0a10fc30f03f21a5410f87750ee61e243c8917d05411fee169865b0d191fc6295853304ba4dc23f0cb0b269a2b1a0fac57903e91f3e1a38d108f970f6c1ec8d1a8f771bf49f082b88447149c29c88a1128a24e44a18947127a15e430f864104451e4e2ea829089af0f5426b4787842e336a3c1c3d707c638d23adc44d08ca34d21e2cf3f078a3ca238fc71f27963c441e88d2a8e3f3cdc69d83c51e411c768cd8aa50b662d9a375c52b0a46164a373ceb91d7e0ff475d46e38a5e149c2c946e18a6214a42c946d983a63d3a353cfb31db519968b7931b0299180e32d90648baf44a40d144fba7ce386a272c55b0af9135e1a7885d07ae0f4c69f44b38966364c77b845b1e8d12ce6be846708a23bc224bc5990b79124e1a890bb242d123688e91d288770734041871e8867106c5454431870a2fe2215c3e9009202fa14fc3371b9d09de16082450d2a188414f878304ed0a7e3c3878f053d09e613c87928763131c8aa4373898e460c3a7885a86d70c8483b42cf8dc61b842148479094606be3f887e08317175c3814173851a0a240ad40ada03614040b980ad031613fc59481af02860b3c24486030cb21904830912c859f13fc2808173165202b41b581af0706050c30382cf225a4eac0ae42cf89fe14040b98b29015a0dac0d783830d023fea0d7c4ff0a0205cc59483730cb202b421f850102e613fc59483730cb213f459681af209610ec16783b10722012c60381368763055421942cf89fe14040b98b2909fa2cb41b98659209610ec4a6836b06ee062c4a7853d0d460de421582cf070201f401883b1097a10c416d84338e2e1a32218c50102e6253427f8b2906d60ddc0c5894f0a7a2c940d789f309fa2cb40568ac90c92047c5f7885315fd0b3e27f850102e60b3a215c40900fa41121b9c36b09fe14040b98b2906f2062c4a7894d09fa2cb4056837303761024215864700fa04d48dc442b8c0e0e5e301848886e714040b9818b09fa2cb44a7894d09fe2ca41b583770d4602b421584bb06e61384320860320950dce0c581730a0213f4596894f129a13fc594836b06ee1a8c21584bf09760dcc00b8b25035e02b427c86cd072e10c2215c3730a0205cc592818b09fa2cb44a7894d09fe2ca41b583770d4606bc4f980ad0c0e14f421584bd074a2bfc2679235092e3262215c0ad0316181c320850102e613f459684a709c22bfc1cb8391008233e21b9c50102e6062c27e8b2d129e253427f8b2906d60ddc3518379015a10ac1b98390886314040b98aff09fa2cb49c685f50db22cd2215c7ab085612ec1b084be8857181c21d864100621086270916686e7062c0b9850109fa2cb44a7894d09fe2ca41b583770d460de405684fb070201fc4e083730c0e10ec23e86410c8e14f40188bef07622bfc25e841d0d9a1b4c59a914b0e050dce03f836b070213fc280817316522c940c584fd165a253c4a683770d4606bc05684bb097e412c30186410a7a13841d8842115fe02fc1b9440982ee30f21ccc04128a90dae0b9850109fe2ca4056836b0c0645b21cbc4ff0a022ca40a1804b008a05621b5c1730a02062c27f8b29015a050ca04848c835f13fc2808173165206bc2968377072d06be1cc836b0a0205cc27e8b2d035e138c57f8b250316253c4a680ad0d4614f4303924f1e2a0dcc332439982e6140427e8b2d035e13940c580ad0a661904a108648872f14040b980ad09fa2cb40d784e50316190427f8b2906f719648b6437387ba0f545c1436b831605cc28084fd165a06bc27187ab008a02b486484ff059f46e459441af815a05cc28084fd165a13fc594818b035e2534255894f232242b429e41af835e062c8ec81af0a0205cc57f818b0eb506d638e85f4835f05cc28081af07f205cc0da8bfd07de13fc2808b29129a13f4596894f232202cc05d8f81077a13ec16786ab236610ec592836b17e62f642368b9e86d702ec059842b0336036c88c9192859f1404545817d09fa41645f98bd91796084c5ea819b173e11b401f84d70ff621120dac50102e606be91a8afe83172ff4056854d031617945fb418b859e05cc28084fd165a02b42a8818b246a2bfc1d383f9129e253427f8b29166a107c3e58721035e02ec0da92df087600c4027837906d62f720dac6ef0df210c20d7c5010a9a154457f83f925e20e420c5c2cf0a4605cc28084fd165a4c0c5bf81af15fe138c0c541af815a1544204418b815a15442a68523059e05cc9818b7f0a0213f459689f306e62cd40c58b3909c2))))) (q (q (q (ReplayFast.packedGroup 6 0xa3c75d81a287e31054443889711260b5c1f840f38e12033420d85c30af203ca0ccc14909ea066441a882710fe0c9c16b902d122520d68308198904f0b2c27a814911e2130420a88cf110e225c11d889307e3106c2e188750e0e4b044138835111e40b4182831d07e2220a467c2cb28420c9c29c85270c824dfa45bc5390a4e0674320829690e30d1c1a583f31a2225020ccc8f110e2233c0cc8337116d23b615581e8916f22dc16885390a4e247c47683150c46190c48d88f98c42382a45bc2d1116d066629c85270a6a14bc11d8199205a25fc461898511520c5447e48a98b5e38220ccc23b11e2130420a8539005e0c140cc831f04ba23e4486891f122e22dc454890891f305046c390a30dfe08ac0e348cf882a221c11d88930836224c44b912f10e921c60158535119e23e4487887f10f60b4411d906f10e2224c3718321041a4ff443a490f80560d1c00e834b09da3a6c0608d1105a2242a47cc8cf123622541688e9a919f14e401788c710fe188c99b8e5e918f0cac31148a988361c1c2e1890f07e113d60a488a911e213d40be802b003a02f41a3834b118e028c47c48c7882a22f406688cf03920d1c1a5823b118e106c2e1885311f30fcc45d44f5847623c4050817d0056007405e81c9098210541a5834d09ea254c4c580cd11f203c43a08751285a2bdc0b2892f221225da47cc347069610641f9894289eb23c405081c90982105427a88f912ae24d4066841b02c60c343a948f98142072438385af220e358449244f5869a0d2c88488f111f20c7427a82d7205923e605081c9191638ac48288f90e0e16bc18c8ae899170ce42df84f582fa0d1c1a583f309e922a60a48c8b04763ae429c85270a6a14bc461897f11520cdc16e90610dc6260447e85790626381a75cc23b19161c444788415067a13041828321039214e429385350a5e230c4a7892b12fe0284066841b02c61d4a70bc913234625aa697d1a31215322e0be88f1082a00ac00e823b09ce02fc27383470696322c68888ba9917139c1a3834b191634444a14c8b8142137427381c90982322c2d8893d126e0594066841b01e21d043a8818d062641844794c8b91ee24dc20d8d2e91e300ac00e886d11e202f41a3834b11ee0fcc432490fa04e4b0247bc34b0f9d23c60158347003a0d2c2748d3510c9228e190862287e316bc8dd41498292142c436414982920fc2111c9810e1225fa0a4cc850a7200bc29a8347069a08ec6458e9b11e20c7c19383390d5a097411181491146385c1a3834b03360fdc42c91af1281228e45f88a311ee25844878965057e50ea111ce9b064e00ac29a831f041a32141a3834d0446066c70b86e3117e228c47b896127fa258a111c34706960d3411148f199163a6c29c802f004a149c297833d0de21bbc38b864111e208940f491931b0e4dfc12e48f18de2419475c81330a72149c320802f2866096c7b88f69116623c4482830f1c153aee0b6825e9d370cac8374c8b84760cdc19d8ebb05ba009429786e31d3600ac29a8ebd034e06f40b6820d046e322c7b74ebd868e0d240aa838c9d770cdc11d834b068e00740158ebb264606a2111c3f710b2088a75dcc85068e0d2c1a68eb9031e0fdc42c82dd04471b8c1114eb980560d1c00e834b264606aa74dc2d103d10fc6015801d017a0fc2747c87f2346222a715c31319b9383e1a5834d24c1364e20c894e87e30d1c1a5834d07ee216444288bb014233a46728cdf08a60fc26bec39511f13586066841b0b86459269fc88f09a2257a69dc02b003a030269ac0c11a2134c638994269a37137c6424ca186920d349204c99868e0d2464bc6e3070d10562ec83490696037c20a4c91868e0d347a28ef508b23d5236fce050dbe3932647c3ef1281322e29c85270c464fdc3234c8582de45aa641c4cd098625ea1f8c34706960fc41a3834b10b224e2640c5cd081931fe285895e98d331a447b8c7b8266069a635c90f23462562634cc6912ca31ac18a88be98d714e4130852718d219248b5895f21de46bca198ebc98d3098429c852718d2191c36e4c69a35e257a632d28d202e044c7d6414985a6196c15b82b5038605249da870298c30c9c0d34c5985aa44f262bc4d113e1314e98092fe9893006400b819902f5311e6238d5f04d63522623c26904ea3782622d31705e240c2620c2d1214530f67dc81a4986f3b9479c84711b05309ea1b8e1c983f4e2c9a84c1d8c0e192260ac2ad266130263778614980f1c2c3464c05894e13ca353c4110d4d30066008e1b077e38aa600c3d50786383a5fec3c91d1d2fde70a8e3908b6355a5f9c70b0c912dee0a38b7a97df181c2234beb8122024c2d34be18dfa1bcc34643af81b20eba5eed3bd1c36150470c4bd98c6618e429e4bd59c8a19b472447fb8e2e1fea5e5d39702b52f0e06b8097038d2f063889248977b35fc2308d7a8eb71d6c69884591a792ee61058207176b168c17f4baf81320fca5d5c56b0cb20df25d3c3d7007a0d525d2c1d300be0d240209452973f356c5ccc2691bb92e5e95a828e972b10645224b91807e0d525c6c0d501a20eda21ec34906ee051c244843d0a792e0e2a2855b02512dfe6f9866b1bed07fe170922d03fd0ebe1d78fa296fb17349ca4b7b8cb212225bcc56516b92dce27683f896cf10748e14b5d82824c9a5abc30b048a45cc8d291688d4f) (ReplayFast.packedGroup 6 0x25044bf8223066214340dc897509fa1a643e384d510da1bb420e88290bd616c429744f5928213d44a78223112a25d4198850d0f8e3cd44af48958b8625fa286c50d130122260ce83f28c9b361422c8d748a1b1444286913b1319143629c85270d5e19041a689630a1a0d1c4a28c97130d143628683bd09ce22544c688cb0632052447283350a1a139c4c684db12f21a4c27e8959077a225426089871112258c1a488cb0b5e45ec42888490f36201c869864d22da25ba286d4010a1a14e429386411931343e1a5834d237932664a2898712c60d1c1a6898d099a16b47a58efb08b23d72574c539005e14d41908feb15d241ba413c349069a193c4134c7f863e242241ac34b069a201c8e0869310692bde19b93ea92cf0fc46c947c786920d3432786511c2d10063e3879b082e0e5420090dc92b31c1c382898692ab13fc27e896692a70ef426e48278ca2209a497c349069a193c3288e8e90d31bbc19e41b9994206e223bc23f10d906e60dc8955235e21a44c2892f08ee25fa497c8f512a921a60dc8955235e257c4a9888f15ee00bc1a3801d069a383c4ba8429098e3bbc4ac8465026e18ec7a64477837225548d784d512be254c57b802f003a0d2c1a68d3f10d21c1c4ac813705b611dc4ba916b096e06ec2ae8173125e11347624477837225548d7886512a6223c57b8349069a10a49b384771e1125560dc850b12a92da699b906e95ef06e4285896a92b306e41a3834d12d9254e0dc8953235e25644b5496d9ec635ec2288eee92b306e48d78c8518fe25d421481b9069a38ec1a3834d2109254e0dc895312b231fc0dc85390a4e0d1c1a6848f1ef22604286864092b306e464285390a4e0d34099864718fe123c4c089790a1a2634a19940492a706e429c8527068e0d344ac896b0a1a43bc28889710c82345a48bc44b1aed06e64a98ca1122e06e457b802b003a241405e81a10c45255657b891692a714449a38c988ecf18043b3490b834623ce0dd815a9187414c23a81050c02514421a48938b821032259c499079749ec1a941b989660f2c0dc4869860a188a432c33510a7052446f483592ea1f06884892a89ab170c2e2894f082a237a0dcc835128212cc41a83cb10d212cc41a83cb127244ec25988350a220f2c4a384d504862414432894311661c1c0dc893d0d2613fc260848f09ee1f044798e5f0c46242c1828653215241320dcc85309fe0d2c1a691091a36248c49c88850662058c34a848f0392251472f81b91215214e06680cb11250f2e1a38349069a0f2c429895307a225b468a43cb86920d344618955079634cc23a8d1e92db11d46874953868e0d241a5834d12a5214e1f183c910a5230e1a38349069a3bc423a8ed890d30cd40a488d690a70d241a5834d1a3a11d469147c191ee2512259cca112b225ac3e0888b0a22437c4b884e912760d1c1a6896d0b5a12cc77f813311851f064b58349069614444b6890510d220d449d87c112962da42df47c18836072405185c3019a214c07889710e7e06643e08967072a43c2482c3470692241268bc96d1276325e2d68efe9917223c276894095ef257c247898091eb0d1c1a488f491e70d1c1a68d630c4a04cc4794895912a13a44a2495586920d2c1a68f1d08ea3c0226ac95509aa19a44bbc3470692144464b495589aa2554247895e92ab328448bd01b12d5135665084d5122e188c4b7491792aa135429c802f205a25dc130891715d30b4412d49778c460b5c56d495589aa188c4c049539dba11d476b492f868e0d241a68ead08ea3aaa482c07f0711135626a8347069623dc482491b847e4d4248bc349069a375c23a8dd289ab14e4293834d122e113423384d50da6192414682831ad1135648b8465089a00bc1a3801d069a3de426a8e76922f00bc1a3801d069a245c7bc84d5068e0d34738844f1ce5245e29c8527068e0d343698649051a0a0c6b384511ce1243e0df8702921b196c15a4767820a0b84124876720851ede1fe8ba70f6e4912484c16d05f524161f989389203066465084e71ee521d600e83bd10e923c68ce88f11dbe0f4468b48c38a72149c32448bda03613ca297c5390a4e14d429783490696389c7108e2f07fa22f420686f30b7e230a478c3c911e123d62c8838691e30f8c69248cf8b2e0f242dc48b783e236a2459c5c50b86224e46b8415126d22262e285c312aa10544724883868e0d2c1a68edf08b23c6243fcfcf06ad21ee2a482150b723efc41f455d8dee1bbc34441dd8aba0772438c6f70dad209e48f91a312e11f3e2708e0e89eb0d241a5939089bf0d2c1a6945e89bb0d1c1a593651a210fc61a4834b1901066626e8e0e829308e420a814911e213d40cc83f10476209c3e788f51202106c26f882d120223d42e1802b003a22cc960890509d621c226fc41b019a1f1c87888fd09d2137c6be88f290e313b406088708f9f14e4293802b068e00741a5887b09d213ac32480c10f9e34444a18947127216bc3128e548f9f0d2c3e788ba90f70a642938539005e096c438819d034234ec2768649188e3da416e94331c1521d601580c0906b0d1c1a583f2904f14e414c802f07e2096c015801d017a209c447887b0a7200bc2938347003a0d342738897111204dc32486252762309a413c3470696344444243f184760a6483088f109820fc419394210a7200bc16b8133116e)) (q (ReplayFast.packedGroup 6 0x8844bb8913069a0d2c012892b221225d428687c710ca1c140cc8501005e06e40a488df0b8e20243f288ca844325dc1a4834d234600bc286861f005614e42938641004a0d2c495896b22124d2c4ba401d803a00941a5834d1246442449e41b1885211e40d890c0833325dc017802b0a72149c3208025068e0d2c1a6819904423bac798845308b63cf432682cf124a442411e42cf83320d1c1a4834b069a103c20681bd0df212fc11ec88909e508864bb802f05ca14320ccc01d1281059e30e8619212d00ae015802f92ee257a015c977005e00ac012834b069a0882017c1990a72149c32081b9005e0c8c2298c90805f14e42938641037211ac648402b833200ac29c85270c820d241a5834d005e059c11e850f0de6103416783fd1e16114c78742cf803a500449b423d803a00bc1a3834b191d059e01780250a1a187c11e8934805f14340b3802f09d20b3c172c61f13090b3e29c85270c820d3416781b91e910b3e0b3802f09d2066401585390a4e190422d8325059e10a41724325868e0d241a583fd11123602017c5390a4e190400e850d128e24f430f8323085200ba191c1b9069a3d220b3c01d004a0d2c1a6816685cb0e541a4834b069a51ac4b542cf803a24f42748974847b05b4a19832318f506660dc8347069a066477642218f8213ca0ccc5390a4e19040cc81b9068e3be20ccc0250a1a0d2c1a6861f126a44244bd842909b9059e2719109124500ae0dc88830a72149c32081b906963c8a00ec1670a22007401581990a72149c3208221077a0094286834706960d34495910909de2614172861f077e3bf2015c16704420fc41de802506960d3419282cf125644242789123076200ac29a823d04150c960b3871906490e56650894a864b059c1f88e0f003a25d44a78d0f11290b961a3834b069a3b8478d84591e4d0886110834b1c4908860b3851104410b3e16788f709d60ef49b242cf8e32059a110c02506960d343e0816707e225d41ca894e82cf23dc43a80f906920d1c0b34199877a11dc26682cf112d059e371838a803b00744b28025124e254c0b6832518d213ac4af401d869a0d2c01289272212256c27a83bd0a1a00ac1a3801d0e0a059c0cc823f1a6906664b084c90d2613f41a4834b0292236c19a85c5101210048928949083a4e44433402585ca00920b3c5b3117d00be650893a804b00940b38897005e08844a3402f82ce0d241a6802f234625c427f8025112e0664286882712ca0cc41a582cf094a25ec42d89850f3614444c58709082a20244498956894b059c01288971a362612167c4c1190a320a017c02502ce225c4b289851a360b3c4a38c8302ce009444b89851a3625ec286833112ca066448f802f12ae0b3c4a38827082a14444c5441586621c2426a42cf82ce009444b8221a1de2612017c4fd104e06e41a4834b069a10541f888e9131600bc38488090fca17aca35897083330d2c1a686910d32493c4bd402582ce0b940128984805f171c2e2895707e2262a012c50d02ce06641728965094a058c0be82df005e00ac28184df04421c244c5814907e21c6426d817b12f613740dc802500560b3c09c891a89bf0d2c1a686910d3225ec26d84b684431434198816703320b944b284a5104e0d241a5834d09be255c20a83f1259a23a44c5946b12aa25ec2e2822112e1137e286816703320b944b284a5104e14bc4c5871909b625ec26f814911d1137e28083310b8e20243cd84de8a5f1404286833102ce06641728965094a209c2e188090f36500426d897b09bf216c26ecca112e112961a5834d0982131c4bd8985096e1bbc28742e585ca406c4af42e58a72149c0b386410a1a187c0dc8e488333059c17286950332251a172c16705ca11de23b84d3099e259223bc94709a224e2172c1670a1a06644a389390e0a0c4430f86c310921e3c0a488d7221e22ea0ccc17d12a5059e0cc816709be0d347be87cf0056007403f80c521d906660b3834d1efa066444781670f9e066417289408763364c43642e585ca00ac0b387cf003a0d347be80bf0332143429c802f0a4e4184323813710da418466988fc85cb059c0cc895e8447193c110c80b10b5059e111870f0a1e088c86f910b08ee059c34c83b1094a250c44283f1126e052446b88bb061a07e411082e4894b088c88590df09b90ec626082232216437c23b850d06920d2c38483b109ea12942e085c3081a252227ac50d06920d3429744a592721a6427e833100560d1c00e83490696202440384a50f3620944a49105082a4e4446d8867017e1ffc5b343b18a1a1c2426082232216437c23b869909fa0cc41a4834b069a0ec4442892f09ea2024252879b110e216ca35888a89eb0d241a585c10b86103444343b18446442c86f84770a1a0d1c1a593651a22442c34c84fd06620ec43848349069a22cc404864f0ca234bc49d43b18f3624041d844d58b86129223bc22300560d1c00e834b21be442c49e80c51a21088e4ba84d5044625044af84c30292237c1f8894f0f86259c23b44d584460d2c1a383ef09da0fcc015801d047e02f2111c97f09ea25d411183310a1a0d241a684fd0d321f1c4af84d510121e6c4728913234625ac214882891cb13f411184d50a1a1f1c40487e512be06e4465c5eb112b32844b5482987620ef464594008bd710a49a0452f8c9e194463544f589ea) (ReplayFast.packedGroup 6 0x44ec18588c089ff5164167430b861607540e9829d20e20b3c0fc892889d314d445a430b83aa074c14e90710b66418427442fd83a6372214ec1d503a60a7444c830b05fa1bbc29c430b853a0b3c30c889903b207540e888b909fe0c2c45882451cb50a7630c861d059e074414e85af1c1214bc0ec8dae853b0a7430c82cf03a2074c456893303b20cd60fc8d98853b186430e82cf03a20a7445681d91b3e0b3c30c8527047e187414e88ad03b2074c0e893df01f2188c2f586e1278a084c9d1429d83aa074c17e869118fe05e414c82cf0b8a074438385af053a171c6d7429d859e0cd40ea81d1185e397473781d9053a22944378807099621248bd46198c3a07540e9861918fe193443e891d116a0c6445446198c3a14d448e88b50c3222a230ec527047e0b3c0e988ab1312231430e81d9122a193449681f9061e36da326c1d503a2074c17e82fb0dee4cd230ec1d503a2074c30e892d18fe224418c8d9e8c3b0b3c0e881d303f20c3c72b453583aa074462045278a6a149a30cc91d061e241a2f5c1d11951171e167852f0632076443e45b383a636da2c2c2cf03a2241c0ec8d9e89ff188c27f4539859e14ec29481d1119a188c27f833d1192190c45882d10c4222d40ec8db08a6b0b3c10e8511048114be0ea81d311320c64187889f18fe21ba293c9830a4e23040ea81d306320c3c4948c7f1119149e460802903a6006c29380bd27d5149e16781d503a631fc494850f83f236da286d3ef1bdd14060f68da889ff075416b90610f2513a627484ff11720c4c44044ff860e0c2443944e9916223bc186887886170c2c45888ef061e240a185c4e906160c5445c44e9919a0c1c49944df9aba09946ef44a583a608446df42cf859e406c45342cf859e08ec25244d58e1a17d2252c2cf09be13a425284ff09aa140428686230dc1143616b82dd05a214342bc8e328a1b14ec0ea85290a6e14c448c935f15b624c41838e6c8a0314ec0ea8529005214dc0e8853103a6006c7ba8623214641bc2c98deb0a024d7c56d93d509d602f2280c2c30af222d448e8907061e3b0227fc4df09d2129419b84fe894b406c435901b059e129420d894c89ff406c460901b0052074c00d93d5017a066c19388fb03aa13d66ea8deb04ca354a274d01b12f9137e11c82ce89bb074c01544d583aa074c17d82fd037a1be436c44c9a64a3292252c0df0bb21b620d7c1af10b50b3e0ea81d1059e310446942cf8992129416788d50052074400d84d505ba137c468906109d6239c43b88af0d2a058c27f91ad0a02217c05e80a109d21d5442884f511c2226c26e829b19a9140626f88d120c2239c26a82dd115e074411f889b11c216bc03f93d289ff0b3c46a84d505ba137c46884eb10ee058c83088e70d2a22bc26484a50f2e1e3c3aa884909d2217c11f88e109eb1c1c2d786c089d350b426091af11b9137e26a82dd059e13a446a44d589aa137c44d44eb83aa04cc193828e89bf238c16184dd11c21b842bc8df289bb0b3c46a802900361c6c11f833d115e217c26e88d1064e21dc05e80a119b5137612284de89ab132416788d503aa0b5c26a88d089930b3c46a84dd0992234226ec2d7060a0b3c46a81d509ba2344148906111ce0c4443b94210ba9137616788d506120c2c43b8e9b11cd12960ea8617094a0c1426e8f690522234226ec4dd05ae234226ec4a5059e2354264c307115d129626488d1094a239c31088e309ba132446884a511ce188447182cf11aa07540e8890d11a613a6122889b09bf075415f8dcc89bb0b3c46a81d505a6234c26ac245053d129625288771d360cac26488d1059e23540ea8dcf048a0b4446944c9894a21dc30b81d5064e0b5c14844a58992238c25288e7059e23540ea81d120c2234426a90a311a60b041228dcc89ab1294473906111a20b3c46a82d111a609140ea829e89931294473861703aa132446884d504da09cc16e8dcc89ab185c25288e7099223440be82cf11aa075401681d1003604dc58288d3048a3522264c1d505b20ca414844a5894a4d1c46e44a591c6187c46c42cf83aa074c167831d05fa1bbc9fa42cf83aa074c63f88770a7614a446882cf20e20bf447386ef062e0cf425286491c151296468862105ba238a167c32111ce23440ea81d318fe21dc29d802d0a52006c46c8649026e047c312833703aa35ac0e88d652146234c14d8d6e82f305e416744798ba608da23bc2dd05ae191220ac01d0262440c8d880af01f51006165941487ff00743bc903887e31bc418e833c876317649c64395865640aa003c5ff000e18b21a6c03f0a961dfa1a5c2ff05f6168c8a74349833a023c3f74347a14e2922192c03f020648ac1ab4323803a1a94354858485cb131c2688b5e859f07540e986ab060508f66f38de907fa37aa110c71323e106e614186488293194c2f5401d920a052447a801c82930524120402ba79a3302012c31f0679007600e8025029200aa012c977004a24aa0ccc2d1005f1c44190833c80574184574401d803a25dc4c2401d92ee0074017850d0c3e1c140cc8501005614e42938641004a0d241a5834d125621943e3910912ea50a47838849106a0ffc78b401d86960d1c0dc84c1005e13141f7801c837306e44bb802f0a1a187c38281990a0200941a5834d125621943e3910912ea1a4c3618849106a171c42941b98d62))) (q (q (ReplayFast.packedGroup 6 0x49dc638488d910613040df81a724ee0f048da86f50a0622346168895111e2a3c5a683150d76224c56648958dea140c2828a9b16be0c5435d8ad7112732241459414911f140c28484c516722a8c4e8841b16c6223c62f83fd18a20f0426087010dea17d41bf83ee911f4a446078213190d223628185070a0a14244468b2d16de2ca2446c883037e13041e091b5111206a405985030a0a22345a289c5093a18f4448888f0d6e1aec61848918a0606fc2608a8f034e1bd461486bb061e0c546378af5159a0a2c012488d9112140c28284c5089611544e4841b16b6223c44683fd0782130438086f50bea0fbc1bf8c54911f130438085050a120eec6989227177d223661486bd18d9222628185070a0a2d645af84291699220e26086fb0dea1b6a1e0c4c10df61bd41e086d511050f06282850727fe140c28283c1162a2a14444888b9702221c9488bff042a2f32444c5030a0a0f0458a85091ffe221e5f1849d17d92216631849d18f91dd6283850524ee49fc9ff877491070f042818505162a2c742628b06909f005490e47e38bfa17fc1f0cc3f24fe305a1e0c3e107820f641e68c5c878331b41e08c7687c314142848fff25060f8462583e517090f861ef83e117351e6e16a865b160a1a342b290fb1eed06c6428879b109e1f8c0d843f185960fc4434824a910302549f2463d88362d2231ac63d0c6a0bf2422d185160a0022392c54b08d60f7c35b87251089207612f825b050620da13dc25f04b609ec41b4147903a051c243487d87d64c2243ccdb3042a377a43bc2151ca913fe27f88758a22006c453487389d20562437c54d0c91018e033806290db163c2c482fc90d7132c9fc486781463fda432c3b90b421b6a431c25d1ed121860eb8a9d0aca049213cc27922e5217e705826d1b9d214e06e8030859b0b3489e48498376068c41ac0af016a13a2414c6d30c0e4cac83b48278836267a40ec48522de197412d480b8002003409347618d3e1b5a2c1c6fd0de61a1a20ac12d0829160605880fa83bb1d840ee45138b06144c2c04807806e01d22b3c567222d06be0d78148803b00745e547ff803a2f622c5c01d0b1506b600e81ac873300741cc46a3803a1a8a3f7c01d1665102600e84088baf00742eb47cf803a3ff23e3c01d22511f0600e94128f6f0074a114797803a50fa3c9c01d165d1dfe00e8f508ef3007493e4755803a4ea2382c01d22950b8e00e82e28dc700749ba46d9803a362a361c01d23611b0600e91028c9b00747f74619803a41522e3c01d228d16ce00e90a48a7b00748044537803a407a29ac01d1fc1031e00e80c68a5f00747c64145803a0512274c01d1efd137600e8f808063007401842fd803a14f20fccd13103a2eb200dc01b053a0ce42df88c082f32f84698401b853a0cdc16784dd03b20bf416781d109d207e400d817901f24f4c297829d063a0ca449685af126514be11f801a89d30b3c26e81d903a2074c6cc44dd83aa0744851801b02f2074c26e8d9900fe171a26ec29d059e07e418e8906803705e4167829d0052074c00d831d09d214d405e84dd03b2218c483887d03f2028466b44dd8052006c0bc84e9017a0bf60e881d30ba105e6167821d03aa00a40e881d300361864851852f048205e40ec82fd18fe02f4360886110f2028466a4179859e074c4758179120e07e46da8537058a164448c4179859e218c065829d03aa00a40e9801b02f231fc1908911017a21f448e84dd039202840b284cb00da43d4a16452f83aa074430c90a3059e193403f93d30a5e07e4360823f0b651b0616781d103b20afc6ce45b3853a241c48a83210b65193630c823f0c99174666a85d11b5d193647f81d503a2428c47581d300fe4f4c81e82fd0b5e50ac481461d8a923f7a30cc33705390bf616781d903a2074c6ce8d99057e0bf2297c1d103a6171c6cc44dd83a24f4c0e984dd0a5e07b42f5ccd50ba308546cc45c783a636d40f68fa48b6716bc48e4585a74632aa29bc1d103a636640f78dc68a5f074c9eb450f99d6371c10a8e5089d715243db44e985ae13aa252c2d1280501de09f80768857023c21543af8caa502a19ac5d1075d02b60568be681b7007410e82cf01b50c2e234937c85fb0b3c47781f911610a7616781d305fa0a7428784e8853b07540e9829d20e2227c17e85350b090bf600e833506160bf405c84e9053a129486f81d503a641c4167853b0a5200a429b81d10a6208fc38889291f923fd40fc8307164623ec6d686230a4e1b84957852f274616cc2f542fd89d20b3c185829d21be07540e99071125207e417e45b3853a1c44274830b03aa074c83882cf125a22ac18381d911fe100448a44a5894a07540e9829d20e222e42d982e11ba916ce0e98dbe894b0b3c0e9913309490bf60e98ee305f9129619a830b0b6602e425245b38b6607540e9829d20e244fc49045b383aa074c14e907109d216cc16781d3226624b22d9c23f066913a618584e9053912960e984a5225633c229cc3bd035606a47b6885921921b72297d3e9127d149e06a8fa289d3437c4604335853a0c2c27f870d0a4e0cd444c830727ee227219ac30b053a13fc3868527059e07440e984e903b20cd416781d903aa07449fb88b1048a366a274c4e9060e4fdc29a88ea8a4f0a740ea81d320e20b3c0e885351172227c48381d91b32084c6d7430b853a) (ReplayFast.packedGroup 6 0x221e283850917262e6c5c48b8b171e4b245c341c383860af444346fb8a922ffa2bbc1a517ea1414284929e83872fc40e18b6c8493180412441c397a615dc45481a517ea1bec0e186f50a0614140ac8133050e0a2c92f48a9838a2b6c45481c50a06141c458c48f15a522a60e28503159922961c485630b25223629285928aef19a444686810aed22666468899189a2f1c2269277191122666468465089e48545d44577838a06945fa8c030aee484c5d0927717da113c9d98bdb252e2292446c1c30dea1bfc34290db1119225e2a58896837f06fc0d181a517ea1bec37a85030a0a497a43fc52d0c8d1e6e19f83411869071644c81c48eeb17945ff41c58f3622a44598bf1038a2f44458888d0eea2fb40928bf910fe1144281850725422dd243fcbff0a822fb45f88451168e2f6c43f803f06ae4a643d085210e464b845f486690bca15ea43fcbed17be2ffc5ed888b0a9200fc43f48b3916222a43cd9213111922c6454879b038a1a042a692e117a122a660188a917ad22be02e926a915322bc2fe879b04ea2e844588bdb0a9611644548bf917e205543358b6d25e62ffc3d286b9250122a645788b117b609d45d081c517a21e6c5f888b50f3e1c844598bc90aca0a8c83d88a8916b1e6c979908291672fc445788a90706222c5ef48a996da22bc4588bdb0072116413a8ba1038a2f44085877504c206945fa85030a0e47445c08bf125e61ea439a88a911362cfa458c27517421e6c0d28bf5252e2e040aa8bf10006113c45248af8eea2fb2455d27f1841224e013820c8f371e6c5e941c58f360984455826b04d2300c5e9888d0a9a06945fa9275038a2e845f68bf102aa2db44498b1106c62fa41c4928b154a2f8c5c089bd1149224e12186ff0386075c15d868117fe153432385330a5a1bec0df830505fe3fe4449823b04122f3410982e114be0764538488d834a2fd493a85030a0a2fe45d08003024a2fb45c08bf123c206745ed84f1089a05541de8b6d111a401a456c4510fb522ae44c8bd69153014c03880eb17d122965b68b81034a2fd40e2850923d60f9c1bf8be901f62f8c5ef80eb137522663cd833717a5224e281850710c30d1c52a479b91260af40e186ff0f36075c15c88a88f37224c15e81c3024a15340ad8893057a06945fa86fb03861bd40df86ff113225449b682b7057218248c292a310c20bf43cd82030601226e5f684751621224e45281a517ea300c1388bd7033e224c08582bd04c2070c44d489391262f42454c89902b5229660182731741227e0218136913b513c829489b826e010c0ae4899834a2fd4004895117a2098c5eb489784da42e244acbed24162e82003c29b000d224e1338c029123158c1be47db88ea222c3ed91ca911f14ac87d488b88ea3f72442cbc917fe2f7c5ed8b8117da2fc442a8475186515de2fe85ff07830f045f6447b8b2e16645f1929117990f0693f8bd08513151401f835884a325cc7db41a5834a2fe41e08251051211ec3388bd288f7222c0d28289024a070c5fc81c5037e30940f7888e85130a241e08251111606945fc888508f649d4260888f0aee2f6c5f6815517420c9419b92ba8783069423d866917f22d1c44283c1077a2f6c2a283510f421c8c2bd8bff0bca2fa2144c1a5111604945fc888d111d094623d92a8834b1bec12886f509821b6c14481a5110f070c0ae42899116153434088870512191a0d2c4c1078222140d283f907de023c9784887910a0f042608890910b070c442888702b1223e23d85031491221e445847b24ea140c2838bed16ea4a845f8463d8c7a2c92442c88b0aa209440d283c109821bec37a86ff0a0a14240258885070a055434686db051a04dc32380270a660eec97883f4910b222c93a88850a1214140d2804b038605741458137004e154444786470a660eec443488f88f6222c281868117f20494524888d83e22db2442d2ab08f7222c12881a509821bec37a847b0db6223c22b844b112622141bf8385038614142848bbb18aa0a34446802702ba1a04639912d07fa14cc1dd8c62910b222c449888f0896115c93a83c10a0614145fc800324f2324c5c983e918e622149654893911e114c5ed48918a660fe480e83ee911f4a94445488d870a070c025813705160572445c25109821bec37a86d484a3069444582512525222e281850505ca222c26289fe9117141428182e513f111ee23d84c70a0614142848b2c88f7140c28489f288031f9423d4251834a140c4fa85030a0a2ec20d2c1a511222ffc60186b704a10696447888d098206fc20081a524ea222c22b846d18be3f3461f488b91160946128850306562d32445c4c1037e10040d2888f11161abc55a92b6911f224c1c9888b09821bec37a85030a0a2b345a2849d111e1dd46448bb70daa1adc5a64893911a115c9528891a53a2232447c39324ea221a417c0cd0b8616bc417488d88022e82445c32704a1222603d8030910717dc2fe85ff20f2306a200c503110609440cd92770a0a2d144458400910749dc840440184a20cac20092a7098a140c55144018a062a3a128c88d111e10041288c2a8803140c2838505152e2a6c2148a8e84a3220c4478889098206fc0d386fb0a060c541878251093a13144488acd15ea4a44a0342518df61bd428181bf0a0a2b5c57c8401282a094432582fe911f223426081bf034e)) (q (ReplayFast.packedGroup 6 0x233616e88cb8e2e1a22464ce310306338a462cce11c4608546dd48c19b8a33a410a8e4c915705d40b88030817f011c0a7857f115602fc45fc18f076920ee0ec82c3107522ee0a08166917320dc9ce48b5825e04d406d485f90be35321f8c31d07e122ce84983f2915713fc2bf80470d8202fa454c0db046d226e11287d880cb0194030816686d3045c309924280f3150c7c2405b80b601e402c83689133105c54548958a964312443c509110b063c0b348838916502487144539106114c6c6846b1aed114e22984551afd220e6c48d96910302540b3484d8cb64cfa3f1c65b2332188a3cdc16d063e068a3bac6590d19018e1908ac08007000c03145678006159a3b9c00311010ffe00183fe8eb3000ca1a470380062f0a380c003183d1bfe0018c3c8b53000c2d4401d8006007237dc00318291bd600187728d1f000c4ae418b8006062a326c00324d9183e0018b0c8b8f000c969457f80064e2a2bbc0030c1d14de001942e8a5f000c7b3451f800650f2284c00325cd141e0018fb88a0b000c96a450380064b8a275c003222911ee00191948863000c32643e18006467a1ebc0030b8d0f060018758876b000c828436980063f0a1b2c00310990d4e0018a9c867f000c7f3432d80064062123c0030a6d071e0018fae838b000c7f441c380063ea20dfc0030a5d041e0018106834b000c38141678006071a092d2dd02b500463db86888007070c008834f17d2059c092809d007a000c1c18bff17422f7c93b84eb034a408c5f188850f3e4a4487f8f9916a62f32092c125034b059c00892bd089a2fc2092cb8100221bec2bb816717d200440d28bf917422d1c93b812517c60d443cf8721037e2c441fe836911362fc20dfc011034a2fe40b3812506a21e843918b471742070c5f8857f16d506960e183830aee2fa400881a500ba04945ef8be306a20ff43cf8f9d23f603d45e641a583860e0c5e48bdf0aee2fa4008812517c60d447e7842e82cf0714008803f02ce040c22d8247037e0692123c01117d2091c1ea83bf18d9091e0e28011007e059c081845b034b488c1a94167865a070c0b38383002200fc5f4834f038a0d9419f854920461e7c7ce83b5048e49d46288c5f07fa165c1cd800f034a32348194247876a004401f8be9067e408c3cf832d06ca31bc644824711550ed6008803f17d20cfc81187a310361ea439e879f1f3215241968365072615dc9528c13173a020c7e3821503fa177434780aa867f0cb41e08ca2848f04045f4832d0386059c1c18c5b07fa0714390877b1f3a10bc19f8c0b076a091a1e0d275190d0cfe28e851b067d0ed614c874686cb2fa400883d5077e06fc651927518bd0cb6008889706590cfe1cd800b06d90cb61e080110a960cb20b3c011007e2fe40928ba30f46206c0b392910aee00442a28be9179a2e045ff85e51f8d0cb60e293c282cf2f8c008803f17f204945d187a310361e8439187a90e9a15145a3811b069e0cfc0e283650af60cb458881cb17fe11ec2da816717e2300c646927511290d965f4877517f10cb65f48011007e2fe40928ba30f521d343cf8721168e071484383fd10160db20dfc01117d20f5c1ea85771735069664a927518f904965f4801107aa2ffa02bc6092499004e8cb8b1a80232fc409281c3070a015c008844f00261bd437f8bf90d0a19ac954401180ae06fc09281a517ea00441f381c30702004c38086f50a0e142462d8ca318de11d41fe838517f217d42f28b2a80af06fc09281a517ea00441f381c30702004c1968c5b18de32241fe927700ae421c5e3432d824a004c0e186f50dfe2fb493b838517f22e84342866b08d24aa20dfc125034a2fd400883e7002631e463b8c5d18e6151c2cb832d037e31c2196c013024a31e40e18381189e11d42278431002631e437a85070dfe15cc3358685168506fe0e18381189e0d040e2927724fe2ecc4418c1918e60e140e78bf9168e147c8f14011824a070c1c080130dea141c37f838517f21a141b283b518f2313c63b81bf18e219ac2a1847500222c4a0dfc12503860e1437a80130dfe1a140e28bf906ca0ed463c866b15b606945fa85030a0a49dc94b84ef09e20cb40df43b586ca04940e183850dea004c37f868517f2140c28483b50bca328c33593c716350ed61b2812503860e1437a80130dfe1a1438085f517f20e04281850916c219ac62d8ca3160231bc7e683b521c211d46444365824a070c1c28bf9168e1c0437a85f50702004c282850918ce325462a8c7d192631cc1a085fd0bca2c0463192911f9a0ecc6088b930b2a08541b24125824a310a1b3c1a125e10d965e2881724ad04960098899189a1bd428186ff024a4ab45fc41259876070c1c181250026226462686f50dfe308c344866f255104960098c4d186a226402b83fd1872312c2a38577170a4a4460680830b3207340e185030a0e05545d4803b167e30d43cd8013189a1f8c23a836506ce41241f040578a061424592401397b606945fa9275038614241c0804523c215444e58361077a0e145fc812524f22d1c0e58887000600ec45988a918aa324c6318c7300ae165c2a085e5010a0ff40098b269167070c03692b118be31c464387af885e0ff44df87ae9153070c1c08bdf038606945fa838524ea0e048f080450aa20d845fc9279110e000c01d8125038a222c3da874d23f9) (q (ReplayFast.packedGroup 6 0x43fc4c6405b803e016a0d8c4c503610c9622d832490f70f8c43d45d7853a175a241c56b09052076304881c90930a74424458181a216021a6c47106992f9e3088be6982f1824963434987d60d22253c4a707ce148c1dc80270a4a111a60ac56d0349124e2a5849290f7166443d4c1382e25092608c34321110dce1848372981f07cca244705853a1c12606ce6b1e1a398c79980871e3d2ff626689fe977b133c4fa43bf877e0f545fe43bf9d220efc74b497d88be25f249acc0d126a2ef2606cef51df211bc6bc4b439b862d0c7174989847e13fc4c4477381221dca4bec46512f9237646e8dea96cf2d9c1f94c0b84d6376a0a2c2b726da0512601c29d0d82068a4e5c9cb03a20aca4a5c45712963bca5ffc52b003e3dea521d075097d16de7df85b6948319742424a37a4a644747e546c3853a1b0a343c7130d0d28be5118a43145e28dc13b8a4097f304bc0ad4ab98286183a267c4cf09a62d3255bca3314ae28ac52a827714712abe96b8e02955b2ae45568ab7155609dc5574bf58a66168c57481a489bb137424449898b6626224a4d09d129242ac2294bf186f6050c1c1815c97db19646034945928a06925f4c5cf27b52f9e175825897c701947bd4bdf8d72332a5edc1d914c92f6629b912c97af18cc31c85b30be92f4e38693f30db522de65d88b71c892f4665881ed1b3d2f366f18d9f03de381a4bcc6f712f12a5e5478aa1091e2a5a5e5c135025e00c25e4c59102f12f1e45d931521452f169dc85f49533403c66249558a421eaa1ffc35303c90ebe32d83ff19360ebc36486390b66255233dca9915210c8e38985f10cf60c8a5e1c38f177f019c0ac4bbb898a2a6a1bbc37706f224ca5dbcce9042237125d9c1bb013605125d8d44d13092ea622293be96e3399c7678d0c82eb05dc0ba86ac8ca715145b8857a836f2cfc5a68af515ca2ac432981b69747007c1be460f8c1e50e417e43cf8a8a0f3c1a84661807e333a2b8c6610ae12e860f78da0973b173c9f04b9b8e1a17d437c93429727011c2844b8f90c2380a033c06702860df25c5c6f124c52e26295837c970f21849e74b859956084c6584b81a7f6371a47bc1f111ed2dd69e48cb696df4fac67682111b912db61ee842296d71484296864096cf0eec25783f896bf025c20483ba930b26143bf4b5988ca4f025a9c46525f12d1e6df82131bfd2d0e6d48e21010e389a2cdcdfd010e37ea05bc0b70b352cce6d183fd1b49166e05884e8810f166c0434b2f9b32084c6cf442f8a9211ac35b93ec810f021c1fe920f085d2cae3648640964f14dc3444b2389d200c4083815a8bd74f5c01581ed0bd64f4a3fec5ff1c6d108e1fe92450ffa108a58acdeb0f2b34a43ca497785e625da589c1f30a1d2c4676a8eb31ae6225c737476189e21d8427c4b0d9c8a07cc65d4b01a75a4f1410b84c895f3050c333496fa73625ba574c5610ccd2a7638686d694e314dc275829494bf15fc8ff49cb85da0ada4dfc2ed1b0d26f60e0815a93770254986452fa11e500c297498d9fda40f4297425188e209424c5c47d034926262d382fc887b4ba421e91be930f0dfc86b9390930b011c0af46758e1219d24c1c54b273e39524c0c5370c8d25fe2a685370c8525f649a8d9685cb469c1728b448a5f159429746e3826a1b8a4bdc08f0b4d251e37e86f30d1107160e2894692f3169c3f746a58d4a0c0a491c6f712f112c649186f485e30bc42588c488f9f02bc3e7496b8b4625aa4bcc5a705d925de0b38975821e23624b9c95b0a3d25c638b877492df15fc0624701832a15fc3808015018125ae177820892d315dc836496787463e8a4b2cd390cda34f2426c7171099258e01380e092c314dc32385210ccd257e03281e285771bdc17582ba8da30d4c29746cb8d961b424aed3330881256e37b82eb056d256603081e892af37dc6e6826d1a952556385851e92a70d4c0f449518392267a4a7c1a506a60bb40f4494d855606920a3cfe3028d252e23684529293114c238909c928f1a9417e494592d2198417e472f9aae4d64724457186ee15c203ac72f00e9250e3ff85828d53095418186a905f92506253928e927f15dc49ec3e120d91b4636881a4927733ec3358cfe92734634947493789f230141f9493588ce11a42318efc85db198c32f82fc84030874167820105da13a40b349338d4624c620484bc925f0834299825e8b4316840d2492d8f7a1a2a33fc6790cfe0692495ce151253355c2368e42924f069418184eb0ccd2496275864a92470bb40b349218122038248dc91b12423b4c3378eca924319b43388ecc923f00f4094491d80020dba48dce811cfa19ac73c4919811a0d2c1034915811602f2489c29d0e1a1e4c36b48ed8ada23b2488c0390251243638586d6920f07a43e3814502cd24160cb81669207146c2be48dd91ba354a480cedb071523fe6fe83fd1bf504a62a2812891fb054c2bf48fb82a6059a47bc0530ab63e4247acd071a0a0ff468448ef84e6382a475c57f018123a63e3816691cf042c01848e58aa23072471c4e902b5238620484ba91bf09cc72448dd84e638da46dc0970126141a41dc65110752366275825a91af16841dd42f985f208323b3cf2d1cea39a475f87671e211af671a8e310d7a37fa46ac69f02f50c8e19181a491a717f491246e5a02e1b9480548d188ea040c2fe91f51115) (ReplayFast.packedGroup 6 0x9040df85eb045208143db8b2710d911e63628581154a43242ae9411202506fe2c882410b1e16242188b3308f21edc4654007810e16442c4858f036e1e1c120815d027e3fb4a18815f00361c5c3118669027a3fec9e986751fb617ac87481bf128e001a0dfc677192206fa293c08f0a4e4dda3c3c15d027e3fb438b8623027a07047fd815f2862006c33493d30f0e3f6c2f58229048e001e4b488d9273e07b46598cc3195232b4666800683db07b45ac8db104ce366a3c3c28d0f0e251c2188236836f021c0ae813f1fda50c454c8591162a06dc00d8b3782ba1c5c2c4858f027e07047fd8389189a019c11b82470822334c3444b1582ba04fc7f6943102be2a642c7859100361c5c31181c10dc60a344a386890f6e29e40dbc1b7048129e61028236810f3fec0438a968c3b0b1415f8a78810f021c211cfed18f5021e0ae813f027a07047fd8fed02be006c043823f111a2ba4211854f00961dfc2c087aa884750c411f93d30dd608e430e8b15192643a42f5842316a5001e1338006962b08fc33ad3d300361b8c8308581202518760db8a98884725ac19c81a50a06176a0dbd3d301c64e9c1ea8caf0c3a014c6ce408782ba04fc7f6943102be006c0e08ffb010e22341208ae9036e153c1bf804b259e46349d3877f046e463c04c843108460b143378b53186a0a345e84423a74e4f4c58a862b084630ac2d783f50d9619d20dbc15d027e3fb4a18815f010e4f4c7fd888d15d20904375813d038240f40db8b3720ea324c2f58b5304520ce40d2917f05de005c04c8c9b1d3604da64dc6ad065e067c25c4c9388623d940cd8c9a8f0f17ac5a982810f0d06de0ae813f1fda50c4043824100363fec7f6888d15d2057409f943103820e242b1837d189a06dc2088237130a416431582ef19252cde0ae813f1fda50c40af80870482006c0e08ffb0dc60e240dbc56306fa31342088099046d021e0ae813f027a3fec7f6815f0e3608ec2c385f1067a021c0db837d0712012c59985eb19e20c7c09b4b3380963f620dbc01b02ba07047d187d9176217aa043d3a70e360cf42f885870476006c0ae813f027a3fec7f6815f02661b8c830831d051a25a467885eb289a030c047837d077a06dc5998cb5195232dc0438caa966707b46d88b330cde2cda0dbccd7036d33c65fa820899af37dc2278dec99a719548494ccb8826037487b48cb8482232c662c635192211e23e5d18d104d140665d8e151c8e1f2c6d480530a9200e42809206931f029c052898e8c1f183c7174ca38bb2328a586cb0d1bdd31fe63f8e469947037c11b4bff844a0a841f8820917fe081a589cb1327ad235e04788d68847336c9d393d307ba32bc6f48de701d6108a150c2250541199e0d285670ccd328600f817b00c9326e59781ed17091e1e3c3866f17a34da466143cb879612525a9d3d317a2085c65281ed19a91e1e130878716b232946598cc3195a00f45a94b5983da403c6cd8b591b6121de67788771b9532668c68240992f07b46d54c95842636d2649c339034932462cf85a3038d323e206841127b518ae3158df48f0f089418e833912d647bc9bc8e89034a0ac425846318226097a1bbc377211518ae3c38de28a2f18c428b862a90d716bc383886a991b08ec98d493b9276340a645ce9b0c89322638d8024990f413c5f0868d0a3e195c3db9327040611e2642c08d190708a49c24c7f9b86084c7014c7d8c320902293c6d90a4d2c4e589802a98f7450465f42478cfa19dc1234c79832201924e4c4cb139131de7d98edb090a121c2b69326848f091c29b886e8ccb19940f1931b03ca052ca1c45018a0232ea639ce0304e23922638c71b067931be089825c98db1c5c19e4a3fa63228fa4bec41d135d25b636c840c922f3d8c4b68463122d24d64be893498cf4164208427b84f64e7242ece4718ce339a3e5c3d51c5d077623a81dc8b3736dc2cd8d9e89af217426b87ca98d7107474c47cb8f963bec1ee8d189083113c2348d548ec72d8c33ac9d108362ce20fac1f50af21d8c420867498d338e46ab845d1c91319e10b8e0298c738d467182171bfd317e71283d11c691ff63fe8dd496df3b8c5b74c5d8a5641ec23c4c5b96fa17d2174c2a505d2059a62ac5e51c31311e6238e1c98a3113c68a4c479c2a113c709485f988e217a620d31d1881313e11b8c4d8bb24e52625d2590821252e0dd81a28d53102425f417182e21aa24a4c0c5289a4aba353c6a72635248e37e89228e2b148486145718ae2031a229c94908a611bc4a5470f8e2a1c3c3224bf38a4214b45f943b38b420eca585d2eb0a662c2a624d3930227044c0878166988716841dc4c419c221e0c6714c3fa6e614da2d0c59d0b4130f635086489877235c96c851e98730f9c3de4b999732381a61acad9288226ba619c26b1ba91a1636486849863147c4a9460f8822209a2f7c5ef0c1d30b661687d8985f34dc0c08d8e916714ac29185331165198e33190fa879f146c1e74c2da31a16ea330c03d0cc130ae4db8aff08362c62342c6f70dde1a1260fcc1f240130a692c8b77240130966c18d2b03023afa611ca130af22a42610c6fd0df2185436c4c1f96ee4a3a4a0c3f312820fe2446c52d11193076222828e95e7106c579482794a6209c5224a418c82477c5204c1b9aae00ec6734c1990723e2c8f349e393c629bc1888a66931b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25f64be8ad8949f38dc13a8d5294871d1c76d838682af1b040ab4821904216e246ac1e506a61a8446a4a398a4214ac2968b09137d23560f281e312be0d4c00f802111a928ce0c8908e91270c7431142f9812a0be217ac5a305ea224c3474a198d4612fa371c0530ab61b8a4f7c9a7014627924eec9b7014227c24e7c66f0ce2350a4e3cc57163926d68c892db05f91aae8ee86ab2739031e06386d6933b000c0b380910061264e176906491030244440461d80324c1220ac4150c3a2b6c1618a64931f0b1415f8ae6931b02ec05984e8930f15fc8ac49858216171a4b0c33517451c4e389823f09fe2f5a35dd32d1d521aec752443f85ea10fa4a4c98f13ba02844ce48cb970a3302463c1c1176521665048859145922c61f9923b16ce0c022f5c5eb1479216618c89d68f0f37d464a8de28dc741a42be467595b6123c51344418aee1102307c9c5138e123c4e745b78a9216dc1ab45ef95b622c456645eb972a267a1dfc3bf1d1a3a0c7424581804232822afc28d2069149e50c8a1d0b5a283a240c481014e02944c9448193de02844da443f8b461ab2211c35317c50fde337887684f3120449e4007a036001a101c19d018506de0a189450bde1bf421f8d208163012c2844067946629541608a2a800f09e40ae815f213e001c06280fa800f09e474d815f0266427c7bb80b100ce001c27f82030336067c18f8ab70d162f848278717036e14dc12082370c9241642a8885907ee28f2101c2791d36057c099909f207a1e3400386230c8a21841018a0906e731cc6f7420398fe080c42e427986e6057c03382790d16057409e909f0c460a347b280fa86e702c4120806704f22f8484f903d1fda413c38b8505046e1a2c29b815f0c460a347fd800708460c8482c8a4306e5108e27f806704f2427c38b815d02be1a2c311828d065e321c2a8839084f3001c50b909f0abe03ec13c90610bd509e67fd8423000e29540af806704f2149c23c455f8abe3fec003858120c22e1c2f5c15f213e2e4a2c0c00714aa157c7fd8007170e02c412084ff0b0217645d8458182be108c00380671ff602c443088270b020cbc1468e928b03057c84f8107063a3d922afc1d30406427c0af800700ce02c42118fed1ff603ec19c8241045229544308479051a149c36489610349149e146864488f32f546f744238846001c7fd8a17000e10c64308c7e8847001c50b8ffb053a080c0038478840702344c241ed8e3640da0dfcfe5065d02c60ae813f016104d60a1916f287207a2058c0671ff61c6c62d838e80ef3c0c23a8f2e80cf04d4218909f00ee06fc07d8431026a01dc0df815d02be0314218813500ee06fc03389870162457421140b1800e10c409a8077016206fe84f82410bb205745bc823680ef06fc84f80fb037e05740af8077018b066c14e883480ef06fc0af804700ee05740a1889100ce4d74a188431000e163c1c480b122ba03148648717040502c605888a7130906fe09a843100ce057c0038241104e3fb4311815d027e50c40df93d5142d04d684f815f026a01dc0f6450183a6324431a8246826b10c40ae813f00ce188c1208229044a1c5c0e9909f02be163c28086890f6e29e4360813486e728ac5278a4913be28e4528895106e514062c7858903a60a3412341358e2e057c280813500962cda280c15f02ba16242c7813f213e041c3bf8137198a080a218c59100cd07b621880fa80cf019c0038fed1ff6057409f943103da4b3c2a788610a0237ba20aca1b14160b0450441ed80ce3fb40ae813f286207b484f82370482057c7fd86e1000e03ec20a8047130a16044a488611c5d07b60ae813f00ce1bac84f815f086207b42af8229048243a42ed44ab867225ac0d241ed800e285c0af815d027e427c2188ffb000e07b419c847990c221720f6c06702be057409f909f086203ec1208fed111a3fec5748007067a06948bf809910c2183a033c23b131a07b42f885f3000e285c19e8ffb02be001c033819b170d019e0ae833d0b0e08fc0af8479279e47fc061808f289a0ef40338b4288f33fec13cc00710c108161bc806a83db17c42f9815f1fda3fec11d833d17ea33c41059119063a0c7c00b8508836f057c81e8f77026605742828bf3264d021e6e08ce5042a38fa003cfed02ba04fc0038b0d28623d0a003c15d027e021c38b800717c2413c6188cbe800f001c043801b0e2e057409f813d1fda057c2c894310b1e06dc025877f04064e9c1bf85910c460a3486481ed0b024b9461a82bf14ed080e0e0855d128e1a243db8a7904821b14218897a83db4e9c025837f0b22188c182811b0c2e0a3486481370b024b94463819f063e30d443784ab14ee2a6c13c8a7e836f021c00d84230b1e057409f8fed286216242c88007036e081400d87170c4619a40ae813f027a07047fd8fed02be40f429389470d1208dc4b486550f6e080c12f8a7903da1b8c23c8ccd188d149e00d8cc50012449c12386f90c3208a41818633065e067c23c8527210a32f2293d085192d11e653a82bf14d5108e2c7815d027e3fb4a1885890b221c5c311813d03823fec0af8431130a066c0df82410a4e1954344828d1ec908163628240837f066c09e81c1046e3d941468946800f108c04387170c46057409f8fed2862001c00d815f00961dfc2c7859102ba04fc09e81c127a611e42c785910036) (ReplayFast.packedGroup 6 0x22345ab87990dd60cec80880fb26c242dc5b78bc711322a3c1fc84a914da311c5938a74978f28a45364799a2021e62575c13d17f106be03f81ae8cc72ea414942b38566198c6c341af800e0b5c1c88bc721ae01241c782d105ba406c11c8edb066e0a7407b850923720564822813d016e328430887ab05f614842928551178624f442f8aeb035e17bc45b4bc7872208fc80880fb0d8a43b416b82d105ba08e419b833b12be346c5da8bc720362dbc50b8bbd14d92ed688c8bb50de9348e72285e51c8d31466fe83c31c111d6e3ad8c509a431a2c60386489a3f49a499c81f126222d0a68ecb27188d1e668dc885f127a2b6c2f793bf0f31346e8808b57021614cc88c8610921f4edc70844b5812e12d44874d19888a0a4a2e8d3d70a1e07bc2e84c6798ce2a923b7d34d154e29ba10cc76f043132868a789190a662b924edd33b052d260e4c1900c93ab217c9df8acc835f06bc512430d861a276c65089d4925f131470244b5896a0ee243fc52110fd0bce04a811305e624ba4a6c22d1299345e04a82f324ce31ba61fc55125c12f1e61f91208c1b0b4485190650de218345e3833c9a2b0bcc63c4b9f8a8e16f47df8fb6940f281c5044a0f973e381a4e5ca0f10b1223e851888f1395344e338937a9763150c5d84d0f9a1a39442a38e529a1b150c2a08e548c2318445ab4d09842e33aa580cb6f05422c025d8c66b0c4d22665428899153d28ee6ea8bb11bfd04660e0811910a50c1e1838315147532a665489d49a0f1e4c9f94d058fb22dba639c22704012a4e7f282a716ed2a469e2858504264eb253ec9e515460c4453f4147a2de051a53acb150c9631ca4b1c4ff0062258c05e4a6b808e23aa13bca7515222a4c535827714f9340e0b481a6942302240704a0f99520c544f04a07941a287450582771435276e189830713b51f0e5078a07141a28443e18a148c3f1d8c30f863c99ff43ec51c91c499f710645644cf180f621ca0c5c7ff0f6e062a0f5c35303d52bce5798afa99af11346aa4a1996d6477c50c4c1583ca4f6c8188c1499a7271420c8b2493f331ec6438ada92432b3456e84cd158908c61188920912322441c442e585ca27e2666cecd1d8611746b848b5838222d40ad4b97972e0a5a662c1ef1c65330e6f58cb903e638ca4fbc48f13ed330680a8d87270113165668add098a2b5a4b1c7c7023114be87f852e905f1c1c4174171a3da258a016c02d02e12f0618f905a94f3035c53c459f86422f0211ac59f0469239e0ea88e6920f0744483443d8a4a10f23a9c1c90ea525e637e8978910f011c4434cbd88ce40ca417c41b105d21960478864885f0f7c21749f993f227d265bcc8305e918f631e89c492cf259c65ac37517e52ede54f84338866269a5b8cbb716e10bb61768c90995b259c1be4cab997e209a654c31706262872650c3091419279e53589e706322b4264dc0a113d1325e64181a4992b042c985857104ad324646382b6934b028c4d24c4b8146283a17ac2f5034928866258ca293af3244542430d93ae28241868a20992702845344991814a264211ac235223132464d3841d153d08466718dbf042237fa477c52d0cbe4dc2138cc9104e223bc6a6427184e209bc6af4c919bc637dc13a8d4a991f01f44444c879bd638dc1388dfe98f73a4c74a866f0ce23d02452c8a5072119d67538ea10cd63a8a0d7c675035d0b8e171815c98f3044c12b4c739c064d6c6ab4c6b9e4a12125decbbd27592c0e20d8b0298b721045f3ce4108a2357a587c48f161d2cee20b8b031372106c58f49c39db6323a368cbe7270e1b4206ec4112636037220bc417083a106459d441793a6105c4e14c5788a211a47634c339aa600ec6714c2b9b1e3d5422e8f44981719748254115822a00c25fac55b0a8a415a5f9c8530825259e018885312cd2f5e6ff818719c52af64298399081d258e27f921b073119463288abc8fdf1fbc8b6461184ae1844180445988b2311a4a2cb4b13fa13445b244c3898625122bbd0150a12258c09b44a98aee12a206ec40f081a03749dc49c1938230aa5eac1bd03452f460f18c7920290bde15282a705ee243c0b34bbd968609ac59f8d9b03e237725d9ce071c0619ac7054bb184d2354a5d1c1e320c642c24e0cc6b1382105c4e64b878ec618848c744d989b228f2429c0d910a52de6089868e8f3328945658aa9159e1e6455d4b27889a119472044599c7211647244a29964e37fa513cddd1b3607c46564a23893630624c5c19302cd12a684584a913162e4a3ccc70910750c6e3cc831a88d711ac5c38b1c88d711ac5bc45718c22464a17bc16705ee31ba261c6f90ae106be50f8a231442289c51484c3035d2e5666e80eb1bfd2e4e2bb9074970f2bd422f84611c3911ae235845f08c23ad2235cecd08d63aba5c2c14309122b9e3788ae696f33b2476884651d6117a62bc85e893f327fc26289f896b32ef45834b578c96096c09e815896a72d4c9ce4975a61625d40ac4b53906e405a58ecb1d1c092d0e6618e5303e236c259fccc304d632b259bcd5b04ea394a599cdfd23f636da593cc331c6d2c766058e4e962b380c57ace4904d637624f9c9fb132a106c4f94ae78dee1bf44a24ae58226096a552d18d1db6328a532ca65169922e645c91dc92fb25f45624a999c0a35340c18cdc949f293c6ff4a6595ca2cfc57a8b571689)) (q (ReplayFast.packedGroup 6 0x7a244cc3ed261106e630486d30371129e25387ab002e00645854419913208fc20c4cb78126214c1db46e5828e1b9265ac1010bfe48a2623cc47078638ca309c10304ea3b9c7dd427b822e0a8c309827a988f311c7894c918d72145a636c07f0185311e1e18e28887b14cc21e4b51853a32da014c029188d28e61a28c6c919f06f468b47f18a92233a011c02314710a9e37e82a680c301843f8478986421e22118c061046129e62e98a78848f1534123499da6da3242410c549104126060e9899c8a7715444c0443d8a7610f251cc015196914c62988a38818f0a740634279838209e2280c54d0a012b9e5a8915707422b9c2c68b8a98970bf41d28988841722041054891a37222424ccc04b1f0525264a489e51896266269dd30f1a76357c22b8e409a7711542378d549a0b34141f9417b864e05ea69cc3832319271e4e38b5898570c2c6154d3795b60b0c55f47cd86aa1ea43a6861b001e048a20fc7cd083d34d62a78fb49a530cb40034b81808212424acc1c1056e25620f9c1f31702394268ec2e11cb131b60e79204856b42bc15a46f3833a1b720c6c33d18e21bcc0c646bb8d763a0473d86b71cfd2eee5dd8aa297ef051c2224abd82b6057c69b890a922f01fc27f81a32342323c822488985ba04fa2d6c07f09fe069c0d59045011605a40208888878f2b0c5fb413f80fe13fc0ad815f00fa13a40a1813f209e1a2c5f08c591a36090438b8c670d1a14dc19f865724721544623413f9a3a1a040af813f00fe13fc0ad807d09d24d1c1c2858918b24c9c33e8d290b1e346c120941518ce311c62486070a6e08a41e3863d176e2b0c9e743c789ea4f54536413f80fe13fc68e868102b6057c03e84e9268e0e0c1c2858918b24c9c09e813f037619f4694858f131a0e6455e89c104823a6c6369415188e4c2462486070c0a12ec1e384f5098a245c2d68f3a9a3b347469485890b1e31643a38d3500fe13fc03d807d1646233432a8c47048134d603f84ff00fa01ec3e388fa9a530b744de4d1b9a52346c16e815a9a3734a468d8d1d85ba057a68dcd291a36054c2ae831f02a601fc27f890b1a6a464a68dcd1d0cfa346a68ecd2918b20b74345904f02b6070468e815f0f3634de03f84ff1a6b01044c692fc9a3b05b4a038d1c88332a144d38419151534ce27692209a530b746944d2f9f9602148ea4d2b812208d40ab832c9a5305b400385071a5204b409883d701122f021ebc07f09fe0f5c3bf4d29833e188a64ac16d192a0bea692c40d046a103a68ecc4906052e865d08de49a370b740124d17837612c2685c337000d2aa655481d915750bde27582f699af39946f94cd184e22b6a65bc8ab20b932860f4852d0c61325e5b5829084470cc41114c4785fa186453c4c2f9c7611446ac42ab8dee1bc41a982aa854f1bc415388d88ebf31c412046998bfa1d7a27ec331098e088e34c84fd044530268278be11861080e03f82029807070453588eb00824402242cae709091f2e120901b0f95231e463892305712256238889492c709cc128411580ba074402080f902aa054c47e8963022a059a5fcc07f025a1872447c141111d2f6e03f824097ab17c45f940d381d6034a2bec5410afa44347e34bc780822e363d98b89a3fe02242834a8380ca50c226ed1390c8e14d430384dc910b262c36e48718de221c20d9c29d11090636454824081cf06cc073818c934b26945414b7f8086056a593d05f1be105ee18e817a96432dfc338866f1ca5061e0c389e485ef0bdc57240d5835603544f24b159ada36546c8868b24052b0e561846719ad2b0e70984511a9d2ae67f191b322ed29d642f85ee94bb31bc12e80270d89279680d89e4947f0a04851496fa35e1b4c345490d94a61c2452a489191220e4247bc1570349229e52e8bdb141122968bf8c96910b1f044864873928e4b3a30dc03d0c36444a424c3371d3520d67438e8b1d3a11347504111a0da41d4088815a8f330a043be477983a613a4106820b01b611ea370c4ed03551b1602c80e0823306f408c42ab85560792293ca3f0a4d1b0e27686dc895332dc5dc443f8de230220abc5a30415035606a8cd1185d03566b88d0b03063b22069c5e511ed03461518ae4818b0a9468b816681731c7459085af163d02de24e83cd183102d606980d517122e32057c4eb087e069203fc0c5016e01fc06880af053a066c0af40af81a201fc05b80c5015e02e405a883502ae1de44b780d3110d034603f80b7018a02bc05a8337053a12a443980d1110903ee360815a818b031411f807f01f60344370801b268e229a2d6cacf15a216b456140d1816e034406986c1220114a6446912c895302dc0a88848818b01fc062445985a2079211cc2e718f1031605b823908b204cc098812d0a52031425445298d8a057222cc15f047302dc11c813302a204c409684590953221c7ed86c288b302dc07d90ed01a2034c19b8c02847302dc11c80b5017202bc1c887ab0a5221ca11cc0b701f60cdc5ea40b7847202da0d7cd1d08b102de03f8007035e08fc16b84a90a9e0dfc19d833705a20b7480d829d111a1bac9678ab9225a2d5c05b8159016206f407b8bb516de2a5c58a8a6c816f1b1405b91d8895306bc1c485630ae608fc19b8ff905a20b7480d888d114a2d5c3cc8151095203dc44344a9847e06bc2b983370ac63fe416882dd2036) (ReplayFast.packedGroup 6 0x15fc830824d0c460cf437886ef1262111c172848916e22a5c72146a980ba010c0aa807f00c208ac290852d0ada078c4479075028a236c04486a916d21e643af4b6982662f0429846a98a5a042c5b4807f09fe1aa4597c19f0ebd1aa6279879910d21aa2571c04300fe13fc284850720c2102445e4a7594b6471483d852d04561d1c7f88ae305ae0cdc0688a7495c724f452d815b027a276c2f78ae517ce245a52dc1412589201e0f88806945b432402586090d060a142768b3c8893296c51a82c114590f861f08448837306e445c4a6f8112152a4e4cd57124f11c472443df87be0f5471846bb8d7629ba0e2c23f09fe07144934995932a27244e842b18562059a414cae30b8e009c10381128f2f18ac3c386d9811a460228fd39d10510ebe36c86c484b32cbc6d740d590ba0352087c609050601fc0b4825906460cdc99b810f02b50966304828304b20ebc8968390875f0a0c03f83af0642475a1d7c6390d9e1b2430481d50a3e0ebc63e425980fe096212ec6090506191a12ccc3b05061b4c30481d50aa20c8412e825918ca006401386470f7a1e5c1fa4d338aa234c43234c3b8642182414181690c3a09723e7c3531ef51e5e36786c90a3e1e5c61d4169865605a2103c227040d05a630487cf0c7e361412e81692546068c69981a69b0b05b489187cf0c7e148c85b88bb1891301e157856d03d2300e010868e8f9f29cc9708e9a81ef03dc3e745b3847e13fc2d9401f8f7a00649064015802a007c01083d6960b000c5d54af9843a0b3c30c4ae384524de2539ce9b0cf21a04211474382a2053c00340ad815a1d0a395c0ad0e551bb605686ec901302b440449ef8d9e1b240d249ab808a1ef23bcc8810ef105164738144934f04c4474497f870a0562443c06503d1203e0a088e88de7066c379470180fe269a301c98d02b1152e0a888868a370cdc311445385ee217a17ec54d0a6e0bf21fbc9ef150905c607c81708343152c97690410f42146c4074179807a152491f4059a0360af403f84ff02f233ec013838300b2180c12085910be217cc42489ab063e0c9c53985c712fe428c20a83f7017e06843808c03028624fc229898f15990fde0bc807f048216449ea93cf07ee004a539c5910411186e17390a28c0701fc15e875e82f30af45ed8c7113560af40bc8d2b17422c141ef81a1164d05e615e831f064e05e47e482070ba229a415f82c514e6180c544417997b61c6c03f9037010226ac15e832717422f7418f901b02fa05e4104861b180e1c040a08ac5057e0b1457142098412345c37a852b0a66050457c417997b60af40bc461b813a174430d4cfb80fa01ec36088e29357406c1c28cc500fe0e0415e805913822e2ca0b906500260b141618c71064e2b1467d89aa80b301648238240838f071c666cd770c89315e6a68c57199936064e089f89aff05b418f81a69afb28845ed4cf1802a007c67848eb80fe056403d807d11d6175a6bdc2db027d245e4ab872f2672263c9ec40fb834605ac48b40d980fe13fc098814f11d1016603f84ff0382016406c80fa960b2c145d04b7f828623a45bf8ffa95632f6c2888ab0835b236c0d6475382ca1d4a6bcc5290be235de294870d17b135d68b68a96927324e45b74c2f985e112c2318d549ae7333c10a8d469ae337a46f6849d1be135be6628dea9a83301c66d4ba197423862662ccc51b4d2c165828c0707c634ae72881ef1b5d301e67581ef19a92c166fa83e319b528ce6ad803f1c3125ce67593dd1c0d23de5b78bb68fc708b49f04683850a1df2325c3091a99083e440820e88470b74603432d802e3e5a191c0430ef90aee31187e3160a1c5c15d851f06a60c8c11690fb094a40549dc42bb8e2e050472f82d50df20aec62c43238e2e2c1416a851f06a608b487d8a3308450aee4b98984854b15fc2eb41c58dee071213ec10b04fa0a9c3258683064623dc17a832d130a34ac15282ba8647192c11483229a571a0c13e832d130a1a8413e810b054e24944c28a93015d192e13e810b054e34ac19d864a9a570a940628881216e089c6a085f30dd50c8e13e81d31a560b4c03f8c7906460902325c64b124a17c44464d6d91022c8a6b5c141003935a623284671abd2ace3e38ab28c5f09d41f186b90c5d34968c687d91a49332e2e6918d199512461f4849092ab255487d47658a920f243b2883891ef4954112801f055623da6b3c54f0f55359603f8f9e9ac708b487b4d61844a25ac19c88cf0845085e6778e0b042e3952131c26304de35224d2c04b008e0fe2240c481134a279223ccb2108f1350611a88f6894f0f9c2534d3f8a8a453265ac599104130ae20989f297d31b1c366835291df07442d985cf11de2fa2281c5030d192e7e13391c8842735741098d46970734fc70d4a3790a6103a403c053100e19ac8338a36877314cc1dc4a3783e201e2128c10107c6094227bc49b09ed11be7b784d4806f11a401b8cb481d717940758a3688af07c45c14185830a3b42185cc2b061611bc22b8f48830b06140c08d408c5f18bc28e8b9e90ab23f47e4462f8a8e18bc85d8854927341643ec8b77127101c607580350e6a1cf4038800b1fa1356603f8faa892f1ae42a38599092e205c2ffcf990ef617fc0ff4d4387ce30a269fcdb9042637e269ecd53006e32e268bd37909552c2e96085af0e0e42f2126c52d049a))) (q (q (ReplayFast.packedGroup 6 0x355401d8ce49217356c01d8cea91eb338401d8d509187337c01d8d4e910713ec28788c50ba2156469f476f80fe30d23afd0f71789025e8db809702cd14060d2904f0a021a22387ccd3160d1c162e785cd26891bee543823f1345189650f8a350c4a28c2373c76f260d14d62b8885e860f0c1c5258e0a89b701fc3af437385461b9a08cc07f04820cec81b40bf881a28dc0858c2080b701fc02d835b023202fc1c284db00b61544345891b06b60e0403f837316de318c69280130a222cea1b9c4db06e511fe6168b6e80b711fc66e811900b63d7c7048535008a1eac1de838100fe19ec6ff88ff127a1794932467b853a4244046818f11ce00c448c8227020d11fe6ff809d0a6a380c26d838100fe0e14022837316de18ac69286710cf62e2ca0b847f148e23fc1b0871914a911fe5e682a1046208945ff8d870df611fa33dc7cb1f3e2f3229ac3851c0d103e22788c28357248c4ce41199a9a136c1c0807f070a011414e81ab11de15443de8535221637fc20784e106c2046433d8e010e1e18243238e0308a218f438284d48e1f0e14022840f09b623bc2a88fb503561ef429a84e10cf638046a6910b051e2c3c566845110ba0dca33dc55126a64e74147440f870a0e0426d88ef0356154429a867b20fa1c3a08cc96d081e181c30481188cf701141c284db035623bc44183811a9a37fc3de85510a6a442c88f88f50b5a19ea47ac5510a6a1ef414e9353051e4e74222869f22ce4d5a477c2971629220e2a88bd30a6b2e5c32241ab870a0e0426d8d4d1bfe14d48d780450d1615448278be11a6206ac7af840d027e0a7433d807b06f624c49ff41ab97c234c48d78dff03561c3e4de8412835706ac03f8a9913e514d61c284db0d1615447da890b09b63534387828f06e60e0426d838517c20114345855106c210346988fb500fe14d463188831c02114480d863c91070dec222470f8702136c1c28be1008a1a2c2a88361081a1ef46988fb500fe1c3c1b98c6313c630d226dc62305ae136a3edc41b16a91b9e03d81e3045623ec4558ca089b7406c0aa8d4d02a60e041c284db0aa24d4c322888325c21b9c5578b9910c237ec6e78e0108a2230c23a87db0af22d046cf8b9d09a91b9e26d85510702054c44185ef1c05136e0aa8381070a2ecc26d453598fe21741f692fc89b72b6c42f8bf718ae2d2a1b9d01b09b60e041c285351716505c8b683730aa2191c322860909aa23bc47a437392362b6c54b83728a6b01ec1c0807f070a011414e86230dce255450d835b165e44e443f86470a6a41ec5ae8609056d2cbe48d918f13f1286e3de8d8092ab01ec1c08385008a463450d89548dcf2f343738a1b0f7a13644fc4a1b853a4b9401884e920de19140ad891b1141136e31184da8dcf2f344138dfe89b701141c2838109b61ef403d807f0dce406c6ff8bcd0aa20a7447a882725ca2f2c8378b9691eb2f345c5916d171d1b9e02283850702136c2a8807b049a4184320467b80fe27cc839863c89b701ec03f829d12361a2c14b88a11796053c09988db0afe28dc4d48a8d14361b9c47a8bcd014604d41268a8920da2a5c1fa8e0109b619ea58ac91b0d1633421d0c3a112d91c3e387910b0a6e2cf2450c12f02162282587cd4d1bc609946e74ae59c0e2b8e6848e508c930a0c304810f0c912b3e5f48b6a94eb050497d48ab80f601f445540a582aa0e3a051c0a3014a27924c8c4471322279230cc645269a357a1d7c4ff0c320eba0aecb5d02b928961c0918d17b527c603f849081a700d42a080d293c718f408f89f2934f38547098e0d1ba21f6c6d048d19f2a51122e3cd731ab912de23488d0830b06146af442b896e4b7c215457184ae15c412d42eb834a0bac2e3445384c2114c138497180fe270249ecc5111fe2cca48bc72b0ff1133652b84cd149109d613a8d5c90c70984431490797762a3a447c38505ae001a420c97926ad124602484908d9718747d588a88d53257c0b78c14869b37547088e37069a354a06cc0d90bad1236246921e8ccb0e1400346518702001a2b5c07f1ac208943af448985ce4a540468533040e31ba1ffc67913de18cc31c861883cb07944af8c4507fd03de01e8039194902d61f48049011e01a42b781d121ae030407b80b5120d0ad67de837d0ad60ad222ecf2d1e7211746c14447a03627c2185c06d000d07d616e8bf112e106fe5838b0f163505d602180f91719007600e805d14b6056c3a3907b027a14b40ba906113b62dac38b8c0882eb00740ad81c114b63fc483d852d127a15a42b6852103761d1c11d806d03ae2b94690887f044a05d42f78a751082245a0bac5210a5a348443f872f15b62c5432881bf02ea0c2c55d8acf144a0b0c0fa41bfa0de0bec48d8c7f13c505d619c86cb037e13ca00ec05d02ea0074571822b00ba05d400e8ae302aa1994354401d80ba05540a7807f09fe0074597417580ba010c0aa814f00fe13fc0ba8133134e007467d87c719fe022418f81a882eb05540a7805d091205d415981e282eb0174021815500fe13fc0ba822b164505d60218027026e053c0aa8489111e0174126807f09fe035c2838409088e31dc83082e50afe2204116833902ea1bdc6188e4311822a5a0bac0d71b0e069462e8174911f4184311833d0de2361c64b907a891301740218155029e01fc27f810b11ce0c8c3cc88db1102) (ReplayFast.packedGroup 6 0x1f1c630412d80fa0b5c0af40f780fe13fc678406b98f6286a00aca290bdd002609681310e86002400a847b01b60c7c26d401580d600243a18133025a04c403f80f702ce036c120818f002a505c3224015831e052c3a1812d026203dc0b380db0dea0054099819b00d601fc1208305146a0024490816b22e2406c0c894171a6e2ada0c8c36b10ee099c43c418f826601ac0a58743025a04c407b816701b61bd4182819b002a28d4004892102d6063c3228193032221dc50d82bf131e4d3457841938dee052c0cf8743025a04c407b816701b61bd400a819b118201ac00483d683230b04162862510ed063e37e86f70296067c3a1812d026203dc0b380db0dea0054099819b118201ac19c807f04820c1451a8009124205ac8b884ff10a6406c33481f50caa2c145c992df098a021c0c881c71a66063c2e89085099a242a0c8c36b10ee099c22a85fd1b6607e46ef418f8caa19a437e86f7038e34cc2e884cd110500560998009029601ac0cf901b002a064438b818f0dee1bf432c8b9325be241c6f841918c8a1b9c6fb418f825a1d0c004813101ee059c06d807f282e090200ac133025a1d0c004814b026203dc0b380db124205ac03f8241082a505c03f812d02621d0c07b816701b60904099806b02960024490816b082a07d419c819f203613fc37b86fd17264b7c48380150d822fac2c58b27142d05ae8ba906482971d0c096813101ee059c06d800909b503de004813100fe13fc0c887c709b60cf437880f703be419207bc06b026606443118645001231c40b7818f03261d0c0968131203645c47b48adb098a052c5b7862b01ee085c3bc866d0dd634247ac414b882a1aea07bc16f0322063c0c9806b00121d0c099812d0262406c5b787790a662ad4431892e80d73a6c004c2d100d603dc0b6800881ef0cdc19d806b1fea0b743a18133025a04c480d80f70386152c4c5888502d641f4526853b0ef214e45b790cd150903de168813322e201fc19b833b00d63fd416e8155025a04c480d84ff037a036c429895f17b603dc0ce86f3142241f40018d770a760e3207bc5dd0122214c06d81bd02fa06a45b784c109da29b420c87c3029644e443f90c9196e03dc17e93c5099216145ee8d110919052e54e8793177901ae19d82d105ba0cdc0aa8743026604b4098811b203601fc322806b037a036c4af814b23a209dc2b88b6f192a1b9c50f8e0b19de0a8459f8dcb1c6e215c72a42a194ce229c68e4277837a08d446c8a188297036c0de895f09fe214c7b58a6f1422000c0a58c9506960a9c254414b94d613fc8e6917102961b7c63f825904ee131451585ef15222aa4a1c89b508c2117c7c34277a39a09641de8645060e256c556838903b2124457683150b35052e32284ff0dce281c13b8e0b14da2bd42358bbd152e0d6c248884080d70b74099864506760b4419b8743025a406c0e1854b08f6262c0b7917100d60a843548b6f045a241c37385a9163a3d5463b85ee80d7070c0b78743131604cc2a582dd0c8a0cdc80d806b16de241c3738e4e80d705543a1813100fe13fc474806b05a2070c0b5833b05ba04b43bc8c830a66168c0a58666924306440cd819f02662f445b48be28cbf0d042a18c9e892f197c15c43d7825a04c4099901b09821314490816f22ce0f5a135c26b092d26fe1d183f291871e3491c4725885e1474392418b8e16062a330c525137d195e3788c06840b04cc6bd414b8296081222bc03908ad140e32b8502896b168425a443d8cba10f2103c6611185024604882068e0b15449a942f3837a3452011c1bd05e5008601080228c1708fc38242798c1609e25a0c07f09fd21d643a8c4a967b1bf466049f98d1627e24bac4eb12e92cee01f874894332ed40b345d58baa2862599c6fd18d525de4bb8b78965f34ac6fa40e78392039a159c14105650bae0c08d40855f236415782ea962b1b140b34b0984ce09cc6a44af785ca2c9a0f7cd4b1ab607bc6a24a4b852628ac5258a999abe37841328956950f074429681e9137f14cc30489be849b1914126864094ab18c414a4a4799ae37d251acaf727ad28c619b836b99b60dac67741e591aa07924d6c07f09fe22ac03e8c730605268664989ac932f26844c840a7814626a405389969343028c05389a0943f37848b88d5e817302e45444a1ba0362952452c7110b3e44dc36b44a9914a12a2496c511000e286c328892d070a2e2c8b681bf1c5d286e2888651047e19944d3c38f147a0e0449689a7171645b40df850d13c71f8c4e0c71b0be9269e4e083811931268e64c89c0925b19944d180451259268e34590c902bd26760af83850d1525b6046938892b72d1c71a49559bde119c6a548bf84e63572059c0b311c6063c5fc83d68cf7010436c92bf117e19ea32fd0a30cbe2c22267c4cf17fa2d6249ec6c90d9e254c4a687ce86d7099c66c418b8c72062a15bc6f712b60adc14089848013167c004836a92370d6c1c349198d1e0a4a17ec5f105f9242e4d3803d19d62fd466a44358bfa113c23a843481ef03dc659803519bd23d646d8bca8fef148429686571a4100060008c1a8077181c4ae40018cc2230c16e8f61070a1a2c485838111ea156461980010cd200ec3fb85410bca181c2bd880d0e420dbc23981108fef00044858919007623d423a85410bca15643fb836e807733b401d8d5c9233)) (q (ReplayFast.packedGroup 6 0x46e40f180d5026217c45ec88d912d22752098c07f05ba0cdc2888119017e031c0618009237208ec168884f03c60e4406ad1db009204c497e8a910861031e06a8009017e08ec16b807f018e432c025854f03da15da063c2d101aa002416b80bf0232144419b871b05ba0e442c3858d0be22f6406389250ec2067458e84d714d21f8410b40d5817e046428883370e360b5c16e80d5009a064c2c3858d0be22f6406380f70bae1d840ce84d70fc206142234131952e22dc50b40d5817e0cdc09880bf0232144411d83370e360b5c16882dd032617c45ec8d6712261d8400b9045237225d40ce80d517722dc454b419382321c6c0dc40bf823208ec19b871b05ae0b4416e819b017e05440c981b983da17d42e58bc2832701fc30e85110ae617c45ec88d91226217c515819307da46e44b48d3b1599064e03f861d11b2217c56d851109fe064c57389690bde4efc55889e715a22b2c55d8b111c161acc41d419380fe4a1444840bf83360464288823b066e1c6c16b82d105ba01fc27f81b9202a08142c3858d0be22f644928913017e0e241fc83f320fe0df445e8937074a2e1205fc9130b1a144403f84ff06ba0dfc4cc8577017e064c49c81d4840b066c11d82d700fe07b485f835d0aed06e608c81b9071e046428883370e360b5c16882dd0be22f6448989752372217c2f7885d0dce39220dcc1190a2208ec19b871b05ae0b740dc85f117b20dfc68291b9122607563738a971c9106e638d81ed27e6159c5e1419b82320cdc004819b208a068a0cdc009023201fc27f8602823308ec19b807f09fe05540a9807b00fa066c47482a511d6175c2d680310d8a0fac3058119070610320cdc07f05ba0b5c19b823b0a2205540a9807d091a066c0dc86450e3607544bf83810bea2e2c2e4820b16de1b9c6ba8e4883ab0fe41f9907f117a12bc1d38b148373191427c819d01aa06e449a848119d106e632287ab1c9e148c373820b16dd066e03f848d02a6055419b82d705ba01fc38d823b0a2201ec03e84ff1a0e1b5c89c820b16de2d444f28a6d151e047c3258a7e829b0c24540405f9ac24f3a008c7170335003e38b8010801b00fc3a6922f000a119c6ec874d000a116c2338e39001a081401f874d024203f4007800517de126c233811b12522cc47138cbb1c8e15241e494451f3a1e7c41f405784fe0da2006c205007e1d3409080fd001a003c00284670e7a046c1a7843d12562cc402f8057069e339c478911280af217402b93ce80bf48340ea804100be0174018814311fa056a02fd20d037201045988bef093607547138da91c8a156c13c916d00be2e94018881d11fa053213cc47308fa3884723836f079223420dcc0f90a9a0e0c0a3916f04fe06e48b689bd0db209e4482443d8e9a001422d84671c7108163a6800508ce249a0dfc0f90db1000e001840b06f904be4bc892315d101de80d812f0a9601dc1c2807f1702243a097c385188201de03f8539160e04bc2a6838300fe13fc71780770dd61fbc0df407780ee04bc31d820509f2271c71840779c5e04bc1c1807f09fe0e14294868106f628f42b8886f0cc2181c21e84f9138e2b1403b8835057e2b7a2b8ca730c66111c562811f1c22354c22690751c5904be03d807f136e168c0a7807f09fe15c45e5888100fa0e0c09788f5146e0024223859b00da072458c8aff147a03cc58d858f128e157438b85a70021168e2b882d7137a15c414b82930672044c52d8297063a0a4c4ed868f0a4a21ca2cdc2d70ae315c41c1838502aa2b1499e814717522c1a2b8c07d00f615c4013858b11ba2b122c5c009113d15c6562827711ce23722a5c07f0a730e0c4d1452b90b2272c65444ef801235fa266c4cd0eb113a6004909089b7406c52941258012049209fc009027d133e32a8614899b095c3058c7889534c6c665448d91fa460217cc5a305f111ae03f860f0fb62ca2219c9f713f9095642e929518fd091e9068d188317001c03e818b000e01ec03e82bb0e8e16446519347048e251c4548237137a22d4311802702ea239c12a93d7032230d49ea4255854e10cc13b8a6c848f162400382bb09fe091c45a8c5d0c69091e2c8843d0b1e162400382bb0e8e13fc123802714f200a49c987ff0c0a188c4d6832e848f164421e8589000e01ec03e84ff0062091c43687ff04aa11aa123c5d3048d062e00382bb0e2e01ec22a84ff209e2f843458537115208dc01381bd116a26f467d930b0606062c55a8623047625bc0b9418b831611ae197862288ab1d1c604417380fa13fc2748be10d961c5c82785030eea01ec15d8b2302b605cc5c9877d037a037c1139003135a0cbc3698fad08d60a9c4f284331ade1152235c5d10f964f5222aca0b141a28545048a1312a21e1221ec00911110f5e15991c4817b00240a7804300fe15fc05e438d8d16286a1b5c35d087a42621a5c10b001204da183c4d310cd0b3619b8cdc854f406c54f42a19322265c4d04277a62637aa133c95716122a620fcc41117b5067626789c681731c7405c419b8f6e1a320b7c16f0012069a0c9d04b24820dfc5c5418f80fe06ec4c3908e82a301fc0a8898681f7002407d418d801216b20a5c52b12c104c64a588ea825b4184098812d064e2bac0ad82cd203601fc27f894b157a0a5c14780b3103a13ba099caeb00fe0c9c55e818c826301fc27f812d01ee) (q (ReplayFast.packedGroup 6 0x40b427c40ab8cca330c6b78009015606f4030822b12be15b42d49199064502ae3328cc3009635bc02e80090702006c28381070812227c6618d6f00ba04d4146828118f619347178e2d1c3e37542078e3681070a44102401f99922f7c66340058a9a08741678e11003e020c0558225045636fc05a8337043a0b3c11582251b7e02d402e8381008a04d4717807f070a38cc70f85591aa637ac33880c51c5a0014231860308d238c41de8e371132129c9ff93d514463892002c05d1c5e0e147198deb0ce201fc1c081351aa6387c2ac80c51c5a12646a987ed0fd21d34419800502fa11146ea810123e6049c71b8c330c3a483205ac05d070204d471783851c66387c2ac8d531bfe02d46f58671016e38b4062c47508a2414c3f387ed0e421d34405836e816f30747178e3313f215c4472870b181102d602e8381008a04d41c28e331c3e15641a0837311f638d46ea84090a82166408082e10eba10b42fb83e11c5902ae708854d003e020c1c28d531ade369c19b80ab05ae0e146b78e330702387c7178da71baa22b471682dd0ae102ae041838505ae0e0470f8e2f1aa6051c055866905aa3f8c716888b08a22272055ce330b3615c456d85510c1238b42bc8af90c8611d426a8ad481070e141c08e1f1aa6011410e82cf04c202ac6b78da71c5e02d405b8dd5267a22b40418e2c816f02dc7168117202e3f8c06d82e8816f12dc445847508a238dc3d8855104ba1fac3348494816b02ac6a980450702293c51d85510c122be470f8da704c202d406d9393018a22a205acdff1c6a087407e8117022638b4113888b08a236fc4ad87b50b321d343b58f9303f60c2409140ab9aa6087416780ab1bfe28ec13783731bd502ae10e82cf015623741b9933c8157154419b864909e902a647e92f0806f1544126401f82be15347088337015602a4716801f197238d40c28e371bfe1ae452785470a9e08ec3118593259e38bc2b0803705962d4a055c88f003d02a600f81851c6a109c19b8e371972174c6ff404f866e293a00fccb91a7a08747ab8e33044a08b46df8121003e02a471682f5009d02a6130821d059e0da499e8a3b010723941ff8704809f38d4027806fa0020e3a027d33d23c238c405a80b71c49007e6df81cd1c6a354c67193d5015607f404187690fba1cec00f8e2d068a040c393804f00de01540548e1f02fa047c0c088c9200237fc6ea933d127a13dc21b401f84c20da499e8a3b003e2394382865913dd04867ab82251b7e073465c8e351aa634f410e807f05ea170c67181fd01061da481d817f1c5a128c090810104f63752090c73b2076048439344a39eae0d041a18e1f1c4a40042538dd5119248ba090cce300de048492988c9094e38920bfd03b068a040c393880b08a238ba055cce303fa3e6440b87690e76020c0e6854117ca0ef47e380ab23a615d4074806f01ca05fc0c188c907ce38941a18c1918221c9c34b80ff0206245c25145c39b7e38d471985410b860fb41f48e311c4a20e47cc88171f4e0cdc35e45c3809238cc7ab8e2f0b861ef42d1cdff1972354c71a85411a7a38dc2e985a30d7222e401b460388d23e6a2e1ce3511321244718850b2352389217ac225066e256a05ac0b5071d0b2e19d82f5044e0b2c06242a38546300c92545a385320a8c3a48dd48a9b38442d1854d0b8517b66b085ec8a9b0e142a685ed866e35ba2e1c5c30b45175e66181851c6d170e19b815e8b47168c2e1800682af32140ab833b0349174e6a98e2d0c2638ba01bcd53006e37522d1ce11070a168c2d485c3817e2f6a2d4c3d71add168e71785a905ba0b5c2d145a9870a15346b745a3870a38cc61f859b9c6e293c8e7457195b61c143358e36818f1c6c063454d94b647120e9cd610c4506760e990b7033a0832136c4710c5d0946136825087b715341ee83db1d49153668083d919f9152e6b48d4f08d2387229cc62b0ce22b9226fc4df1be914a614b8293063a4772281cdef1a9611442348e9e8a031a2c63d827715b513e600e88a88523449c222829089af309c6b4872e891f08a417a44858c8e44e43038484890314cc302860925e90e5e8ef83970c8111f64ad914f18c5108634f8420877f0efc0478cf288d717c4967418588d606148308d78830b01fc27f818488d7116c2c485910cfa19dc03f8241031608a4280446783162f6a22dc681017e223416b912c886710cc4fa443d81862172218c29d00922aca0c2c54d16d6489c0c285928427084c6a6440d8b861c242f6437d9972387c9398d5284030b2c52a41c78b862c2a0b9c5c5109500a69a382dd027e27d4120934704022d3415d934711460df4830817d0c460b7438b8007003a00a44519061268e0aec31182dd0e2e1b4c4a3875904ee2b32014c02921361a22014c0070d9218cc31c850300522be40e3817284034d1c100437d98ce18f2100c2fd138a2a3c0e480a1105e2c9416e8623057609040038aa501be319c03e820085fb406c5a442a58012175a13cc0090f31082e247846a840b00244cc41cf839e37520eacd69186d06e67178cb91aa638dc71988071b4d05460048150833b22ac47d419b8d5e18620c9c5e126cd06162f982fc82634d1c31e4119a0362c1a06cc07b00fa036206ac22b1176221a063cc830be902fe288823b066e1c6c16b82d105ba01fc08c80bf018e030c42792210012) (ReplayFast.packedGroup 6 0x7ec0fec0051b7e38cc71a857d0aaa156c87d8da683f74ef41aa87a3103636fc7e38e3483cf225c6ea41e3943619c471741dd80861a0a0e8c34f0009073e52d89da839b001450d41c184c2237413b8c8702160aba0d9c9bd16fd05fe67a83fd19ed057631e918f09fe1fbc105412f961e098c6a582691b9904ae1ea93bb07a6310472683491ab9004616e812b1cbe01fc27f812f01ee057c4de8045070a2c8c34585510021055e08f8c2f1aad004627f87170022090422a8a78825f01fc09781570d16154423384ff0b4a00420abc07f027e04bc025812b09fe153c2c48385213e3fec3bf80b11ace0e9c1d4864d0f6e21b431a843f0d1104be332812f009604fc3458509051a188a097d09f038204fc03f8987070a1a2c864812707e904ae095804b00121a0c09786650d1504be095810b0012012c16d8136825701fc62c812b0aa2182409782db182e31248eb8b57004e0ebc61e867e825f04ac3048c5902b626f453a88930c6104ae4ce8c59024e0b6c7f18d3b005301fc014412785ba19943458551024e1a2c03f84ff0c46004414686d31569049e3458551209e23cc0af8381008a0dec1b08127097e181c088412797c21a2c7c4813f268e4a24311412398b631a2090d3bf04c22fdc26b41098a96272470a410599c638d41f28e30820337fc6a98e351b7e38dc35c859908e216da07cc34f1dd215242a281851e7d03a63368a1a81b7285c2d78a56815f1ab405782ef052903163378a1a80e70a2c322401f803e005435e4051821a0ddc836401f9c6a38440028015016e338c062804b0aa20d84712801f006a03e42a0857300da0e3c05b80c5009615441b090c9077a318c6ff8a2d01b63754039810101d20142080c0850b2e16e46978817062e0c443bd8f9d02025114716849b238d01ce042803524a61cdc39c8f9d0e625114039849b00a6471c072c6a71b4d01466ea8085006a43241de80e523ca1cdc7ce8051288a126c24f91c71c5903966ea86b50d6243241de85510d5e0c5c18880e50f7e1e040808e2d224e07d48ef4101820a0922072c5df17ca02142cb8541288a491424d8403238e1f1471686ed0aae10b2028c0e517ca021401a8f9d288a491424d8403238e1f24716872b00a228e205bc3ed0405007e080801f016e016a080c0f90ae61abc0258551219247845168361077a040470f838f00b6318c09081231c4a073c0848dd482471544893837b23bd04860aa8f748213338c2cb8559068215047178e2d08ea18042168803100a0c4439b87ad123a4792080c381197103e6084812101f204041bf8eb70d723c1a080c1011d81048679f837f1e09042671a80db01f2007c02d838502031ae47a040f9830a38ca06dc36300da0e3c0c280c59bfe02de35c8e36816b03e433d40a592b64bf463140799ac236fa035d0150456078a00ace11000a0054717806b0cd201e4052828d2242081460540a5a15a012c00480a5040a04dc920810906fe31ec03081c2814b19a40e8804b050e31ec2a7837f1ace49043f7916d0a66422c1d28d61025d01e60358079050e0a3463d8565070a057203cc04b00121e640358669026e042403c837f215e029405a8c7b0386101c06e40b58c8a1b3c29d40a5a15e002480a8c4d0816070c59e4079809600243cc807900d619a4052855f0a162182052c669014a42842888346814b0e3c0aa8c7a80f3153c2a880a50a0101ae025806b00f20a1c1028009026e40540588a1b016a0b54a18838e816b15bc5bd90031ef501e60358a1b009601e41468009213e142203cc68b128e1574694406f8d462382035c05d02aa01ac1c28a1b0d16302400485510c921bc405887f712b101ae0aa828d070a0e3200ac0051c2238bc6d3806f002a01e4143806a80f302d40378d0d0ab6072c10280b70cd638b471a8345089e17f403c91511026165c4118e25175a2ec471885ab07ce046205bc06f1c6d01ae345806a816b005471940ab80fe2262037c015015601bc1c740ab851a15444228205015605546f5406f80960a342a88845040a02ac6f5807f001213fc03740ab857a369c6ea8e2d053607743288e1e8107150471a406f826e02c4013810905ba48cc43f864709ba1b3c001853680d32fe47ed401b80960d2a00ac3370cc90016708800501060cdc0028e110036020c22d8e3700d2081400d80831c5e116c025800900de21c489d904b0efa06cc00a406f8036020c71a8dff0d7201a422d854f0676146c05f901b05a24b3c4928a2915b901a616b80828037006c0aa808280373d5c00d931b071d006e0418f570456006c6ff8287001202c200dc0831eae01bc0418f57060a02d400d804b01560a2c8648205071e31dc98d81e700d215bc8018107195902d60a88c62815732e47198e37060a28a47ab8d0d1c6a37543fe86b9015602d46df85990bfe205c418812b0af218a205ac3bd1c6a089461482ab1c4a0f44671808d02ad02ae71a86b91baa073c182826b1b7e08943e88e1f00aa156432f85950b2e1e7471292011a86307c16f8e3107f62f5c18d836c8107199400d804b198635bc1c0805d00fe002409a80ab010602d42a890c90d062a1c2d48f75045608942838b230116236c108818b0ece19048858a96816b0174004814f00fe1f8c0eb806d0d1631ec4508bf3006222042bf8211151a27944d481c920421cfc3b890d114c6))))) (q (q (q (ReplayFast.packedGroup 6 0x10645978a3507b24c24593405997923224040823f00b208ec1eb90fb21fe14b40f68a5c80b308ec74d80a5077a0024040851100b244f455b40a58102144411f84ff019e01f405280d501b22f2438d823b18e20cac012841507ae0824072800901664f3c32282670bdd039602c8a2e81b31c6c01284cc81ab01f403d8009047e13fc4de880e819f033c00480810a2208fc27f807b00fa02943e389bd19f637bc0598bc91176036437f8027206a13b427185ef0886140c18f8a64819f24b40048de512aa0462062c267159902d61de8082814b002403d81b2810708fc1df8a5919e50206004812c8047008c4dd829480f3220436284b080e70b9c4144057808635b202ac33b05ae0b4446c4015817e005471980551bd6061471b8e2f0b22031202ac05500e64f54638823f000e01043d98b891bd6015c0c28e37000a0d3c717866f0b2217cc2f880f911ba354c1a68cbd15b613ac07e81ce80e708fc27f80070252010405a808d11c5015e00a8e3280ab02fc80d8a1700ae015466140579bd6406c50b8005069e08ec53085f1030a1c6c11f8057274a38d40eb84a921ee07045458a6d019e50541c983c9250a0fcc5424057a036285c11d90ff0b222a8416182c514ee29b46388a3f14b5015638d85f50fc602fc6b7401f89fe24c48799284802b007c02b80151aa60014708808119c604a465c80350476020c2ee8073020a317c06a84a7101a38b41a281030fb236fc21d805500a60292039c01f00ae00140408ce3025232e401a823b1c6a020c2ee80d51022206c7e38dbf1ac2039202bc01f010204a465c8ce31c6a17743c1845710f601e46d3401f8102338c2b98129197200d471a80830bba318c6ff801f1aa60604039878304da2e4422b8e3710421ea46d38519123e330c192800d00ae38b2039c0050102338c0948cb9006a08ec04185dd01aa2054399807301cb1b8c6d34073800a00d498d8fd71c3d007e2b9808118c6338c03983bd0f0631048648005003e11bc50e40738102318c11d8e35010617740398005003e145440c872301ab484427280a59c3e4c6c6d340738ae637fc0408c6319c604a465c80351c6a020c2ee883f10421e8c28c881b123e194c29f8515198619a471b86af00e502060408d5302a231c405280811aa608fc5e340a58ae602046a980a5002a0d3c1c840a58ae602046a981511986029406a83bd03f6432470840d58ae602046a981511986029465c8e35010608fc2ee80d501ca03a4274895a81d314542dc801f0a322442072c5730bba207c40c87a70e464bbc2898e110cd22e6c32240d5814a37fc0408d531c6a020c2ee8261050a375406a8dbf12b6166490f881710323e643bd8723120607fa06ac23f09d102962b980811aa605446f58b8b1c6e1a1c07440819c6a15cc11f85dd0236020405280e51c2200fc06a83bd07d638942cb8821020209240cb410191fa0d9c063895a81ab08fc2b9811b010202940728e11007e177442a884f2612065c0da80f51f12256c06a8100832f15cc65c823f0236020405280e51c2200fc04185dd1b4e3d5c37140d58186065c56780d517c5015e02b8a3a81cb15cc024889907da478442a92fd149e38bc2d181b8814b020408d8573047e0294708889923c207f2052c0e50ae637ac04080830bba00fc05283bd17221e84391824a814b0d3c0208e35047e17745c0930925fa243c6de80a5104103962b98deb1986072a040c11b01061774718820f0c2e0204708803f08da0d5c3d487a10e6a1c8c0728deb048209442eb8c8d06f909462ee8573010638c40408e1108da00fc1ab87a10e4603946f5824b93c609062b9824081cb039471680811c22020c71a83df047e092c65c848d02fa0c92125c5730bba115c6d38249938206d62e585cf08b1039671880811c2211b401f808306ae1e8c40d87a10e4638d41ef820f0bba039429181b50b9e4dac6df921f08fa0cdc2b980830bba37ac00387e30483369c66284e4836b15cc4e040e58c0e15cc2d984d51f12477a040c5731c62083c2a880810c0e16cc0da40818ae638c471a823f092238941e68597069e001404185dd1c5a0204406921109ca039470f4081893a3e748f3839d1b7e0204063420f9c6a020c11f85dd1c6e09047088491041e3892120ce37023600fc21787250b320984527933d091236fa107c6b70b2e0f3421785b5000a20643918513040719ac71741fd852e27e20fdc34f1c6a08fc487834907bd078e2b982bd0ce249bc50d41cb857a15cc5c5926f03c504a609483851c220614774823b0bba338c71a8e37188205e43d287a31046206c7e3853f1b7e37fc0e58e2f1bd60e14708866f08ca2e7c6ea85f10be60b9c467809111762de20e5cdbf02520e1462081851c6e38d4708823b19c638bc0aa81531ad2354c1288dd505ce083c4598118825302fc67181290f0604a40028e11077a2e2c9378a1b135631ea094c23b0bba338c0fd812918c638cc3ec85ed1ac2369c0e5855b123e38444968e351c4a15041a1859709ca203440185f7171612ac1ad85b282532e2c9f985dd03fa00f49de83550f46206c7198e351bd620843f885150a32389435781290ca641642f68d6f0cd219b48e290fb1c6e092c38a41fd8bba38440028e331c6a15040fe88190e4648441c08e1e83fb38d47e587d91c4907ee11d85dd19c607ec01e81fc83f7) (ReplayFast.packedGroup 6 0x4d8c46e801500ee0ef471b8d531c5e258c33780fd020641041e58e2d0bee482203cc1430b1a00b411d8c711ff6056c03c807b070649048b681ad049100b6034802d017e07b41c189bd208d0bae1758bcc85eb513497840b587b624b2016c71b07a600b40218d0a805b17342fa81850b1a161c01083d300120cdc003838304f2320469282f506ee00b405a832e87a702fc63843cd87e6025c5b343c986560f2419b813f0c890f2605f8058842b36cc10a8cd8877f1c3487c875e876b300448743af929a254a1d4c9711476256c536407f9682323a028cb4100a101e603f8078825701fc095401f80fe007a1d0c07f1955015e5a0805682bb01fc0ae406f968201ba1cec07f08790e665a08484871b01fc98f400f9682003a098c07f02610b8e5a082e286d72d041b5418b80fe062a1bec07f11ed06ae5a081aa81672d040594377968223d2053c07f014d0dce03f89a686df2d041d0436d80fe25b21b4cb4111550a8603f82a086cf01fc36541ad968206b21b2c07f13290d8603f879682d301fc0b443559682203a1a6c07f07ed0d2603f8948868b2d0447443439682253a1a0cb411ad50c9603f8c2a864701fc9c4431b96822f2a188cb4109b90c0e5a088c685eb2d045ea42ef80fe187a176c07f0e1d0ba65a0896685c32d0417642db80fe275a16acb4111c108c603f8230859f01fc20b42cb80fe25f2159c07f170d0aae03f8576853b2d04261429b80fe1872148c07f130d0a1603f8a5e84f701fc4ee426f96822632136c07f109d06de5a081b684d72d045af401380fe004a131c07f0bd5097603f928484a301fc3b1424b80fe27ca124cb4112f1090603f863c847f01fc26c420f96822c8a104cb41126507fe03f882683fb2d0447141fb80fe24520f7cb4110d9079603f887c83af01fc5db41d396820e620e7cb412131072e5a086a283832d043e341b980fe48820dacb410f8106ce5a087b6832f01fc3d9418180fe4c82096c07f231d030603f80c081c301fc070412980fe26ba018cb410061046603f899a820b01fc4d9410180fe183a07cc07f139903d603f89b681d701fc4dc40e980fe267a072c07f1361038e03f89d281b301fc4e840d5830a1a32069c5b10231033e086858a810b02148f2817d0b2e1e7c3d18f9d10360e74918849b250d031603f8348818702fc837823b016a02fc08780c3056601a2061c0b5030a2e2c05f8e9b0e1a08ec46a80b50d920c8419486d3030a406c01d823f09fe0d940d28d170b9a172c4a180150186105420c83f90e0a412c54b8dee81874f5c2e88066816b02d42f8823b0b3e00ec38680bf18e2418474d8305018a082406180cf146a21dc06a85c704e6034a06ac03b10ee1c344c2819101a72b6c33793ce81870794061852e819f02fc63880c520c2406c05a80150be2167c01d870d0d5e177400383851306033c4c290a3082a33cc5368a311bca2e9c3d1881b0a2a37d2067c0bf2036296c266826714d903162c880b4818740542988f7a816b02fc74d9061047602d40038043047e1c3481b8576816b02fc345859f20c21c3452d84cd04ce11e456d403b80d2033c2c68587016a08fc01d84ff1a0e030c27083ed07d6139c30e92850e1a010436c91810706123448a89890112141c29987ef088603142e7894f1151031611f84ff0e1a43dc4c981850be2167c9df868f20c20312067c0b5047e00ec06183ed250a1c3481b90f909aa0e4450885cb0082245446140b5807613b4034885500b101a605f800680771c3411f84ff1a0e3f5401d818521f100ee11f84ff1a0e3f540c2870d047e13fc68386db10923f5419b8c3b206e02d45c584d50b961d5403492850c3a142c9b88a110f9e034c020839911e61e34498803b019e2b6c5a5815713f9033e0678b2703de143423185ef168a0b146b840d3997e033e5158a4913be047c0338d4a816b1c4c9f99410810705046b0861b0de901c61f788d707f100d6704805b00e20e3c0388e070106337402d8cb11bfe034c6cf83dd0bca2e5405a80350a82033c0758dfd07ce1bea067c7d127a102d60418cdd00e2381c02d8cb11c0a0f946ff838f172a17940698d9f084a1f5439e882b0fa236da041c07100b60e3c05a8082816f01fc8c3408380b632c470180711c0e37fc2f285411c0a0f6404184250fa620546078de3019e15440a88d4d08c60bf411f80d4810701c47038dff0bca016c1c780491c060a7407180b71c0a0f6404180cf1ebe035417e8463089635340288e0081ab3d7c6fe8e031c0a016c1c78049053a4fcc38c8b9b01aa0144700842b162d0146303805081ab016c2d69045097a0b92067ce031bfe38140388e070bca382c36e84610d6e0bf438c8b4c8107380c1ad85510106382a05bc05b071e02d68f080b71c16381c701805b196235344778807216a367c8008dce80e30dfc05a8e051a6a37fc6fd854f1c06016c6588cdd172a033c1f384a708fe47ac7008d4d0206061470580710fbe10d2067c0351bf637f447f8b6d0f5e3ec42ee8d9f27a2074c85040b59c0602d4260861708c21adc36e850b169902d60c28e0a8107118408c408180ca03d202cc059014a0ef4041823f09fe01f405a816d076a00241c289bd19f6203c3cd80b527e605b4040808d01b20c0a05ac059014a0ef4288823f0e3608ec638830500f62f2410480150ebe02d41c281ed0bd6)) (q (ReplayFast.packedGroup 6 0x143a016c01301061c6c2fa85c9005a00ec04981bb0799024e009803b07e6020c38d85f50b9608ec016807b0126230a075c30b0026020c38d85f50b92172c11d802d007632bc005834f07e601f403d809304d6230a052c2bd02bd020e05f86650105028e93894472115020e009803b07f20fcc28885870b1a01e438d80c304760f4c3ec84f30be20e9c1ff84af09d61a94197800715d601fa03cc013017e0ef4052800680b322fc72a401589e62bda009c0bf00f200ec00a802d2036016467c87951792004c332810d0ce21c7a02cc02d002a406c131823b0e3601e402c8bc900260b0c57083d30106001c0a0803b00fa01ec3dd875f0bea16341814059800e00b400a901b00f200ec02c80eb070603d4051817f15fd03ae01d8059002a406c0168263083209ec0754079805a01e400a8511083101e601d818300f20cdc5b7407980f2001a0c1c02d0b7501e600a803b005a16ec03c8591070a06149e7887703064f5c288866f0025060e016801502aa406c1764079807600b42dd8b6f066e00b400a803b0a22098c4f185d080d32554005403b807601a42c88b8b044211dca0b406987a6060c05f803b00d201e42c3858d00b201042f881850be64bc46ac8027011602f452d81c512320cba0c1c069017e01641e9807b0a2200b4020803b25e23564636808b0112023c1de823b0e3617d43af878d0b962df491c891b015608241728c0d164e21820b8ca71040103861d782368127024c07041498032052209ac23100ca0ac40f5402b9a1a4f5c43b802b118a19b4835410d988e0f14675409797b6025c13f80070c12014445a81e6812f014416b828e80a30614004810d012e15448c2813502aa01440ff850d003a0f5a09ac097009615440868009030a0e3c09a828b065a0aac43f85090622400a09ac185012e014458681fe812f06141c88185217e0904086800912e201ec0ee81ff070e0ad476d850d1742117c593855f012e02f41f9409780f6010c0a7800912e2031404b837706fa083c11382aa821b00440c28391217e0e1c03d8bab01a901460c2804b0aa225c4008812702860e5c09a8607238e04340e784e108420e94028807f071d04d6856804b00121a0c7de924106f20e040f483a0824f049c0964101843a1d92075cd410ad64f5a05ac03d19b5015e5ed8d3903ad002e0058de4806f089c02b400b995e37d46f5800b1bde00dc05a83ed01d637c480d83ed07d20e0408081f9082e0e041c2916f22da1bc437b86fd067e0b941ad842d05390406334804522a60d6c0938143287201ec10440eb806e02d41f683850a224fcc02c803b1be20b948b392f0816b0e1401b80b50702406c1b983c31bd102d60228170806f01141c2803701d6040449680b507ba30e41ec4101870219a401b838501d62e2c8b6805927e614446f7804507ce01ec1ad8347086604041df824d07b20d640c182e51a9606b416a410180b214442198101070a04d2075c037070237bc1c2901b03fa050c8b78f8f01d6050c1c084870916197437e916f1f1e01ec0e781ad0b4a26f41b241fd8cd2289409340eb847e0dcc1ee8d40806f37bc075901b006e07f42a883810cd207e41cc9061148107e633481f9024d07f61c08669070a14445c5805922da0d1c0808433026b35040508a96806f037402e8381026a19a41c289ab006e442c1df812784160902075cdef070a2c82005cdf5195e002c6f481fd01d600b41c28b8b24de286c02c8511070237bc00983e706b62d2c8b6807b0202049c1df824d128a2d947538469269a0ddc6a5412793fa35040508aa081d7289411e83e7024e0b3c075423d8a16004409641fd808a08f41f4817182e2023c0fe423d9bd2002e1c285970786291c6f9854107020e4c11e8de70ab2107c2bd87b9101a0e6c390800b100103ae4968b1f160603aa088c05d07fa0e0409a8110836b098419741b380321a2a0a4c623282206d434240a3814609ec1a6406f959a2afc56b814915a500660c2806f000e006416e842a8033061400c867f0d92188a037c6790845006626a8011084a18ec31986391a42413c21783f90c761fdc5f692390c7218cc212863b1a42413c5f687f7003206cc32d907b066a01fc03d83ab00de35f21d5c13d02b500660d9895d241a4ffc00c841b07561ef491c442f8c7206cc539842d80824bc46ac897a885706145f044258da6188a037c4bb00de010c81e441b8cb21e440d9416b828205aa0dec38524dd000e0de8002882f02ec05942b78dde0ada207c009157907f600481fc86df148c1b7440b8dfa195a0d1c0090345102619587111fe9100e00488ea87ff072c43a43fd8a4a2a1a15bc6f9056d0fee30b875a86df14cc1b742ed82120bb21fbc26f12090f960e4870086cb08dc5ed432586ca4fc419282510836132c596410595e604121f0d07b207a221a1edc8df1aad0f6649d89cf12c90d6633a8d131eb619bc7a940a7814e111c54480a101d5092601a8df8827f2f2409f40d58e2e03520f6d18d03fd079e03e807b14b6044c434853c83ab06141c183851c2207b40ea8ee9002a01dc1de936306b21e7c3908e371aa638bc70f81e7049211cc7ee8da683cf0e1470881ed03aa3ba400a8077077a4d8c1ac879f0e4238dc6a98e2f1c3e09246d3888b1c5a11140f38e3684930e1470888af0e8e375414c8b3a83db0e1470881d51bd6) (ReplayFast.packedGroup 6 0xfe8519065021e426a010c00b00d2042405a802100b2033c055402180d202d41c38363021211e4005803f0042094201fc0c5021200fc6af8d5d025617941e78492807f03140848d0f007e3954067c5e504a100fe01f83570f421c8c3d287eb10461a6431682a70bf217ec69185e50bc6179c65e8bfb101203fc2008494818b04246878e451c3239446ad8e5314660f5465e93a127860f2c07e85f7241238f205ac069021211e47088d531c6a38bc002803f18a612ca034c4790d160d3c0e68381001601a4130826700b2051c05585e504a2111409140ab9ab609cc729406980d211e434580ab1ab602d472940ab95b602ac6ae8e55016b11a409840ab85260e042f282510156048a034c4790d16002c7238d5711be39147178adb0bca09441c0804500d202d422e80c51a4a4f3c80d8aa0818b406c09640b5852602ae08b824722de14a2034c293052e27c405581971a76045c123939d22de1aac25e4037a31a07a2005cdeb00da002c6fa83d5018a00dc4de88f300f601f41a78185148e0e1c034807914b6406c107878d029606841108181175d01a6125807d1bea01b400580371a9600fc03480cf081e35643e8836119b60bac05a40cf9bea36d43c38cb4818b00dc03480c50706075414e80ba818b01a46f7868b164204c205ac03f0a921f3201bcdf500d201ec01b806d018a02d40c28a4704a10316005834f018a33ca01bc14f00120d841428079006e4f5a05ac0b500da002c2a4806906a21e8c40d87a510461e7c3eb8df700f6010c6f792310b7a37a428e8377035a189c1a58ded164237348e584750706379a05ac06d0016152403483510f4a208c6fb8def0d5e1ae46f180b5019e1a2c5908adb23920a046e640cf829e01a4036800b069e01dc6f582852036002483f81e8816b37dc036800b0a9201a41a887a50fd637bc310849880d301b40058def08ca37dc0368069019e0a34036800b00f600241bb814f06360d842bf8881016a01e46da8df5020237a2067c06d00d2002c6f7844d019e37b20d0c3871486313a098d01b169502ee80d81e880e31a2c4a3838303aa104c098402d843a01e2010cc551c35005e1958711081200b436188711ede0ecc6218021002e023c152402d88120cac74d802d072a41f434d81a1035227c405d800900e2340c17441a98c462dcc370828b22410686195911f20fa10243888865096a06a2062c34f018900160d08e1113e202f40ea8e331c6e06847088e2f0cd6354c2348e35000a150c71283811c3e491c40688130fae208c8f982ab1baa02ac71886b711a6145c71682610dc906860d080bd1c6e07541018e32834302f46a98e37112a1e94411847126c60d3c0ea8e331c6a013c0d085170d7237fc19b8d6f14b6290a027c04f11b903161da80c507bd0aae02d8a4f19210a9e13992170cda2f3a150c3290a160c9c0d1c1a303d10a768c6807884f70cdc03c82d7082207f410083150069094e1f981fe847f08d40964233993604a2069c0d304a107e668d8c6681ab196c06a88cc834707e42688200826700240ad40b785ae04ca04cc26100cd025e2088078805b4184013c185004e025c27683eb07ce138480d86c70d9a1b4c00c8079005a026442e89e520de42fc612823f14da176420382f7155d026604b802700321b3436384e100f2026494790591906503c29b81990ccd00b689c802d16de026494790b71906226ca0785370c1a199a016ca97281e050c38183ba804f02dc04b83e709da0fac270901b0d8e1b4c260801922720e4c0168b6f13ca0f945478a6d1536009c4df918d034629fc240907104a6349a0d1d18b0e9e40ba013c3bb047e22c4013832d251a28ea05bc09707ce0e2a04bc6cd0da6025c7fa8c6d030a025c00c829d22721b343698ff520361b1c15083b7054e14dc13d81a3016e08cc1b88b6f0cce416454985390739068e63181a284f711fc13d42a7876201e2129c25300fd0a8601383ad24760cb494681ff19c628ec150429d8d9a1b4c04b8ff518da1b4c36686c72036025c7fa863f0c6e0a74616856721250a765b7827b8466068e1a68ce2812f418400c91390da64a6c7f9901b034613c2009c013012d0146009805080af004c02b426b80260c92082c0130209098e00983a883db004c0f64011802600420aec01302b900a6009802884a3004c17e4131802604c203bc01300ed092e00984da824f004c09340b9802602e2120c013054d08fe009837c847b004c9f8423b8026243211bc0130a4d08d600982ee8467004c16d423180262cca110c0131631082e00982ca8413004c1594201802609420ffc01312e107f6009876e83f3004c12541eb802622320f4c0130481079e00981fe83c7004c6b241d78026075a0eec0130dd5073e0098232838b004c80940b7802602da096c013025906f600985da8307004c59a417f802627ea086c01316b503e600980f881eb004c56c40e38026038a075c01315f5031e00989ea8187004c5b040bf80262bba04ac0131405024e0098a008107004c5b1407980262f6a01dc59f0e220b443ac402d9a4a4a3a009c0c3017e001c075901b0026020c38d85f504762e2c03c803b173a00b41ad81bd070203d404980c7046a1f649bc809507ea0f4c8b6850709e60b9c18e85d504ce292c2f7850c81eb020c5c58a171aea1432049c083171600ec9e785d103c6))) (q (q (ReplayFast.packedGroup 6 0xc7419485810062012c83f402b9136014402380552036027415e8b1316de0204083850f073e04dc01989a5251200ac202809680a3022c0288059008e226c02a83f927aa025c80d8064812f01545b783370672027400b80c50216064202cc59d0ad20162032c89b00aa2dbc19b8339033e21dc0238281065230142798235095e12b41d2812d00ca133c0f785831861022e028804711360d741f383e911822dbc04e93d504f20af40c882a1002d014644d805527aa406c02840478116011c0c2889b012e0cdc0038a9500be02742878671014602e4053913b0da633b4674909501a5028e19383c8812f01e4115822d11362dbc0478a9518da09b402a800711da0cec07084b5169e069a045c079045608b4023818511361c5c04582bd066e19fc33c809d02a212d40478c6d02ce2d3c846408b800e017460440478146023c636826d13e2022c04b8553008e0cdc19d88ed00f21684621822d06862d3c0b740478146023c0608047152a057a04bcc6d152a15940ee80611eda059c15480068117028c04780c1008e09b463681b9012e358c311851b0115025e051808f0182011c63681b91136213405280170a6a023c06080470372079419b8096814b028ca108c6c8147226c05280a316de0ce443b809d0a1e19b415e8079045a08ac08380c5064e0ca405c884d2166032a05cc0a7017233b2065c09d057a41ec5898349046e33b2062c09d057a2dbc00b82af0321029644d809d057a01dc00340a39136027415e887716de171c13980170526028c2b2807900c20ce418e822d02261a3c20584b50781028e44d809d057a008444d80a5013b2dbc1828a34812f0984133825b15720ee2045c339064e005c1578266810308ac03c405582a202f4003404f85ae005a012c02502da06ec148808b25e24112012c04f00aa020401286ef081e0c02040c055009e001c0df8869060101560278007018a025c18e838d0112059c2838645002e099c01081eb14e9013e02780a905360b5c1688151002e020419b885f0c22321402a408185ae0314051404f818a025c04e831f09de0024260804f03ee0b5c00b901b05a20cec0408c850192114c4bb83f711f6185c22d82ff0d22032c11d8237142e295c35f83150431032e0e293c48193089c03c404f85ae031418f91930dde1be448482f7012e16fc03c80df002e0024322804f0412075c10083151c15031616e8717004a001c0df80b5831601e2055c271052e005a051c645012f0c8435087110dae028c04b906e814705a48c4409786421a8481587110dae06148f080a9072102361f8801680eb107438384d306320c1c41688510dd1005e80d801680c7413c0c2855c802f023400b8aab0c46025a00bc08d00c62b745368075057a03d400b81290b8a032c69690d522ca209456089e90ee20cf40b690290dde44c204bcadb011a29b407a806315ba16bc03a82bd002e04a45158d370bd220940a0878f067a1bc48328d8704560894121816702c2025c560847b106e27a44358ad6812f0c3c8d5408d80ea023404b8a2b1a6e002452d4097811a29b407a806315ba16bc3838075002e04a44f48233039221ac888882f15ae2aac564931701be28ac0b381411a6d02361828a6d01ea018c56e80170252028c560831f0466025c04640a394da03d400b806315ba435455582df065e1a54182812901ea005c03a8a6d00c62b7404b808d013a0af415d812503f213040e38ac8811b0234077409780ea0af4185408d8b5e1d043b6821a80c729b403a82bd01ea005c0948e9b0e2227a411981c9011a0c140318163012e0064003855d0daa01b426090ce812f02340318a6d060a28ac0948075057a3a6c4f481c9046603d400b8d37012e03c407780c900da22ec0c78ce2812f058c3a087510312046c52d408d80ea0af4837407594da03d400b8a2b00ea01bc19b895b18c6078c0468e351eae16bc22d88a515b901d60378337145601b407a801702520b74168807915b615e403a8ac9081a03cc41681c90e8a27a4077809d01f501d606f88fb06d2319a037c00b000d005e03781fd012e005c56d806f03fa082c03a839f01461fe4055807500de07f405187f50eee503c9f18aab145605cc55f40ab85ba2b4c014875715ae188c15d813f060a2afc4f48333027607240b284c701ce1caa051c01715b601bc0fe820b073e2b5c1c980ab098a01bc0fe820b073e2b5c1c9801715b602ac56e86930942028c56640ab8c46052403184c12315028e213842908722b4a03ac12900df005c9a38ada802f406c00b820b03fa439c03c4017a036005c3348acd03fa503c555820b06e24b941b7814322ae49049f1836b14562e8c37e80a3157e0e1c0ec8ccd1cc1005e80d8ad315ae082c38486690bde2b34214806f0c2e4d3456e8711002e167c4f48ac1098e088c2e085e108823d1a037d01b159a19a42f78ad30c9e2b5c105870900de005c56e81b1285216bc536401786562b1c27686c30d36005c89083ee80df406c56686690bde2b4c3278ad70e1227a4263807515ba01bc055885b04461fcc2f1883c8157406c5698ad7159a10a433485ef15821e242cf851f1e8d01be80d8ad715a619a42f78acd13d201d456e864f0e1217942f0867309fa210c56087e5033201ba03ac4c70c9e1c2433486af036219142799429193a064a02cc22d0379014e0ed805300e9) (ReplayFast.packedGroup 6 0x2840e4817d006216bc38381a3220d00c600c802100da02840e4817d0306033407687410ea2068c86c402180420b7c0254021808e00640508001039205f401f80790bb20bd402480311a820c6457180210af22d92024c04914ad011e1c1829c807f020c0758319004a00dc18e8cdc806f020c0008017006e030c310824b00620614677403780e2092c018c2cd1a8100860be82d900620cdc0548cdc80330064050817d0e22167c01f80211ede1b5c01b805516de024417c8506806f02ac01980c901522dba010c59f06520cdc00b8067008e0084030901700ca07541c18ac3006e01e2033c329002e0cdc3888055146201cc02c9170807f342c00c859f1ede001c00f8b6f00aa4404019401f8e221b5c34d869d1ede21c42cf809105f2070c0344019810a0cdc0008185000e002c050801f1a8202143698019065200fc033401f810a342c830801702fa097414d86c90da60064054804103a602f452d800b003e2fbc04c8157131d02160c2817d010a418400b8087015241ba043c3131c0e05f40008007275a32c403c8151043a353408e8053010e0962045c95b037e021e1b68390810b02848308e2b002d02060508ce280eb020c18c80a102fa08f43a9810c801b00240064059802e0004851814102d6125c087829b00b101c628d800f800e06142c78065070601dc03a800f002e01c40ea8121017501c600b804300f6053c03883f302ea15fc4738f6880e3010c46d81ad11ce09dc0d780ba801f06144a3806300ee163c032807107e6105c0208d590b4e003a038c07100f60dda03ac36f001d01c60c2838300ca0dec4de866300e101a601984530b3e3f94057801680cb0194332901b06fe153c03c83370a3646340ee81d702ba0954012885c80cb199428d866508b6153c1c2846b066e0cec16b82d112ea28a400b406187b637ba02fd18d03ad017655082c5142d00f63d4873d007a021202cc8770b8e09cc9eb40518076217a025c04500f101262d7807901d2028403a886b105e28f452890e7148901160008f2a80630c4c00b402b81b216bc07c400d804a1e6a000d01b03c6003404e8001279e19c433780308003012c19b80070002012c19b8051005604441c2806880570034024802b07e500c643b81850a1d0006040800d03c60144025833700560004479809a8003017c00681e300a20184043803100022d2a018c00d03c601442e3805904c2040c9118079045a00340f180510b8e0164025831d06720cdc02483bd00ba077c0f08045008e21dc089840b07823edc01881a502f613ec1af81ca808b00340f180510b8e012c19b805900920ef401581850506143c589828909f6154402281aa80bb01e4116800d03c6014402c804b063a0ca419c833716f2011c0c28b1300ba0cfc83d86f70a421a34126406180be00340f180510b8e027402c826100c20b243c5874b010d0186028800d0002286a02fc1e3001a01442e3804b010e114402f4059802e014402581e3001a0cdc19c8061013a171c132827300b221dc368822b189101860258337002e01440f1800d013a171c132827300b221dc30482ad262a02040b34059842a137a028c04b066e0144021800680a3012c19b805103c60124006802b00c2022c43f806500b1022e00681e30096014404e8337002e09e40c84065a272157c13c932905c1018619c833700c60d4c06a8059866e41ec171405180960c9c1438079003a001a025c1e3001a2dba024c0490fa200ac0254049801a01240288d2503fe318a028c049001a00ac0288210809300ac024804b8096014606e81fe809700349ea4049844a34944b588cf039e0ce409a84aa801b012402581852162003402a8339066e01e40038c09045a010429b819714b60f8428285211655003600680790456012c19d822d0a6e014408a8049030a2404168800c80a309fc068400d804a4ae4025805500c2182402c818500922f740128b830f0e084c02883bd119620fc3d4872d00ca0984006817d0536097c14c81f3058d0196012928d23ae0a6c10f8c8a80c30a3c097801680b3009402a804b00ba188c03c906f0456056c52d8ca116ba0a3c38a4051a05a009402a804b005606e4636826d00f20ff41a0825f13860a3c131404980920144816805500964784015815f20de23cc52d89bd0fc615ac1c08111031a12e44e186df04d6256a028c0490096154419d8079045a14dc311872880930cdc0258c7500f2406c024800701660072025c02b00f2078c02a8025045a08ac01983370672011c20581a502261a3c15683c1032a15fc0258c6d06460fba025c2f1032d011e1498267002d00ce055833b00c100ae0238033011e00ac02e92f1008201e413781c10456059a015c079045608b40198025008e0fa4015889b009601443c3833b00b20b44480406188a605c400b4059830a159422982a3052a005a028c89b0066011c02c807907d6142c1f4802b066e352c6f28df108da014202cc95b066e37aa028c1e9094a2a92025c2bd000d00ce44d809d057a00ac019908f27aa01e42528a831db62c4c80d81ec8067226c04e82bd00562dbc03c833927aa4f3c80d805d02b6296c0a18455154a049a015c0471136014480d805516de0ce401581850aca01e4030822d231a041c062837f00120ca483f402b8012011c02883a31136406c02a8b6f0102041c03f839f0056)) (q (ReplayFast.packedGroup 6 0x6e024804713c1005e0078013002200040028007001601ec00a8a1b057e005c74d871120de00bc4f680590096428a00bca05008e2bc200ac00700fa00140388623027e02d40d9805b0369004680d8005002a005c00380110495005e00a800f00260014003824b001601ec15f8017027e011c05f4017812601c404987fb018d0056357800f000a16bc003807b00be391c00d80170c42005200dc005001204cc006804709be04f40104017801e001c03e8013000a06d402d80b513f9005672a8df5030a0182007d01b001e1c02008c2c50015003e0088003030a001419b800f15463dbc2cf8a7f00320b4401d800914ee27941228309053d00460088005000e01740054011801e00140388003000e06cc3fd800b143a0afc53d400f800a003c0088015000606140f582d1002e00dc42f800913ca0c5c70586211541005e0018185000a055402b8a4e802b00b40028007001600d403d807d14b6050419e804700aa1bc44f282b9028a0c5c2b588db0492337404f803e8023188c007c00f066e1abc0028007001600d403d8a5b0282011c01182b7009a06d2007c3370d5e001415d813f00c606d400380b5009a032401e4005809e406c0028007008201ec0088065030a003c03b801514b6011200ac05500a100460008041000e01fc03e80390062002c008801b002a143459780170056004c033401b8496286c00d867101b6394200dc0330495001600d8065030a001c03b8057008201fc0ea800511b60fca00dc0310035005601c80070012141c00e81770029006e0038241142e00e40088aa10af211e4005807d00f60b0c53b808d14b60d5453e801b1c0d00465f087170c4607d4008893f005200941e3406782fe27fc4fe85af00c319c4728405180a20fca02fc5af062a3822012c02500361a2a02cc26100b1016e63980788077098401d405384c2125a00bc0b7002d01461bb8016809b26b403c401d803a01e2025c261105101261308448808f0d0403c404593b6005a021c2610c1901065758016807b098411c403980f222d400b403784c22d5a01ac261082900c68308016804f035c03c4025850e005a010c26104ad006e1468016803309847b780508007013c001801906760cdc130815502a60b4407b807d031a100c0068079068a13b411784770eb2217a00cc0030152000c027826102aa0cdc00c801b0ee60b740109139033900860018337009e0064168826102aa006c42f802100f1006e5b789e512e60b741038261004a047c6ae8ccf1a9e351c0cd801a804b308c1204019809e000c00c80030ee60e0419b804f04c205540a982dd00fe009c2a8839922720094609820c804f000c02d804f02aa217c5278b37004e045c2f2812304a1006680d833700b60e045b7807913ca017c18b81d100322872001c04f00060cdc0188035071e00e41c8838f20360024218855106ea009451d803703cd00e67f68eda806b0cdc001800906760b440214031866e03ec001402784ea395200dc3e32731000e16e80450676013c130801b004e0e4489c887f040a14ec058823100060e3a013c0390036011423b86c7009e0984013913b22720b4419d8337006a08740188151007a285c18989de807b22dc9e28b0116ea132454b83d1036e15449d7803d02f1006e0228337006a010403c82d106760cdc027826100363dbc2cf803b177a0c3200dc151009e098429593c5177a2d0c2648b01124a45c400d8aa704520b7c9d7903f0b09011619d8337006a013c130910105a241140218c49006e01e410e80310a5641dc186404382b204f48229101009e098442f84530c2208a403c4039807200d403c82d1066e013c130821d006205440218e4b1602061c2644039806a013c01c8078806f00dc9d64039866e098410e80310072010e2958789061900e688082610c1a0cdc01c8c49006f283c5138269006d00e60ac813d208a4404130860d06760cdc68f845304521842018d3ad049232c401c803080834eb45d98a1a806b013c130803507220b4403580b0806b013c0208337006901061699140807f38246db87651bf900d60008261208a056416880f712be211c802822505f6283c01a824113ca0c342bc814c806f329c0f88d448067348c71740319c0e32c40298d9e804b188c970400f801e07aa011c04304f1008611382f311f5006689d8a168027004c00380190026008401280a10002072401180650992012412540238032004c0108025066e2dbc03c802320b2011412940238042004c1c8817d0032009419b8b6f06760e2428d818503ba07ac03c80c9004609f410b800116ee08fc83f8a20804708a402684530066005c1f882950046123c241824f13010096012805500620e441c480790ac601145df4031800e27c413d40218102004c6858025004201c40ee929512b5008604080131a1605f404540138042004c0508ce30062004c0368019014207240be802500824bc40fd8089006e2bf459c833102c60334056813902cd00de05080ef0e8a20b4000817d258201e42e08366806301b4050801301de1d043a88019000207240be8183019a01d46718c6d004a010497880eb21b201e426083670df2459a009c0190142008410081ff063200c40828025007e00dc18e885d00b62dbc009821712820fec128403f804200c408280250032080405085af19d900c600c80210402) (q (ReplayFast.packedGroup 3 0xcdc009800700120252008c00f0002000c0c28005066e0c5447c400da036003c0008003030a001419b8009001e000419b8005000e004c02f89fe8017406c005800f0002146c00980070125002e80d8005001e000419b800300be061428d8013000e2814004c019003e05445b7400780020b44001851b03d606140028337001200348fc885e80030054037800f0016000400282c1058a04640038a5b2146010c03e807b00210056037800f001600040028015000e286c03e807b057e039452d90a30086004601388e68017406c00780130022000400280170cd2001c00582c1058a01ec00d8e9b005e276452d814100a5) (ReplayFast.packedGroup 1 0x480d80028003001c000800f0a36001419b805f0022038a001c00f0002000c0c28005066e002406c8007a036002c008800d001e00040018185000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31678 : (runProg 6 (evenMask 217) (s31678,get4 s31678 0) p31678).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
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
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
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
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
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
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h48 h76 h82 h84 h86 h88 h96 h100 h104 h106 h108 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s31678 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1063,Z5190,Z1063,Z1063⟩,⟨Z2001,(R (R Z6231 u18 18) u82 82),Z2001,Z2001⟩,⟨(R u49 Z2932 49),(R (R Z7242 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z194,Z4142,Z194,Z194⟩,⟨Z1320,(R Z5361 u86 86),Z1320,Z1320⟩,⟨Z2231,Z6660,Z2231,Z2231⟩,⟨Z3112,Z7642,Z3112,Z3112⟩⟩,⟨⟨(R u1 Z414 1),Z4412,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1497 u95 95),Z5793,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6980 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7774 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z688,(R Z4716 u48 48),Z688,Z688⟩,⟨(R u100 Z1848 100),(R (R Z6036 u18 18) u82 82),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2672 u36 36),Z7144,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1153 u24 24),(R Z5223 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2052 u36 36) u48 48),Z6448,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨Z2978,(R (R (R Z7260 u18 18) u82 82) u108 108),Z2978,Z2978⟩⟩,⟨⟨Z261,(R Z4220 u84 84),Z261,Z261⟩,⟨Z1366,(R (R Z5413 u48 48) u86 86),Z1366,Z1366⟩,⟨Z2316,(R Z6703 u118 118),Z2316,Z2316⟩,⟨(R u127 Z3154 127),(R Z7678 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4478,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u96 Z1530 96),Z5816,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2525 113),(R Z7009 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,(R (R Z7810 u108 108) u118 118),Z3318,Z3318⟩⟩,⟨⟨Z717,(R Z4785 u86 86),Z717,Z717⟩,⟨Z1900,(R (R Z6104 u18 18) u82 82),Z1900,Z1900⟩,⟨(R u113 Z2743 113),(R (R Z7178 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5283 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2130 u106 106),(R Z6551 u108 108),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3012 u106 106),(R (R Z7282 u18 18) u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4298 u48 48) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1398,(R Z5528 u48 48),Z1398,Z1398⟩,⟨Z2348,(R (R (R Z6762 u18 18) u82 82) u118 118),Z2348,Z2348⟩,⟨Z3199,(R Z7715 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4608 u48 48),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5840 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2542 49),Z7033,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3393,(R Z7831 u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z751 79),(R Z4879 u48 48),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1926,Z6159,Z1926,Z1926⟩,⟨Z2806,(R (R Z7196 u18 18) u82 82),Z2806,Z2806⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3994,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1288,(R (R Z5323 u48 48) u86 86),Z1288,Z1288⟩,⟨Z2148,(R Z6611 u108 108),Z2148,Z2148⟩,⟨(R u127 Z3061 127),Z7361,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z349,Z4358,Z349,Z349⟩,⟨Z1452,(R Z5621 u48 48),Z1452,Z1452⟩,⟨Z2382,(R (R Z6908 u18 18) u82 82),Z2382,Z2382⟩,⟨(R u63 Z3232 63),Z7744,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z618,(R Z4664 u106 106),Z618,Z618⟩,⟨(R Z1763 u106 106),(R Z5869 u48 48),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2622 113),Z7058,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3505⟩,⟨⟨Z961,(R Z5072 u84 84),Z961,Z961⟩,⟨Z1942,(R (R Z6203 u18 18) u82 82),Z1942,Z1942⟩,⟨Z2862,(R (R Z7226 u18 18) u82 82),Z2862,Z2862⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3773,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1071 u86 86),(R (R Z5194 u84 84) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2019,Z6283,Z2019,Z2019⟩,⟨(R u113 Z2947 113),(R (R (R Z7246 u18 18) u82 82) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4164 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1327,(R Z5388 u86 86),Z1327,Z1327⟩,⟨(R Z2238 u108 108),Z6672,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3120 u108 108),(R Z7647 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4424,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1506,(R Z5799 u106 106),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6985 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),Z7783,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z692,Z4726,Z692,Z692⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6072,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u100 Z2681 100),Z7159,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1159 88),(R Z5230 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2084,Z6504,Z2084,Z2084⟩,⟨Z2987,(R (R Z7269 u18 18) u82 82),Z2987,Z2987⟩⟩,⟨⟨Z268,(R (R Z4240 u48 48) u84 84),Z268,Z268⟩,⟨Z1375,(R Z5424 u106 106),Z1375,Z1375⟩,⟨Z2327,(R (R Z6748 u18 18) u82 82),Z2327,Z2327⟩,⟨(R u127 Z3165 127),(R Z7687 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z484,(R Z4498 u48 48),Z484,Z484⟩,⟨(R u96 Z1539 96),(R Z5824 u48 48),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u113 Z2529 113),(R Z7014 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3326,(R Z7815 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R Z721 u80 80),(R Z4797 u86 86),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1907,Z6132,Z1907,Z1907⟩,⟨Z2755,(R (R (R Z7183 u18 18) u82 82) u108 108),Z2755,Z2755⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1260,(R (R (R Z5294 u48 48) u84 84) u106 106),Z1260,Z1260⟩,⟨Z2135,(R Z6563 u118 118),Z2135,Z2135⟩,⟨(R Z3016 u106 106),(R (R (R Z7286 u18 18) u82 82) u108 108),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z300,(R Z4306 u86 86),Z300,Z300⟩,⟨(R (R Z1420 u12 12) u32 32),(R Z5562 u48 48),(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨Z2356,(R (R Z6867 u104 104) u118 118),Z2356,Z2356⟩,⟨Z3210,(R Z7723 u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z555 79),(R Z4624 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5847 u48 48) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),(R (R Z7040 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3412,(R Z7836 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z760 15),(R Z4894 u48 48),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1930,(R (R Z6172 u18 18) u82 82),Z1930,Z1930⟩,⟨(R u127 Z2834 127),(R (R (R Z7200 u18 18) u82 82) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4028,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1294,(R Z5331 u86 86),Z1294,Z1294⟩,⟨Z2152,Z6619,Z2152,Z2152⟩,⟨Z3071,(R (R Z7469 u104 104) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z364,Z4368,Z364,Z364⟩,⟨Z1479,(R Z5639 u48 48),Z1479,Z1479⟩,⟨Z2389,(R (R Z6913 u18 18) u82 82),Z2389,Z2389⟩,⟨(R u63 Z3238 63),(R (R Z7752 u104 104) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4678 u48 48),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1786 u36 36),Z5959,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2633 113),Z7101,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3524⟩,⟨⟨(R Z967 u84 84),(R Z5111 u48 48),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1957,(R (R (R Z6208 u18 18) u82 82) u104 104),Z1957,Z1957⟩,⟨(R Z2882 u24 24),(R (R Z7230 u18 18) u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3795,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1084,(R (R Z5200 u84 84) u86 86),Z1084,Z1084⟩,⟨(R Z2027 u104 104),(R Z6332 u108 108),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2956 113),(R (R (R Z7250 u18 18) u82 82) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4178,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1336 u82 82),(R (R Z5401 u86 86) u106 106),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R (R Z2263 u36 36) u48 48),(R (R Z6683 u108 108) u118 118),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3124,(R Z7665 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),Z4450,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1510,Z5804,Z1510,Z1510⟩,⟨(R (R (R Z2505 u80 80) u104 104) u108 108),Z6993,(R (R (R Z2505 u80 80) u104 104) u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7798 u104 104) u108 108),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z703,Z4754,Z703,Z703⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z6083 u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u100 Z2690 100),(R Z7164 u108 108),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3842,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,(R (R Z5240 u84 84) u106 106),Z1167,Z1167⟩,⟨Z2104,(R Z6528 u118 118),Z2104,Z2104⟩,⟨Z2991,(R (R (R Z7274 u18 18) u82 82) u104 104),Z2991,Z2991⟩⟩,⟨⟨Z277,(R Z4258 u86 86),Z277,Z277⟩,⟨Z1387,(R (R Z5490 u48 48) u106 106),Z1387,Z1387⟩,⟨Z2331,(R (R Z6753 u18 18) u82 82),Z2331,Z2331⟩,⟨Z3186,Z7693,Z3186,Z3186⟩⟩,⟨⟨(R u76 Z496 76),Z4506,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5830,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),(R Z7022 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,(R Z7822 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z731 15),Z4836,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1917,Z6140,Z1917,Z1917⟩,⟨Z2769,(R (R Z7187 u18 18) u82 82),Z2769,Z2769⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3878,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1268,(R (R Z5303 u48 48) u84 84),Z1268,Z1268⟩,⟨Z2140,Z6580,Z2140,Z2140⟩,⟨(R u63 Z3025 63),(R (R (R Z7290 u18 18) u82 82) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4314,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5571 u106 106),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2367,(R Z6896 u108 108),Z2367,Z2367⟩,⟨Z3219,Z7729,Z3219,Z3219⟩⟩,⟨⟨(R u76 Z594 76),Z4637,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1733 u36 36),Z5855,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2575 113),(R (R Z7044 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,(R Z7842 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4900 u48 48),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1934,(R (R Z6184 u18 18) u82 82),Z1934,Z1934⟩,⟨(R u127 Z2846 127),(R (R Z7217 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3692⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4124 u84 84),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1301,(R Z5340 u86 86),Z1301,Z1301⟩,⟨Z2156,(R Z6632 u104 104),Z2156,Z2156⟩,⟨Z3091,Z7591,Z3091,Z3091⟩⟩,⟨⟨(R Z377 u24 24),Z4376,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1483,Z5652,Z1483,Z1483⟩,⟨(R Z2396 u106 106),(R Z6939 u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3249 127),(R Z7757 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4692,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1796 100),(R Z6004 u104 104),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2645,(R Z7123 u108 108),Z2645,Z2645⟩,Z3536⟩,⟨⟨Z980,(R Z5161 u48 48),Z980,Z980⟩,⟨(R Z1972 u104 104),(R (R (R Z6216 u18 18) u82 82) u108 108),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u88 Z2892 88),(R (R Z7234 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1100 u24 24),(R (R Z5205 u84 84) u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2034,(R Z6424 u104 104),Z2034,Z2034⟩,⟨Z2966,(R (R Z7254 u18 18) u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4190 u84 84) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,(R Z5406 u86 86),Z1341,Z1341⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),(R Z6695 u118 118),(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨(R u63 Z3140 63),(R Z7672 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,Z4462,Z455,Z455⟩,⟨Z1520,(R Z5811 u48 48),Z1520,Z1520⟩,⟨(R u49 Z2514 49),Z6997,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3298 127),(R Z7803 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z707,(R (R Z4768 u84 84) u86 86),Z707,Z707⟩,⟨Z1893,(R Z6095 u118 118),Z1893,Z1893⟩,⟨(R u49 Z2707 49),(R (R Z7173 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z5254 u48 48) u84 84),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2121,Z6540,Z2121,Z2121⟩,⟨Z3002,(R (R (R Z7278 u18 18) u82 82) u108 108),Z3002,Z3002⟩⟩,⟨⟨Z288,(R Z4266 u86 86),Z288,Z288⟩,⟨(R Z1392 u95 95),(R Z5505 u48 48),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2343,(R (R (R Z6757 u18 18) u82 82) u104 104),Z2343,Z2343⟩,⟨Z3195,(R Z7700 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z512,(R Z4596 u106 106),Z512,Z512⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5834 u48 48),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2537 113),(R Z7028 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3373,(R (R Z7826 u104 104) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z741 15),Z4874,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1922,(R Z6151 u108 108),Z1922,Z1922⟩,⟨Z2776,(R (R Z7192 u18 18) u82 82),Z2776,Z2776⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1283,(R Z5311 u84 84),Z1283,Z1283⟩,⟨Z2144,Z6591,Z2144,Z2144⟩,⟨(R u127 Z3050 127),Z7306,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4342 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u96 Z1433 96),(R Z5581 u48 48),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2372 u48 48),(R (R Z6904 u18 18) u82 82),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3226,(R Z7739 u118 118),Z3226,Z3226⟩⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R Z4652 u106 106),(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨Z1737,(R Z5859 u48 48),Z1737,Z1737⟩,⟨(R u49 Z2597 49),(R (R Z7049 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3464,(R Z7849 u118 118),Z3464,Z3464⟩⟩,⟨⟨Z922,(R Z5060 u84 84),Z922,Z922⟩,⟨Z1938,(R (R Z6195 u18 18) u82 82),Z1938,Z1938⟩,⟨(R u127 Z2852 127),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3699⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4134,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1311,(R Z5350 u86 86),Z1311,Z1311⟩,⟨Z2212,(R Z6652 u104 104),Z2212,Z2212⟩,⟨Z3101,(R Z7638 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u88 Z391 88),Z4404,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1493,(R Z5698 u48 48),Z1493,Z1493⟩,⟨(R Z2400 u106 106),(R Z6975 u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3254 127),(R Z7762 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4704,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1800 100),Z6015,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2665,(R Z7132 u108 108),Z2665,Z2665⟩,Z3542⟩,⟨⟨Z1025,(R Z5183 u48 48),Z1025,Z1025⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z6224 u18 18) u82 82),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u49 Z2914 49),(R (R Z7238 u18 18) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1064,Z5191,Z1064,Z1064⟩,⟨Z2002,(R (R Z6232 u18 18) u82 82),Z2002,Z2002⟩,⟨(R u113 Z2940 113),(R (R (R Z7243 u18 18) u82 82) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4144,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1321,(R (R Z5383 u86 86) u106 106),Z1321,Z1321⟩,⟨Z2235,Z6663,Z2235,Z2235⟩,⟨Z3115,Z7644,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z415 1),Z4418,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1499 u95 95),Z5794,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6981,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7778 u104 104),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z689,(R Z4718 u48 48),Z689,Z689⟩,⟨(R u100 Z1854 100),Z6063,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2673 u36 36),(R (R Z7153 u104 104) u108 108),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1154 u24 24),(R Z5226 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2053 u36 36),Z6456,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2981,(R (R (R Z7263 u18 18) u82 82) u118 118),Z2981,Z2981⟩⟩,⟨⟨Z262,(R (R Z4228 u84 84) u106 106),Z262,Z262⟩,⟨Z1369,(R (R Z5414 u48 48) u86 86),Z1369,Z1369⟩,⟨Z2318,(R Z6712 u118 118),Z2318,Z2318⟩,⟨(R u127 Z3162 127),Z7682,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4480,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1532,(R Z5818 u106 106),Z1532,Z1532⟩,⟨(R u113 Z2526 113),Z7010,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,(R Z7811 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R Z718 u80 80),(R Z4790 u86 86),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1901,Z6108,Z1901,Z1901⟩,⟨(R u113 Z2744 113),(R (R Z7179 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1235,(R Z5284 u84 84),Z1235,Z1235⟩,⟨(R Z2131 u106 106),(R Z6552 u108 108),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3013,(R (R (R Z7283 u18 18) u82 82) u108 108),Z3013,Z3013⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4300 u48 48) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1403,(R Z5552 u106 106),Z1403,Z1403⟩,⟨Z2353,(R (R Z6763 u18 18) u82 82),Z2353,Z2353⟩,⟨Z3200,(R Z7718 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4612,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5841 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2543 49),Z7035,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3395,(R (R Z7832 u104 104) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z753 79),Z4881,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1927,(R Z6163 u118 118),Z1927,Z1927⟩,⟨(R u63 Z2814 63),(R (R (R Z7197 u18 18) u82 82) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3998,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1289,(R Z5325 u86 86),Z1289,Z1289⟩,⟨Z2149,(R Z6612 u108 108),Z2149,Z2149⟩,⟨(R u127 Z3062 127),(R Z7388 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z353,Z4362,Z353,Z353⟩,⟨Z1470,Z5623,Z1470,Z1470⟩,⟨Z2383,(R (R (R Z6910 u18 18) u82 82) u104 104),Z2383,Z2383⟩,⟨(R u63 Z3233 63),(R Z7746 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4668 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1765,(R Z5870 u48 48),Z1765,Z1765⟩,⟨(R u113 Z2623 113),(R Z7063 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3512⟩,⟨⟨(R Z964 u84 84),(R Z5074 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1943,(R (R Z6204 u18 18) u82 82),Z1943,Z1943⟩,⟨Z2865,(R (R Z7227 u18 18) u82 82),Z2865,Z2865⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3774,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1072 u86 86),(R (R Z5195 u84 84) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2022,Z6292,Z2022,Z2022⟩,⟨(R u113 Z2952 113),(R (R Z7247 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4168,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1330,(R (R Z5393 u48 48) u86 86),Z1330,Z1330⟩,⟨(R Z2240 u108 108),(R Z6675 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3121 u108 108),Z7648,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),Z4436,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1507,(R Z5800 u106 106),Z1507,Z1507⟩,⟨(R (R (R Z2502 u80 80) u104 104) u108 108),(R Z6987 u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108)⟩,⟨(R u127 Z3291 127),Z7786,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z694,Z4728,Z694,Z694⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z6076 u104 104),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2684,(R Z7161 u118 118),Z2684,Z2684⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1161 88),(R (R Z5231 u48 48) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2093,(R Z6508 u104 104),Z2093,Z2093⟩,⟨Z2988,(R (R (R Z7270 u18 18) u82 82) u118 118),Z2988,Z2988⟩⟩,⟨⟨Z270,(R Z4242 u84 84),Z270,Z270⟩,⟨Z1376,(R Z5427 u48 48),Z1376,Z1376⟩,⟨Z2328,(R (R Z6749 u18 18) u82 82),Z2328,Z2328⟩,⟨(R u127 Z3166 127),Z7688,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4500 u48 48),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u96 Z1542 96),Z5825,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2530 113),(R (R Z7017 u104 104) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3327,Z7816,Z3327,Z3327⟩⟩,⟨⟨(R Z723 u80 80),Z4813,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1911,Z6135,Z1911,Z1911⟩,⟨Z2761,(R (R Z7184 u18 18) u82 82),Z2761,Z2761⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1262,(R (R Z5296 u84 84) u106 106),Z1262,Z1262⟩,⟨Z2137,(R Z6564 u118 118),Z2137,Z2137⟩,⟨(R Z3017 u106 106),(R (R Z7287 u18 18) u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4308 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u96 Z1421 96),(R Z5566 u106 106),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2358,(R Z6868 u104 104),Z2358,Z2358⟩,⟨Z3213,(R Z7724 u108 108),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z556 79),Z4628,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5848 u48 48) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),(R (R Z7041 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,(R Z7838 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4895,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1931,(R (R Z6175 u18 18) u82 82),Z1931,Z1931⟩,⟨(R u127 Z2837 127),(R (R Z7201 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3689⟩⟩,⟨⟨⟨Z139,(R Z4034 u48 48),Z139,Z139⟩,⟨Z1295,(R (R Z5333 u86 86) u106 106),Z1295,Z1295⟩,⟨Z2153,(R Z6623 u118 118),Z2153,Z2153⟩,⟨Z3085,(R Z7479 u108 108),Z3085,Z3085⟩⟩,⟨⟨Z366,Z4370,Z366,Z366⟩,⟨Z1480,(R Z5643 u48 48),Z1480,Z1480⟩,⟨Z2390,(R (R Z6914 u18 18) u82 82),Z2390,Z2390⟩,⟨(R u63 Z3239 63),(R Z7753 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4680 u48 48),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1787 u36 36),Z5960,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2634 113),Z7106,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3525⟩,⟨⟨Z969,Z5124,Z969,Z969⟩,⟨Z1959,(R (R Z6211 u18 18) u82 82),Z1959,Z1959⟩,⟨(R Z2883 u24 24),(R (R (R Z7231 u18 18) u82 82) u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3797,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1085,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1085,Z1085⟩,⟨(R Z2028 u104 104),Z6348,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2958 113),(R (R Z7251 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4180,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1338 u82 82),(R (R Z5402 u86 86) u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R Z6684 u108 108) u118 118),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨(R u63 Z3127 63),(R (R Z7668 u104 104) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4456 u48 48),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1517,Z5805,Z1517,Z1517⟩,⟨(R u49 Z2509 49),(R Z6994 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3295 127),(R Z7800 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z704,(R Z4761 u106 106),Z704,Z704⟩,⟨Z1871,(R Z6084 u108 108),Z1871,Z1871⟩,⟨(R Z2695 u84 84),(R (R Z7165 u108 108) u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3593⟩⟩,⟨⟨⟨Z35,Z3843,Z35,Z35⟩,⟨Z1168,(R (R Z5243 u48 48) u84 84),Z1168,Z1168⟩,⟨Z2105,Z6532,Z2105,Z2105⟩,⟨Z2992,(R (R (R Z7275 u18 18) u82 82) u104 104),Z2992,Z2992⟩⟩,⟨⟨Z282,(R Z4260 u86 86),Z282,Z282⟩,⟨(R Z1388 u95 95),(R Z5495 u48 48),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2338,(R (R Z6754 u18 18) u82 82),Z2338,Z2338⟩,⟨Z3188,(R Z7695 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u76 Z497 76),Z4510,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5831,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),(R Z7025 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,(R (R Z7823 u104 104) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z732 15),(R Z4845 u48 48),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1918,(R Z6144 u104 104),Z1918,Z1918⟩,⟨Z2773,(R (R Z7189 u18 18) u82 82),Z2773,Z2773⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1273,(R (R Z5307 u48 48) u84 84),Z1273,Z1273⟩,⟨Z2141,(R Z6583 u108 108),Z2141,Z2141⟩,⟨(R u63 Z3037 63),(R (R Z7291 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4318,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u96 Z1427 96),(R Z5573 u48 48),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2368,Z6900,Z2368,Z2368⟩,⟨Z3222,Z7731,Z3222,Z3222⟩⟩,⟨⟨(R u76 Z599 76),Z4640,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1734 u36 36),Z5856,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R (R Z7046 u18 18) u82 82) u104 104),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3455,(R Z7843 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4901,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1935,(R (R Z6188 u18 18) u82 82),Z1935,Z1935⟩,⟨(R u127 Z2847 127),(R (R Z7218 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3694⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4126 u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1304,(R Z5343 u86 86),Z1304,Z1304⟩,⟨Z2189,(R (R Z6636 u104 104) u108 108),Z2189,Z2189⟩,⟨Z3092,Z7596,Z3092,Z3092⟩⟩,⟨⟨(R Z378 u24 24),Z4388,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1490,(R Z5683 u48 48),Z1490,Z1490⟩,⟨(R Z2397 u106 106),Z6972,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3250 127),Z7758,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4694 u48 48),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1797 100),Z6007,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2647,(R Z7126 u118 118),Z2647,Z2647⟩,Z3538⟩,⟨⟨Z990,(R Z5168 u48 48),Z990,Z990⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z6219 u18 18) u82 82),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u88 Z2903 88),(R (R Z7235 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5206 u84 84) u86 86),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2040,Z6428,Z2040,Z2040⟩,⟨Z2968,(R (R (R Z7255 u18 18) u82 82) u118 118),Z2968,Z2968⟩⟩,⟨⟨Z244,(R Z4194 u84 84),Z244,Z244⟩,⟨Z1343,(R (R Z5408 u48 48) u86 86),Z1343,Z1343⟩,⟨Z2295,(R Z6696 u118 118),Z2295,Z2295⟩,⟨(R u127 Z3151 127),(R Z7673 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z459,Z4464,Z459,Z459⟩,⟨Z1525,(R Z5812 u48 48),Z1525,Z1525⟩,⟨(R u49 Z2515 49),(R Z6999 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7804,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨Z714,(R Z4771 u84 84),Z714,Z714⟩,⟨Z1894,(R Z6096 u118 118),Z1894,Z1894⟩,⟨(R u49 Z2719 49),(R (R Z7175 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5257 u84 84),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2122,(R Z6544 u104 104),Z2122,Z2122⟩,⟨Z3004,(R (R Z7279 u18 18) u82 82),Z3004,Z3004⟩⟩,⟨⟨Z291,(R Z4280 u86 86),Z291,Z291⟩,⟨(R Z1393 u95 95),(R Z5514 u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2344,(R (R (R Z6759 u18 18) u82 82) u108 108),Z2344,Z2344⟩,⟨Z3196,(R Z7707 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z531 15),Z4600,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5835,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2538 113),(R (R Z7029 u108 108) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,(R (R Z7828 u104 104) u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z747 79),(R Z4876 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,(R Z6152 u108 108),Z1923,Z1923⟩,⟨Z2777,(R (R Z7193 u18 18) u82 82),Z2777,Z2777⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1285,(R Z5312 u84 84),Z1285,Z1285⟩,⟨Z2145,Z6600,Z2145,Z2145⟩,⟨(R u127 Z3051 127),Z7321,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4344 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u76 Z1436 76),(R Z5582 u48 48),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2376,(R (R Z6905 u18 18) u82 82),Z2376,Z2376⟩,⟨(R Z3227 u118 118),(R Z7741 u104 104),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R Z4656 u106 106),(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R u100 Z1750 100),(R Z5863 u48 48),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2598 49),(R (R Z7050 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,Z7850,Z3465,Z3465⟩⟩,⟨⟨Z940,(R Z5061 u84 84),Z940,Z940⟩,⟨Z1939,(R (R Z6196 u18 18) u82 82),Z1939,Z1939⟩,⟨Z2855,(R (R Z7223 u18 18) u82 82),Z2855,Z2855⟩,Z3703⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4136,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1315,(R Z5351 u86 86),Z1315,Z1315⟩,⟨Z2215,(R Z6655 u108 108),Z2215,Z2215⟩,⟨Z3106,Z7639,Z3106,Z3106⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4406 u48 48),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1494 u95 95),(R Z5702 u48 48),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2401,(R Z6977 u108 108),Z2401,Z2401⟩,⟨(R u127 Z3255 127),(R Z7764 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z669,Z4708,Z669,Z669⟩,⟨Z1808,Z6019,Z1808,Z1808⟩,⟨(R Z2668 u36 36),Z7133,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3553⟩,⟨⟨Z1045,(R Z5187 u48 48),Z1045,Z1045⟩,⟨Z1977,(R (R (R Z6225 u18 18) u82 82) u118 118),Z1977,Z1977⟩,⟨(R u49 Z2917 49),(R (R Z7239 u18 18) u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1065,Z5192,Z1065,Z1065⟩,⟨Z2015,Z6255,Z2015,Z2015⟩,⟨(R u113 Z2943 113),(R (R Z7244 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4156,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1324,(R (R Z5386 u48 48) u86 86),Z1324,Z1324⟩,⟨(R Z2236 u108 108),(R Z6667 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3118 u108 108),(R Z7645 u104 104),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),Z4420,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1500,(R Z5797 u106 106),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6983,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),(R (R Z7780 u104 104) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z690,(R Z4720 u48 48),Z690,Z690⟩,⟨(R u100 Z1860 100),Z6064,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2678,(R Z7157 u104 104),Z2678,Z2678⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1156 88),(R (R Z5228 u84 84) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2056 u36 36) u48 48),(R Z6476 u108 108),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨Z2984,(R (R (R Z7265 u18 18) u82 82) u104 104),Z2984,Z2984⟩⟩,⟨⟨Z263,(R Z4234 u84 84),Z263,Z263⟩,⟨Z1370,(R Z5415 u86 86),Z1370,Z1370⟩,⟨Z2319,(R (R Z6714 u18 18) u82 82),Z2319,Z2319⟩,⟨(R u127 Z3163 127),(R Z7683 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z482 u12 12),Z4484,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1536,(R (R Z5819 u48 48) u106 106),Z1536,Z1536⟩,⟨(R u113 Z2527 113),(R Z7011 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,(R Z7813 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4792 u86 86) u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1905,Z6127,Z1905,Z1905⟩,⟨(R u113 Z2745 113),(R (R Z7180 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1236,(R (R Z5288 u48 48) u84 84),Z1236,Z1236⟩,⟨(R Z2133 u106 106),Z6555,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3014 u106 106),(R (R (R Z7284 u18 18) u82 82) u108 108),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4302 u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1409,(R Z5555 u48 48),Z1409,Z1409⟩,⟨Z2354,Z6819,Z2354,Z2354⟩,⟨Z3201,Z7719,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z550 79),Z4616,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5843 u48 48) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2544 49),(R (R Z7037 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3397,(R Z7833 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4885 u48 48) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1928,(R Z6164 u118 118),Z1928,Z1928⟩,⟨(R u63 Z2815 63),(R (R Z7198 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4016,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1291,(R Z5327 u86 86),Z1291,Z1291⟩,⟨Z2150,Z6615,Z2150,Z2150⟩,⟨(R u127 Z3063 127),(R Z7391 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z354,Z4364,Z354,Z354⟩,⟨Z1471,(R (R Z5634 u48 48) u106 106),Z1471,Z1471⟩,⟨Z2384,(R (R Z6911 u18 18) u82 82),Z2384,Z2384⟩,⟨(R u63 Z3234 63),(R (R Z7749 u104 104) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4672 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1782,(R Z5871 u48 48),Z1782,Z1782⟩,⟨(R u113 Z2624 113),Z7067,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3517⟩,⟨⟨(R Z965 u84 84),(R (R Z5084 u48 48) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1944,(R (R (R Z6205 u18 18) u82 82) u104 104),Z1944,Z1944⟩,⟨Z2871,(R (R Z7228 u18 18) u82 82),Z2871,Z2871⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3793,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1074 u86 86),(R (R Z5196 u84 84) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2024 u104 104),Z6312,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2953 113),(R (R Z7248 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4174 u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1333,(R Z5395 u86 86),Z1333,Z1333⟩,⟨Z2241,(R Z6676 u108 108),Z2241,Z2241⟩,⟨(R Z3122 u108 108),(R Z7650 u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z441 65),Z4440,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1508,(R Z5801 u106 106),Z1508,Z1508⟩,⟨(R (R Z2503 u80 80) u108 108),Z6988,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨(R u127 Z3292 127),(R Z7787 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z695,Z4732,Z695,Z695⟩,⟨(R (R u100 Z1868 100) u108 108),Z6079,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u100 Z2685 100),Z7162,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3831,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1162 88),(R Z5234 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2095,Z6512,Z2095,Z2095⟩,⟨Z2989,(R (R (R Z7272 u18 18) u82 82) u104 104),Z2989,Z2989⟩⟩,⟨⟨Z272,(R Z4250 u84 84),Z272,Z272⟩,⟨Z1381,(R Z5439 u48 48),Z1381,Z1381⟩,⟨Z2329,(R (R Z6751 u18 18) u82 82),Z2329,Z2329⟩,⟨Z3175,Z7691,Z3175,Z3175⟩⟩,⟨⟨(R u76 Z486 76),Z4502,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1545,(R Z5828 u48 48),Z1545,Z1545⟩,⟨(R u113 Z2531 113),(R Z7018 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3328,(R (R Z7818 u104 104) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z728 15),Z4817,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1912,Z6136,Z1912,Z1912⟩,⟨Z2767,(R (R Z7185 u18 18) u82 82),Z2767,Z2767⟩,Z3644⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3875,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1265,(R (R Z5297 u84 84) u106 106),Z1265,Z1265⟩,⟨Z2138,Z6568,Z2138,Z2138⟩,⟨Z3018,(R (R (R Z7288 u18 18) u82 82) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z309 15),(R Z4310 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u76 Z1423 76),(R (R Z5568 u48 48) u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2365,Z6873,Z2365,Z2365⟩,⟨Z3215,(R Z7726 u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z557 79),(R Z4634 u48 48),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5849 u48 48) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),(R (R Z7042 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3420,Z7839,Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4898 u48 48),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1932,(R (R Z6176 u18 18) u82 82),Z1932,Z1932⟩,⟨(R u127 Z2840 127),(R (R Z7215 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3690⟩⟩,⟨⟨⟨Z141,(R Z4036 u48 48),Z141,Z141⟩,⟨Z1298,(R (R Z5336 u48 48) u86 86),Z1298,Z1298⟩,⟨Z2154,(R Z6624 u118 118),Z2154,Z2154⟩,⟨Z3086,(R Z7581 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R Z374 u24 24),Z4372,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1481,(R Z5649 u48 48),Z1481,Z1481⟩,⟨Z2394,(R (R (R Z6915 u18 18) u82 82) u118 118),Z2394,Z2394⟩,⟨(R u63 Z3247 63),(R Z7754 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4684,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1788 u36 36),(R (R Z5964 u18 18) u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2635 113),(R Z7113 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3528⟩,⟨⟨Z978,Z5125,Z978,Z978⟩,⟨Z1968,(R (R Z6212 u18 18) u82 82),Z1968,Z1968⟩,⟨(R Z2884 u24 24),(R (R Z7232 u18 18) u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1086,(R (R Z5203 u84 84) u86 86),Z1086,Z1086⟩,⟨Z2029,Z6407,Z2029,Z2029⟩,⟨Z2961,(R (R (R Z7252 u18 18) u82 82) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z237 65),Z4184,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1339 u82 82),(R Z5403 u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6688 u108 108),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u63 Z3128 63),(R Z7670 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4458,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1518,(R Z5807 u48 48),Z1518,Z1518⟩,⟨(R u49 Z2510 49),Z6995,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3296 127),(R (R Z7801 u104 104) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z705,(R Z4764 u48 48),Z705,Z705⟩,⟨Z1873,Z6087,Z1873,Z1873⟩,⟨Z2700,(R Z7166 u108 108),Z2700,Z2700⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3847,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1171,(R Z5246 u84 84),Z1171,Z1171⟩,⟨Z2107,Z6536,Z2107,Z2107⟩,⟨Z2995,(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),Z2995,Z2995⟩⟩,⟨⟨Z284,(R Z4262 u86 86),Z284,Z284⟩,⟨(R Z1389 u95 95),(R Z5499 u48 48),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2341,(R (R Z6755 u18 18) u82 82),Z2341,Z2341⟩,⟨Z3192,Z7696,Z3192,Z3192⟩⟩,⟨⟨(R u76 Z499 76),Z4512,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5832 u48 48),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),Z7026,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,(R (R Z7824 u104 104) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z734 15),(R Z4869 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1919,Z6147,Z1919,Z1919⟩,⟨Z2774,(R (R Z7190 u18 18) u82 82),Z2774,Z2774⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1280,(R (R Z5308 u48 48) u84 84),Z1280,Z1280⟩,⟨Z2142,(R Z6584 u108 108),Z2142,Z2142⟩,⟨(R u127 Z3045 127),(R (R (R Z7292 u18 18) u82 82) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4322,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u76 Z1430 76),Z5574,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2369 u48 48),(R (R Z6901 u18 18) u82 82),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R Z3224 u118 118),(R Z7732 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u76 Z605 76),Z4644,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1735 u36 36),(R Z5857 u48 48),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2594,(R (R Z7047 u18 18) u82 82),Z2594,Z2594⟩,⟨Z3456,(R Z7845 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5057 u84 84) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1936,(R (R Z6191 u18 18) u82 82),Z1936,Z1936⟩,⟨(R u127 Z2849 127),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4128 u86 86),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1307,(R (R Z5345 u86 86) u106 106),Z1307,Z1307⟩,⟨Z2191,(R Z6640 u104 104),Z2191,Z2191⟩,⟨Z3096,(R (R Z7613 u104 104) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R Z379 u24 24),Z4392,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1491,(R (R Z5689 u48 48) u106 106),Z1491,Z1491⟩,⟨Z2398,Z6973,Z2398,Z2398⟩,⟨(R u127 Z3251 127),(R Z7759 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4696 u48 48),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1798 100),Z6008,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2654,(R Z7130 u104 104),Z2654,Z2654⟩,Z3539⟩,⟨⟨(R Z995 u24 24),(R (R Z5174 u48 48) u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z6220 u18 18) u82 82),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R (R Z7236 u18 18) u82 82) u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3814,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,(R (R Z5207 u84 84) u86 86),Z1129,Z1129⟩,⟨Z2046,Z6439,Z2046,Z2046⟩,⟨Z2976,(R (R Z7256 u18 18) u82 82),Z2976,Z2976⟩⟩,⟨⟨Z247,(R Z4198 u84 84),Z247,Z247⟩,⟨Z1356,(R Z5410 u86 86),Z1356,Z1356⟩,⟨Z2300,Z6697,Z2300,Z2300⟩,⟨(R u127 Z3152 127),Z7674,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z476,Z4466,Z476,Z476⟩,⟨(R u96 Z1527 96),(R Z5813 u48 48),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u49 Z2518 49),Z7001,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7806 u118 118),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨Z715,(R Z4775 u84 84),Z715,Z715⟩,⟨Z1896,Z6100,Z1896,Z1896⟩,⟨(R u113 Z2738 113),(R (R Z7176 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1218 88),(R (R Z5281 u48 48) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2125,Z6547,Z2125,Z2125⟩,⟨Z3006,(R (R Z7280 u18 18) u82 82),Z3006,Z3006⟩⟩,⟨⟨(R Z294 u86 86),(R Z4284 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1394,Z5515,Z1394,Z1394⟩,⟨Z2345,(R (R Z6760 u18 18) u82 82),Z2345,Z2345⟩,⟨Z3197,Z7711,Z3197,Z3197⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4604,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R Z5838 u106 106),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u113 Z2540 113),(R Z7030 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3380,(R Z7829 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z748 79),Z4877,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1924,Z6155,Z1924,Z1924⟩,⟨Z2778,(R (R Z7194 u18 18) u82 82),Z2778,Z2778⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1286,(R Z5313 u86 86),Z1286,Z1286⟩,⟨Z2146,(R Z6604 u104 104),Z2146,Z2146⟩,⟨(R u127 Z3056 127),(R Z7351 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4354 u48 48),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5583 u48 48),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2377,(R (R Z6906 u18 18) u82 82),Z2377,Z2377⟩,⟨(R Z3228 u118 118),Z7742,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R (R Z4658 u48 48) u106 106),(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨(R u100 Z1751 100),(R Z5864 u48 48),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2610 49),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,(R Z7851 u118 118),Z3467,Z3467⟩⟩,⟨⟨Z941,(R Z5064 u84 84),Z941,Z941⟩,⟨Z1940,(R (R Z6199 u18 18) u82 82),Z1940,Z1940⟩,⟨Z2859,(R (R Z7224 u18 18) u82 82),Z2859,Z2859⟩,Z3704⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4138,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1317,(R (R Z5356 u86 86) u106 106),Z1317,Z1317⟩,⟨Z2229,(R Z6656 u108 108),Z2229,Z2229⟩,⟨Z3108,Z7640,Z3108,Z3108⟩⟩,⟨⟨Z406,(R Z4408 u48 48),Z406,Z406⟩,⟨(R Z1495 u95 95),(R Z5704 u48 48),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6978,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),Z7765,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z671,(R Z4710 u48 48),Z671,Z671⟩,⟨Z1817,Z6031,Z1817,Z1817⟩,⟨(R Z2670 u36 36),(R Z7135 u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3557⟩,⟨⟨Z1046,(R Z5188 u48 48),Z1046,Z1046⟩,⟨Z1978,(R (R (R Z6227 u18 18) u82 82) u118 118),Z1978,Z1978⟩,⟨(R u49 Z2920 49),(R (R Z7240 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3771,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1070 u86 86),(R (R Z5193 u84 84) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2016,(R Z6275 u108 108),Z2016,Z2016⟩,⟨(R u113 Z2946 113),(R (R Z7245 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4160,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1326,(R Z5387 u86 86),Z1326,Z1326⟩,⟨(R Z2237 u108 108),(R Z6668 u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3119,Z7646,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z434 65),Z4422,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1505,(R (R Z5798 u48 48) u106 106),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6984,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),(R Z7781 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z691,Z4724,Z691,Z691⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z6068,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u100 Z2679 100),(R Z7158 u108 108),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1158 88),(R Z5229 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2083,Z6495,Z2083,Z2083⟩,⟨Z2986,(R (R (R Z7267 u18 18) u82 82) u108 108),Z2986,Z2986⟩⟩,⟨⟨Z267,(R (R Z4238 u48 48) u84 84),Z267,Z267⟩,⟨Z1371,(R Z5417 u86 86),Z1371,Z1371⟩,⟨Z2326,(R (R Z6731 u18 18) u82 82),Z2326,Z2326⟩,⟨(R u127 Z3164 127),Z7684,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4488 u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u96 Z1538 96),(R Z5820 u106 106),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2528 113),Z7012,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,Z7814,Z3325,Z3325⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4795 u48 48) u86 86),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1906,Z6131,Z1906,Z1906⟩,⟨(R Z2750 u118 118),(R (R (R Z7181 u18 18) u82 82) u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1259,(R Z5290 u84 84),Z1259,Z1259⟩,⟨(R Z2134 u106 106),Z6559,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3015 u106 106),(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4304 u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R (R Z1415 u12 12) u32 32),Z5558,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2355,(R Z6832 u104 104),Z2355,Z2355⟩,⟨Z3209,Z7722,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z551 79),Z4620,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5845 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2546 49),(R (R Z7038 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3399,(R (R Z7835 u108 108) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z4890 u48 48),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z1929,Z6168,Z1929,Z1929⟩,⟨(R u63 Z2826 63),(R (R Z7199 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4024 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1292,(R Z5328 u86 86),Z1292,Z1292⟩,⟨Z2151,Z6616,Z2151,Z2151⟩,⟨Z3068,Z7440,Z3068,Z3068⟩⟩,⟨⟨Z357,Z4366,Z357,Z357⟩,⟨Z1478,(R Z5636 u106 106),Z1478,Z1478⟩,⟨Z2388,(R (R (R Z6912 u18 18) u82 82) u108 108),Z2388,Z2388⟩,⟨(R u63 Z3235 63),(R Z7750 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4676,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1783,Z5872,Z1783,Z1783⟩,⟨(R u113 Z2632 113),Z7097,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3521⟩,⟨⟨(R Z966 u84 84),(R Z5108 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1955,(R (R (R Z6207 u18 18) u82 82) u104 104),Z1955,Z1955⟩,⟨Z2876,(R (R Z7229 u18 18) u82 82),Z2876,Z2876⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3794,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1075,(R (R Z5199 u84 84) u86 86),Z1075,Z1075⟩,⟨(R Z2025 u104 104),Z6328,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2955 113),(R (R Z7249 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4176 u48 48),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1335 u82 82),(R (R (R Z5399 u48 48) u86 86) u106 106),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2245,(R Z6679 u108 108),Z2245,Z2245⟩,⟨(R Z3123 u108 108),(R Z7660 u104 104),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4444 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1509,(R Z5803 u48 48),Z1509,Z1509⟩,⟨(R (R Z2504 u80 80) u104 104),Z6992,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨(R u127 Z3293 127),Z7793,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z702,(R Z4751 u84 84),Z702,Z702⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z6080,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u100 Z2687 100),(R Z7163 u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3832,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1165 88),(R Z5238 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2102,(R Z6527 u118 118),Z2102,Z2102⟩,⟨Z2990,(R (R (R (R Z7273 u18 18) u82 82) u104 104) u108 108),Z2990,Z2990⟩⟩,⟨⟨Z275,(R Z4254 u86 86),Z275,Z275⟩,⟨Z1382,(R Z5450 u48 48),Z1382,Z1382⟩,⟨Z2330,(R (R Z6752 u18 18) u82 82),Z2330,Z2330⟩,⟨Z3177,(R Z7692 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z488 76),Z4504,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1551 u86 86),Z5829,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2532 113),(R (R Z7020 u104 104) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3351,(R Z7819 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z730 15),(R Z4822 u48 48),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1913,Z6139,Z1913,Z1913⟩,⟨Z2768,(R (R (R Z7186 u18 18) u82 82) u118 118),Z2768,Z2768⟩,Z3645⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,⟨Z1267,(R (R Z5299 u48 48) u84 84),Z1267,Z1267⟩,⟨Z2139,(R Z6576 u104 104),Z2139,Z2139⟩,⟨(R u63 Z3024 63),(R (R Z7289 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4312 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1424,(R Z5569 u106 106),Z1424,Z1424⟩,⟨Z2366,(R (R Z6884 u18 18) u82 82),Z2366,Z2366⟩,⟨Z3216,(R Z7728 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u76 Z593 76),(R Z4636 u48 48),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1712,(R Z5853 u48 48),Z1712,Z1712⟩,⟨(R u113 Z2570 113),(R (R Z7043 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3451,Z7841,Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4899 u48 48),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1933,(R (R Z6183 u18 18) u82 82),Z1933,Z1933⟩,⟨(R u127 Z2841 127),(R (R Z7216 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3691⟩⟩,⟨⟨⟨Z147,(R Z4122 u84 84),Z147,Z147⟩,⟨Z1300,(R Z5339 u86 86),Z1300,Z1300⟩,⟨Z2155,Z6628,Z2155,Z2155⟩,⟨Z3087,(R Z7586 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R Z376 u24 24),Z4374,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1482,Z5650,Z1482,Z1482⟩,⟨(R Z2395 u106 106),(R (R Z6916 u18 18) u82 82),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3248 127),Z7755,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4688,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1789 u36 36),Z6000,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2636 113),Z7117,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3534⟩,⟨⟨Z979,(R Z5158 u106 106),Z979,Z979⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R (R Z6215 u18 18) u82 82) u108 108),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z2885 u24 24),(R (R (R Z7233 u18 18) u82 82) u108 108),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1096,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1096,Z1096⟩,⟨Z2033,Z6412,Z2033,Z2033⟩,⟨Z2965,(R (R Z7253 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z238 65),Z4188,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1340 u82 82),(R (R Z5404 u48 48) u86 86),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),Z6691,(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨(R u63 Z3136 63),(R (R Z7671 u104 104) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4460,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1519,Z5808,Z1519,Z1519⟩,⟨(R u49 Z2511 49),(R Z6996 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7802 u104 104),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z706,Z4766,Z706,Z706⟩,⟨Z1892,Z6091,Z1892,Z1892⟩,⟨(R u49 Z2706 49),Z7169,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3848,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1181 u95 95),(R Z5249 u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2108,Z6539,Z2108,Z2108⟩,⟨Z2998,(R (R (R Z7277 u18 18) u82 82) u104 104),Z2998,Z2998⟩⟩,⟨⟨Z286,(R Z4264 u86 86),Z286,Z286⟩,⟨(R Z1390 u95 95),(R Z5504 u48 48),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2342,(R (R Z6756 u18 18) u82 82),Z2342,Z2342⟩,⟨Z3194,(R Z7698 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R Z510 u106 106),Z4592,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5833 u48 48),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u113 Z2536 113),(R Z7027 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3372,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z735 15),(R Z4872 u48 48),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1920,Z6148,Z1920,Z1920⟩,⟨Z2775,(R (R Z7191 u18 18) u82 82),Z2775,Z2775⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1282,(R (R Z5309 u48 48) u84 84),Z1282,Z1282⟩,⟨Z2143,Z6587,Z2143,Z2143⟩,⟨(R u127 Z3049 127),Z7296,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4336,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z5577 u48 48),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R Z2370 u48 48),(R (R Z6902 u18 18) u82 82),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R Z3225 u118 118),Z7733,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4648,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R Z1736 u36 36),(R Z5858 u48 48),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2596 49),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3458,(R (R Z7848 u108 108) u118 118),Z3458,Z3458⟩⟩,⟨⟨Z917,(R Z5059 u84 84),Z917,Z917⟩,⟨Z1937,(R (R Z6192 u18 18) u82 82),Z1937,Z1937⟩,⟨(R u127 Z2850 127),(R (R Z7221 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3697⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4130,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1310 u18 18),(R (R Z5348 u48 48) u86 86),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2197,(R (R Z6648 u104 104) u118 118),Z2197,Z2197⟩,⟨Z3099,Z7622,Z3099,Z3099⟩⟩,⟨⟨(R u88 Z382 88),(R Z4396 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1492,(R Z5694 u48 48),Z1492,Z1492⟩,⟨(R Z2399 u106 106),Z6974,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3253 127),(R (R Z7761 u108 108) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4700,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1799 100),(R Z6011 u108 108),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2662,Z7131,Z2662,Z2662⟩,Z3540⟩,⟨⟨Z1023,(R Z5179 u48 48),Z1023,Z1023⟩,⟨(R Z1975 u118 118),(R (R Z6223 u18 18) u82 82),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2912,(R (R Z7237 u18 18) u82 82),Z2912,Z2912⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1150 u24 24),(R Z5222 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z2051 u36 36) u48 48),(R Z6443 u118 118),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨Z2977,(R (R (R Z7258 u18 18) u82 82) u104 104),Z2977,Z2977⟩⟩,⟨⟨Z258,(R Z4206 u84 84),Z258,Z258⟩,⟨Z1364,(R (R Z5412 u48 48) u86 86),Z1364,Z1364⟩,⟨Z2313,Z6700,Z2313,Z2313⟩,⟨(R u127 Z3153 127),Z7677,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z478,Z4468,Z478,Z478⟩,⟨(R u96 Z1529 96),Z5814,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2524 49),(R Z7007 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,(R Z7808 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z716,(R (R Z4780 u48 48) u84 84),Z716,Z716⟩,⟨Z1899,(R (R Z6103 u18 18) u82 82),Z1899,Z1899⟩,⟨(R u113 Z2739 113),(R (R Z7177 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5282 u84 84),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2128,Z6548,Z2128,Z2128⟩,⟨Z3009,(R (R (R Z7281 u18 18) u82 82) u118 118),Z3009,Z3009⟩⟩,⟨⟨Z295,(R (R Z4288 u86 86) u106 106),Z295,Z295⟩,⟨Z1396,(R Z5517 u48 48),Z1396,Z1396⟩,⟨Z2347,(R (R Z6761 u18 18) u82 82),Z2347,Z2347⟩,⟨Z3198,(R (R Z7713 u104 104) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4606 u48 48),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5839 u48 48) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,(R Z7032 u118 118),Z2541,Z2541⟩,⟨Z3392,(R (R Z7830 u104 104) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z750 79),Z4878,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1925,Z6156,Z1925,Z1925⟩,⟨Z2779,(R (R (R Z7195 u18 18) u82 82) u104 104),Z2779,Z2779⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3990,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1287,(R Z5315 u86 86),Z1287,Z1287⟩,⟨Z2147,Z6608,Z2147,Z2147⟩,⟨(R u127 Z3057 127),(R Z7357 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4356 u48 48),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1447,Z5619,Z1447,Z1447⟩,⟨Z2378,(R (R Z6907 u18 18) u82 82),Z2378,Z2378⟩,⟨(R Z3229 u118 118),(R Z7743 u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R (R Z4660 u48 48) u106 106),(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨(R u100 Z1754 100),(R Z5865 u48 48),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2621 113),(R (R Z7052 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3498⟩,⟨⟨Z960,(R (R Z5069 u48 48) u84 84),Z960,Z960⟩,⟨Z1941,(R (R Z6200 u18 18) u82 82),Z1941,Z1941⟩,⟨Z2860,(R (R (R Z7225 u18 18) u82 82) u118 118),Z2860,Z2860⟩,Z3706⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4140,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1318,(R (R Z5359 u48 48) u86 86),Z1318,Z1318⟩,⟨Z2230,Z6659,Z2230,Z2230⟩,⟨Z3110,(R Z7641 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z408 1),Z4410,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1496 u95 95),(R Z5792 u48 48),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6979,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),(R Z7768 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z676,(R Z4712 u48 48),Z676,Z676⟩,⟨(R u100 Z1847 100),(R (R Z6035 u18 18) u82 82),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2671 u36 36),Z7136,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3560⟩,⟨⟨Z1048,(R Z5189 u48 48),Z1048,Z1048⟩,⟨Z1989,(R (R (R Z6228 u18 18) u82 82) u118 118),Z1989,Z1989⟩,⟨(R u49 Z2921 49),(R (R (R Z7241 u18 18) u82 82) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31678 ok31678)
