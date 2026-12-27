import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s35761 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3228003) (lf 107759387934788) (lf 90117)) (node (lf 32439284424723) (lf 1008905279020367912) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116066455) (lf 136355548954736) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 13153992772) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222795) (lf 11678277678) (lf 11745222795) (lf 11745222795)) (node (lf 1531963) (lf 9150485876150976970798) (lf 1531963) (lf 1531963)) (node (lf 1008927827197264028) (lf 16376389748) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 70926889558125) (lf 134148203560972) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 153937533730836) (lf 1135043456478969976) (lf 153937533730836) (lf 153937533730836)) (node (lf 47833655336967) (lf 117659958689846) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047274567) (lf 122609640865874) (lf 7047274567) (lf 7047274567)) (node (lf 3260675) (lf 9002983966861419020308) (lf 3260675) (lf 3260675))) (node (node (lf 6510092321) (lf 8855446040869469945872) (lf 6510092321) (lf 6510092321)) (node (lf 14765629642) (lf 119860189937736) (lf 14765629642) (lf 14765629642)) (node (lf 16175194319) (lf 107762072190996) (lf 16175194319) (lf 16175194319)) (node (lf 3440955) (lf 101166210482214) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 1044956066809086032) (lf 7158066364012550996100)) (node (lf 8929061901273685835922) (lf 1116998268757737512) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709622509769) (lf 9298276029010826690656) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528440295513) (lf 13556875338) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1204243) (lf 1008906383028650038) (lf 1204243) (lf 1204243)) (node (lf 1581213) (lf 7896026217641687826484) (lf 1581213) (lf 1581213)) (node (lf 70925010313297) (lf 122605478903828) (lf 70925010313297) (lf 70925010313297)) (node (lf 1056863) (lf 7248412684) (lf 1056863) (lf 1056863))) (node (node (lf 15944730714125) (lf 95667175669776) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489704943750) (lf 8855419042361449857082) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 1098986074036666436) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522833) (lf 127550328487972) (lf 3522833) (lf 3522833))) (node (node (lf 10773348921001831055364) (lf 98966515908636) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 999912930287337614) (lf 13826097230) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380161132323242064) (lf 13556596772) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3293509) (lf 118759604551722) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (node (lf 16443154581) (lf 13825065000) (lf 16443154581) (lf 16443154581)) (node (lf 104576584825607806998102042) (lf 1564714) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141303956283577) (lf 134154915053656) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1946329107) (lf 1008911880586788928) (lf 1946329107) (lf 1946329107)) (node (lf 175926223028256) (lf 109963242962996) (lf 175926223028256) (lf 175926223028256)) (node (lf 942187) (lf 122608834625572) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 747678904822841364) (lf 2056383) (lf 2056383))) (node (node (lf 778273) (lf 8265006115321614434320) (lf 778273) (lf 778273)) (node (lf 128106595147973) (lf 113262583201856) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 1044950569250971730) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359007) (lf 120958627840036) (lf 3359007) (lf 3359007))) (node (node (lf 1035923583015338118) (lf 8043681221830785957916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 1080983771027472474) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 134151559610406) (lf 16443662515) (lf 16443662515)) (node (lf 3178833) (lf 101167016017970) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1206973497100812292) (lf 85766403588124) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 135801968320663) (lf 1117015860944044072) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555816989) (lf 14093639762) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615707) (lf 990873288056143884) (lf 8389615707) (lf 8389615707))) (node (node (lf 450583) (lf 14631067738) (lf 450583) (lf 450583)) (node (lf 1613893) (lf 131953475846196) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1098983323579875366) (lf 1876069) (lf 1876069)) (node (lf 8657838145) (lf 8560090972305744085012) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826971) (lf 113259361976336) (lf 1826971) (lf 1826971)) (node (lf 129206509478091) (lf 9150666030031676768320) (lf 129206509478091) (lf 129206509478091)) (node (lf 137454927306954) (lf 1507340) (lf 137454927306954) (lf 137454927306954)) (node (lf 3309867) (lf 7248412708) (lf 3309867) (lf 3309867))) (node (node (lf 11142328850567594819598) (lf 138548935098396) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 9150593980134220103758) (lf 1761367) (lf 1761367)) (node (lf 136905641320629) (lf 11946033202) (lf 136905641320629) (lf 136905641320629)) (node (lf 3391835) (lf 107764488437828) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 9003056050843736145988) (lf 77978150488493595035746308)) (node (lf 102816619602099) (lf 12214255656) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002144061472918) (lf 8855419057754612645974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130791) (lf 127556503011396) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892968591) (lf 864790095440904244) (lf 13892968591) (lf 13892968591)) (node (lf 11585104751532957843482) (lf 119858445107246) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1135030266232406172) (lf 14965571596) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 14020102025499227553884) (lf 115461069619212) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3959644171) (lf 7379400270195359711248) (lf 3959644171) (lf 3959644171)) (node (lf 98531217821732469624815622) (lf 105565599039546) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 122610311954524) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 91262283989028) (lf 3326211) (lf 3326211))) (node (node (lf 15101075617) (lf 900805692213231644) (lf 15101075617) (lf 15101075617)) (node (lf 44535523139655) (lf 138551887888456) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 115458653700116) (lf 16040911055) (lf 16040911055)) (node (lf 3350935) (lf 990883183661285414) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 134148204101712) (lf 4630618117)) (node (lf 64324987412501) (lf 13422362664) (lf 64324987412501) (lf 64324987412501)) (node (lf 1117015867454570696) (lf 107764958093380) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872528070710259515480) (lf 14764703824) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 5570453523) (lf 864793393975787578) (lf 5570453523) (lf 5570453523)) (node (lf 16980025501) (lf 918836590645035060) (lf 16980025501) (lf 16980025501)) (node (lf 106390194929471084095471648) (lf 882810540257738772) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 974959) (lf 127550597431308) (lf 974959) (lf 974959))) (node (node (lf 10478164982626875817996) (lf 98965710602256) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 57729259987013) (lf 109964048269376) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 972886377539240006) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326229) (lf 891810587452260388) (lf 3326229) (lf 3326229))) (node (node (lf 30239724216359) (lf 7379535384781250838556) (lf 30239724216359) (lf 30239724216359)) (node (lf 53331750412361) (lf 14362968150) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248952553) (lf 14764703780) (lf 17248952553) (lf 17248952553)) (node (lf 3227975) (lf 111056043720746) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 65424633258023) (lf 1135020364117164072) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139083) (lf 1564856) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956185305) (lf 15570141288) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10182836931262867980292) (lf 13422362659) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1581241) (lf 9298059832039456702516) (lf 1581241) (lf 1581241)) (node (lf 1892581) (lf 118753631862820) (lf 1892581) (lf 1892581)) (node (lf 1958111) (lf 747678909252026388) (lf 1958111) (lf 1958111))) (node (node (lf 188431) (lf 7600959357463881646096) (lf 188431) (lf 188431)) (node (lf 118760746303684) (lf 119859653066816) (lf 118760746303684) (lf 118760746303684)) (node (lf 1080992019110461640) (lf 1044953873624399960) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522847) (lf 107757508788260) (lf 3522847) (lf 3522847))) (node (node (lf 162730472685604) (lf 13691486236) (lf 162730472685604) (lf 162730472685604)) (node (lf 12470512451469747699730) (lf 1117015866581385312) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315699) (lf 13288128554) (lf 16846315699) (lf 16846315699)) (node (lf 3293521) (lf 909824986633027634) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1171471) (lf 900805692213190684) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651826838) (lf 7600869301964008489006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567305453124927516) (lf 14764703807) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16980599019) (lf 107756703219724) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 15033983072) (lf 12282159251) (lf 12282159251)) (node (lf 1459221259480481796) (lf 9298239976024551850036) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047258149) (lf 118760074313770) (lf 7047258149) (lf 7047258149)) (node (lf 17249050817) (lf 1044936278552674324) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564815) (lf 9150512881256066826256) (lf 1564815) (lf 1564815)) (node (lf 129206375243915) (lf 963882483865796680) (lf 129206375243915) (lf 129206375243915)) (node (lf 1639371844329750628) (lf 655372) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3457327) (lf 118754504278052) (lf 3457327) (lf 3457327))) (node (node (lf 131403384938639) (lf 9298239962830412316700) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254343) (lf 119861129461846) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641205941) (lf 134152364916786) (lf 136905641205941) (lf 136905641205941)) (node (lf 3277149) (lf 115461069619280) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 990900775847329862) (lf 1335429)) (node (lf 133602810945683) (lf 900825483422728232) (lf 133602810945683) (lf 133602810945683)) (node (lf 66526426882121) (lf 9298167937122211463254) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577880247) (lf 115462009143366) (lf 16577880247) (lf 16577880247))) (node (node (lf 44532435656717) (lf 12080144436) (lf 44532435656717) (lf 44532435656717)) (node (lf 138001260109979) (lf 138550143057966) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 14966784012) (lf 778327) (lf 778327)) (node (lf 141304224719069) (lf 134152767569932) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550643867) (lf 864770297587630096) (lf 12550643867) (lf 12550643867)) (node (lf 127008023060679) (lf 8265042167208377647162) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 1004411581708681284) (lf 15638257831) (lf 15638257831)) (node (lf 3244301) (lf 945847186716147748) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 1008892084880736284) (lf 319523) (lf 319523)) (node (lf 100949364644900102929465414) (lf 9150566955237920948296) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1974385) (lf 9932996628) (lf 1974385) (lf 1974385)) (node (lf 3473729) (lf 101167015542826) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221666949) (lf 3277175) (lf 1044953868054364248) (lf 13221666949)) (node (lf 101716973740181) (lf 113263388508200) (lf 101716973740181) (lf 101716973740181)) (node (lf 1117015867454570696) (lf 1826828) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905775554793) (lf 118761349382226) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161191059) (lf 1135009371618508858) (lf 14161191059) (lf 14161191059)) (node (lf 516155) (lf 7600923348458071916596) (lf 516155) (lf 516155)) (node (lf 1153045214564942040) (lf 1004421474092253204) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105595) (lf 101165002162196) (lf 2105595) (lf 2105595))) (node (node (lf 10805813397) (lf 100065222246416) (lf 10805813397) (lf 10805813397)) (node (lf 48933703852101) (lf 8855337980866691924032) (lf 48933703852101) (lf 48933703852101)) (node (lf 108807751488355205487820872) (lf 1044946171204460618) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3473689) (lf 1044932977064558628) (lf 3473689) (lf 3473689))) (node (node (lf 56628540137479) (lf 105563585773596) (lf 56628540137479) (lf 56628540137479)) (node (lf 53331750412305) (lf 16644669560) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679251) (lf 11140415526) (lf 7852679251) (lf 7852679251)) (node (lf 3162443) (lf 134148203872298) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2885804043) (lf 3539327) (lf 2885804043) (lf 2885804043)) (node (lf 11437512784544503480342) (lf 16107044904) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 138003407855771) (lf 13288333382) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445854497302812360920) (lf 747678904554258444) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85771907383428) (lf 1671331) (lf 85771907383428) (lf 85771907383428)) (node (lf 565315) (lf 1135019268364009524) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 134155384815652) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 81369229508628) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 8855337954478412857360) (lf 1319067) (lf 1319067)) (node (lf 127557845983428) (lf 138551351017536) (lf 127557845983428) (lf 127557845983428)) (node (lf 1925227) (lf 1098997069152944216) (lf 1925227) (lf 1925227)) (node (lf 3260709) (lf 108857020432420) (lf 3260709) (lf 3260709))) (node (node (lf 58827831894059) (lf 113260167282716) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410953375891) (lf 119860592590926) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867123) (lf 14496235562) (lf 68727597867123) (lf 68727597867123)) (node (lf 3277139) (lf 1098976173398556722) (lf 3277139) (lf 3277139)))) (node (node (node (lf 5301739535) (lf 1116982328255512604) (lf 5301739535) (lf 5301739535)) (node (lf 136902151184567) (lf 7379535394676855488558) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709890977949) (lf 15570108511) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846315707) (lf 801731996492808204) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 16912769148) (lf 14429905047) (lf 14429905047)) (node (lf 125907840311429) (lf 7379562420672666271798) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564549) (lf 972882534818578482) (lf 7852564549) (lf 7852564549)) (node (lf 17248952545) (lf 9002902902068126203924) (lf 17248952545) (lf 17248952545))) (node (node (lf 2214830097) (lf 123154966773776) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478226456770) (lf 1135019269706186824) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1957999) (lf 15570108428) (lf 1957999) (lf 1957999)) (node (lf 3277107) (lf 1099005860212703268) (lf 3277107) (lf 3277107))) (node (node (lf 1974447) (lf 11677319208) (lf 1974447) (lf 1974447)) (node (lf 103367511432038939215052822) (lf 138552827412566) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135043461982863540) (lf 1507408) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3375457) (lf 12348915792) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 990907372917112912) (lf 1204363)) (node (lf 6863008549520194945170) (lf 963875879145439272) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510288969) (lf 9150593986731289870426) (lf 6510288969) (lf 6510288969)) (node (lf 9150697582724241866934) (lf 13288439878) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035389081661512728588) (lf 864791194952532022) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1532085) (lf 9150593962542034059310) (lf 1532085) (lf 1532085)) (node (lf 1827031) (lf 122609640030220) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975708) (lf 115454224498700) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111115) (lf 9664004112) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489772093634) (lf 123157785346106) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781927) (lf 972885278027612228) (lf 16577781927) (lf 16577781927)) (node (lf 3375377) (lf 1098969576328445988) (lf 3375377) (lf 3375377))) (node (node (lf 1466531) (lf 7379481341585722294300) (lf 1466531) (lf 1466531)) (node (lf 100949364644899552838074382) (lf 9298167929425630068808) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722695761) (lf 11945787428) (lf 62129722695761) (lf 62129722695761)) (node (lf 3178821) (lf 107764488110122) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (node (lf 134702322573461) (lf 123158993305640) (lf 134702322573461) (lf 134702322573461)) (node (lf 67626206978123) (lf 1564708) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775456441) (lf 134154512400466) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161240211) (lf 927847087293972544) (lf 14161240211) (lf 14161240211)) (node (lf 1564859) (lf 8855301945472603127860) (lf 1564859) (lf 1564859)) (node (lf 1153045214564909216) (lf 122606686879780) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2105535) (lf 81369229459476) (lf 2105535) (lf 2105535))) (node (node (lf 990879889489084564) (lf 918839886764048400) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12101460473106039095364) (lf 963882483328925760) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 132506789404873) (lf 122610311200848) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391773) (lf 111063023042596) (lf 3391773) (lf 3391773))) (node (node (lf 127005875364007) (lf 9298023790048298139676) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843385361) (lf 1080981572004216918) (lf 62127843385361) (lf 62127843385361)) (node (lf 7718199347) (lf 115459861659686) (lf 7718199347) (lf 7718199347)) (node (lf 3293515) (lf 891813893235064882) (lf 3293515) (lf 3293515)))) (node (node (node (lf 111061010333835) (lf 864780748316999696) (lf 111061010333835) (lf 111061010333835)) (node (lf 101717107859607) (lf 1008923970718318632) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 14966931530) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302006923448) (lf 891794094777597964) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 98966516703364) (lf 123158993854560) (lf 98966516703364) (lf 98966516703364)) (node (lf 1614019) (lf 9298086853637220974644) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 122607895887910) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 7231925398996240449556) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826977) (lf 13691387920) (lf 1826977) (lf 1826977)) (node (lf 12175328513094792527882) (lf 8855419045659984740416) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742763) (lf 294924) (lf 7315742763) (lf 7315742763)) (node (lf 3211559) (lf 115454224498724) (lf 3211559) (lf 3211559))) (node (node (lf 25841409253391) (lf 119857237147676) (lf 25841409253391) (lf 25841409253391)) (node (lf 981902380672499858) (lf 138552290541646) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676557187077582389300) (lf 16375513130) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3424599) (lf 107764488208452) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9731956875) (lf 13691543592) (lf 9731956875) (lf 9731956875)) (node (lf 1116998273120780468) (lf 8855301942174068244526) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 123709890863261) (lf 1826924) (lf 123709890863261) (lf 123709890863261)) (node (lf 9298289549712696230074) (lf 97859890659340) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1261056276323024916) (lf 1135024764781297750) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1026930679425286276) (lf 8265042165009354391606) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241477) (lf 1099000916571226162) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 81371108868116) (lf 3162371) (lf 3162371))) (node (node (lf 532513) (lf 8265105194513416765456) (lf 532513) (lf 532513)) (node (lf 8634058124478159274122) (lf 8855365006862502707272) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927727) (lf 91269397528596) (lf 7449927727) (lf 7449927727)) (node (lf 3359031) (lf 801731998506172454) (lf 3359031) (lf 3359031))) (node (node (lf 131954281660560) (lf 112162266054696) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804250415303) (lf 138553095848026) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 15570763880) (lf 2023543) (lf 2023543)) (node (lf 3490145) (lf 1044956072177893468) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90119) (lf 3260771) (lf 1098986069003206724) (lf 90119)) (node (lf 63225878470707) (lf 1080962874132037672) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798002144061571270) (lf 138554572243056) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 115461874925636) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706443) (lf 11677491246) (lf 13892706443) (lf 13892706443)) (node (lf 32439015923739) (lf 13691633710) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135030266232520860) (lf 81370235961356) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727329366109) (lf 97861903990796) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269787) (lf 702640709391581200) (lf 1269787) (lf 1269787)) (node (lf 56630687883271) (lf 123157516910646) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047274535) (lf 118760075100248) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 1044916484659019796) (lf 3285391) (lf 3285391))) (node (node (lf 10805813393) (lf 9150593946049359642640) (lf 10805813393) (lf 10805813393)) (node (lf 120960038027460) (lf 123158724870216) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194287) (lf 108861583835156) (lf 16175194287) (lf 16175194287)) (node (lf 3473723) (lf 9002920926362240368678) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1089541) (lf 3539313) (lf 120953527566416) (lf 1089541)) (node (lf 1482805) (lf 1135012667535654952) (lf 1482805) (lf 1482805)) (node (lf 136904298930391) (lf 9298276037806919712880) (lf 136904298930391) (lf 136904298930391)) (node (lf 70926621122665) (lf 134153975529546) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1543675923) (lf 1080963977066709046) (lf 1543675923) (lf 1543675923)) (node (lf 2072769) (lf 8264961099116549947444) (lf 2072769) (lf 2072769)) (node (lf 106390194929471084095537232) (lf 860278798225293332) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1007735) (lf 134148203872268) (lf 1007735) (lf 1007735))) (node (node (lf 18143888187405) (lf 7084360451406527102992) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 9150666026733141884986) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 1099000917779185732) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178773) (lf 134148203560996) (lf 3178773) (lf 3178773))) (node (node (lf 88255274414891845003001860) (lf 8855247889082935050268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1071978770998050958) (lf 981897982155374670) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323209296) (lf 655396) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3342661) (lf 120958627840042) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (node (lf 1098979476296319124) (lf 981897974504865832) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733439179) (lf 1826858) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238745) (lf 127558113624156) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1946329093) (lf 1080969474624847936) (lf 1946329093) (lf 1946329093)) (node (lf 175930450911294) (lf 8043681235024925491252) (lf 175930450911294) (lf 175930450911294)) (node (lf 876611) (lf 111057050353700) (lf 876611) (lf 876611)) (node (lf 2023663) (lf 6567788569145960087572) (lf 2023663) (lf 2023663))) (node (node (lf 221207) (lf 8855301925681393827856) (lf 221207) (lf 221207)) (node (lf 128107668906183) (lf 8265069192104676802624) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803273) (lf 122609640243282) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440927) (lf 127555697704996) (lf 3440927) (lf 3440927))) (node (node (lf 1035927981061849222) (lf 8265042150715703230492) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 63228026216531) (lf 1117012568046501978) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880275) (lf 11945787434) (lf 16577880275) (lf 16577880275)) (node (lf 3211601) (lf 9002893911361545863218) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1206980094371930122) (lf 810737553593761820) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 7010591510958326464662) (lf 1135030259721961512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 14496235583) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615675) (lf 1044916484389896204) (lf 8389615675) (lf 8389615675))) (node (node (lf 712727) (lf 15033172003) (lf 712727) (lf 712727)) (node (lf 1459221259681833026) (lf 136351522422836) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7315726437) (lf 1099000915765919782) (lf 7315726437) (lf 7315726437)) (node (lf 17249050873) (lf 801722104780570644) (lf 17249050873) (lf 17249050873))) (node (node (lf 1237135) (lf 8043708236831480463376) (lf 1237135) (lf 1237135)) (node (lf 113813212455051) (lf 9298239982621621616704) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930667) (lf 13153894412) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326251) (lf 134148203872292) (lf 3326251) (lf 3326251))) (node (node (lf 11745419407) (lf 8855419025868775440412) (lf 11745419407) (lf 11745419407)) (node (lf 48934106587207) (lf 9298167932724164952142) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664576181) (lf 118759201898546) (lf 139104664576181) (lf 139104664576181)) (node (lf 3490139) (lf 1044943977549987910) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 1098986069003436100) (lf 1106053)) (node (lf 100617462112403) (lf 1008906378532012072) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798001593970114710) (lf 9150566962934502342742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 13154222148) (lf 16712130775) (lf 16712130775))) (node (node (lf 7600842263877932630150) (lf 864790088998453300) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824091) (lf 123156980039726) (lf 12550824091) (lf 12550824091)) (node (lf 1826911) (lf 105014500835340) (lf 1826911) (lf 1826911)) (node (lf 139105067245789) (lf 118759604551692) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107389979) (lf 85771570872336) (lf 6107389979) (lf 6107389979)) (node (lf 118211393167559) (lf 7600959380553625829434) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040927463) (lf 127555697705055) (lf 16040927463) (lf 16040927463)) (node (lf 3408135) (lf 801731996492808228) (lf 3408135) (lf 3408135))) (node (node (lf 1008911880453062800) (lf 112160655343644) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535523139599) (lf 8265105225299742343240) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040911023) (lf 118757188632596) (lf 16040911023) (lf 16040911023)) (node (lf 3375425) (lf 91266713518118) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3309941) (lf 8560280160873489334360) (lf 2483200005)) (node (lf 64324987297813) (lf 1008916274136809512) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159866687688) (lf 115461539487826) (lf 123159866687688) (lf 123159866687688)) (node (lf 13872496543863466164312) (lf 15570108496) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10134659219) (lf 12483584058) (lf 10134659219) (lf 10134659219)) (node (lf 2072733) (lf 102266661453876) (lf 2072733) (lf 2072733)) (node (lf 106390194929471083827036192) (lf 122605479264276) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 974943) (lf 1099005860212703244) (lf 974943) (lf 974943))) (node (node (lf 10537361557) (lf 8043591143241168617488) (lf 10537361557) (lf 10537361557)) (node (lf 48933703852103) (lf 7896107289032050409536) (lf 48933703852103) (lf 48933703852103)) (node (lf 66528037642281) (lf 1099000917913403462) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375385) (lf 97861903990820) (lf 3375385) (lf 3375385))) (node (node (lf 56628003282983) (lf 102265050841116) (lf 56628003282983) (lf 56628003282983)) (node (lf 62127843434569) (lf 14631403610) (lf 62127843434569) (lf 62127843434569)) (node (lf 140753663541480) (lf 15570108452) (lf 140753663541480) (lf 140753663541480)) (node (lf 3260743) (lf 118753162035242) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1812045835) (lf 3383707) (lf 1812045835) (lf 1812045835)) (node (lf 65424633159703) (lf 14362001448) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733373595) (lf 1827000) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956185273) (lf 134155988795496) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 99516339626131) (lf 13422362691) (lf 99516339626131) (lf 99516339626131)) (node (lf 17248559289) (lf 13691682868) (lf 17248559289) (lf 17248559289)) (node (lf 1925349) (lf 122610042732580) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 9002758786880050085908) (lf 1958079) (lf 1958079))) (node (node (lf 516119) (lf 109960827043856) (lf 516119) (lf 516119)) (node (lf 127556839325892) (lf 123158187999296) (lf 127556839325892) (lf 127556839325892)) (node (lf 1117020816129425608) (lf 1044953867785855064) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178789) (lf 1044942872669356068) (lf 3178789) (lf 3178789))) (node (node (lf 162734700568614) (lf 981896879422521372) (lf 162734700568614) (lf 162734700568614)) (node (lf 12470512453668770955282) (lf 1135030265090900064) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16309182643) (lf 13556596778) (lf 16309182643) (lf 16309182643)) (node (lf 3342673) (lf 945853783786258482) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1140973579) (lf 900805692213452828) (lf 1140973579) (lf 1140973579)) (node (lf 9076653868811560468630) (lf 98967723868206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1567320846489067548) (lf 14764728412) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 16980599003) (lf 5369004044) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 16107044899) (lf 14429642899) (lf 14429642899)) (node (lf 125907840344261) (lf 7084387493895012302902) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 882810542271004722) (lf 7852630117) (lf 7852630117)) (node (lf 17249018097) (lf 101165002752020) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826959) (lf 9298086833846011674640) (lf 1826959) (lf 1826959)) (node (lf 129207314800843) (lf 981896882375311432) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639378441600868458) (lf 14093533196) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3506479) (lf 1098997064119549988) (lf 3506479) (lf 3506479))) (node (node (lf 1071961176664227982) (lf 810743593928343592) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426781003847) (lf 123159664394326) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461493) (lf 13154844740) (lf 139104664461493) (lf 139104664461493)) (node (lf 3293533) (lf 118759604551760) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1138823) (lf 3260781) (lf 945866977925791818) (lf 1138823)) (node (lf 102816619585683) (lf 112163071459368) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973401673) (lf 9150666042126304673878) (lf 5973401673) (lf 5973401673)) (node (lf 16577781975) (lf 118760544075846) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224996691971784716) (lf 963869287243235380) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1126004372998078618) (lf 8265105211006091182126) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778319) (lf 107764957872140) (lf 778319) (lf 778319)) (node (lf 17249050869) (lf 107757508788236) (lf 17249050869) (lf 17249050869))) (node (node (lf 14698127515) (lf 900799095143464976) (lf 14698127515) (lf 14698127515)) (node (lf 118210990497927) (lf 9298059835337991585850) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 122608700489796) (lf 16040911047) (lf 16040911047)) (node (lf 3260685) (lf 990883183660941348) (lf 3260685) (lf 3260685))) (node (node (lf 352291) (lf 1080949679992406044) (lf 352291) (lf 352291)) (node (lf 100948774286038799349235726) (lf 9298140907827865796680) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856946281) (lf 134150351650836) (lf 62129856946281) (lf 62129856946281)) (node (lf 3506497) (lf 97861903990826) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13154549893) (lf 3375481) (lf 1044956067077619804) (lf 13154549893)) (node (lf 134702591025331) (lf 1671208) (lf 134702591025331) (lf 134702591025331)) (node (lf 136354476007624) (lf 12819005460) (lf 136354476007624) (lf 136354476007624)) (node (lf 136905775554777) (lf 120960372670546) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12013723795) (lf 900825489529700416) (lf 12013723795) (lf 12013723795)) (node (lf 516151) (lf 105565196386356) (lf 516151) (lf 516151)) (node (lf 1013431976714764448) (lf 1044916484390510612) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105591) (lf 882786895388770324) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682645) (lf 8264961079325340647440) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729796874309) (lf 9150485886046581620800) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 115454224498751) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490073) (lf 97863783039012) (lf 3490073) (lf 3490073))) (node (node (lf 88859811084653856798556166) (lf 8043645193033766928412) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843434513) (lf 16913105020) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679219) (lf 12349390886) (lf 7852679219) (lf 7852679219)) (node (lf 3195211) (lf 990910671452045354) (lf 3195211) (lf 3195211)))) (node (node (node (lf 5033517067) (lf 100066497421366) (lf 5033517067) (lf 5033517067)) (node (lf 101717107957927) (lf 16643981352) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 14966898758) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854497302812360888) (lf 81366679191564) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 98966516703378) (lf 1671235) (lf 98966516703378) (lf 98966516703378)) (node (lf 581699) (lf 113261777895476) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 105014500868134) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 1044916484390076436) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319063) (lf 9150485859658302554128) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 8043744292016778559552) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 1099000919121363032) (lf 7449976939) (lf 7449976939)) (node (lf 3309861) (lf 1044943972181000228) (lf 3309861) (lf 3309861))) (node (node (lf 10994736874783047434250) (lf 8265069172313467502620) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605092909203) (lf 123159127523406) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329415221) (lf 14764703786) (lf 68727329415221) (lf 68727329415221)) (node (lf 3293523) (lf 9002983983354093436978) (lf 3293523) (lf 3293523)))) (node (node (node (lf 3154239499) (lf 1134996726765027356) (lf 3154239499) (lf 3154239499)) (node (lf 136902151184565) (lf 102266258800686) (lf 136902151184565) (lf 136902151184565)) (node (lf 139103053766861) (lf 15571083368) (lf 139103053766861) (lf 139103053766861)) (node (lf 16846250203) (lf 91264834125836) (lf 16846250203) (lf 16846250203))) (node (node (lf 963870385950048390) (lf 1008923975214694486) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1026932878649893058) (lf 918844287360761910) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852564517) (lf 972875382422962226) (lf 7852564517) (lf 7852564517)) (node (lf 17248952513) (lf 909808493958610964) (lf 17248952513) (lf 17248952513))) (node (node (lf 4362346525) (lf 131951059927056) (lf 4362346525) (lf 4362346525)) (node (lf 8043708269824413548682) (lf 113263120072776) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211051) (lf 884748) (lf 7584211051) (lf 7584211051)) (node (lf 3309875) (lf 134148204101668) (lf 3309875) (lf 3309875))) (node (node (lf 1581201) (lf 1135002771930857512) (lf 1581201) (lf 1581201)) (node (lf 119311441748167) (lf 123159932829786) (lf 119311441748167) (lf 119311441748167)) (node (lf 1117027414004498612) (lf 14094368850) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 3408225) (lf 134152767570000) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 1044950569250865232) (lf 1335435)) (node (lf 8929061901273753084066) (lf 981890277923356712) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8120967257) (lf 9298239996915272777818) (lf 8120967257) (lf 8120967257)) (node (lf 2039929) (lf 134153707094086) (lf 2039929) (lf 2039929))) (node (node (lf 1225023081257508878) (lf 927841589735833654) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 1532061) (lf 9150666020136072118318) (lf 1532061) (lf 1532061)) (node (lf 1827023) (lf 118760074313740) (lf 1827023) (lf 1827023)) (node (lf 1056891) (lf 118753162035212) (lf 1056891) (lf 1056891))) (node (node (lf 14698373275) (lf 963849490866176016) (lf 14698373275) (lf 14698373275)) (node (lf 7896134315035445444742) (lf 131953878499386) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15503777959) (lf 1004421477313478724) (lf 15503777959) (lf 15503777959)) (node (lf 3440913) (lf 97859890659364) (lf 3440913) (lf 3440913))) (node (node (lf 29139809902597) (lf 95667980976156) (lf 29139809902597) (lf 29139809902597)) (node (lf 131405532717255) (lf 9150666034429723279432) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926084186193) (lf 1507364) (lf 70926084186193) (lf 70926084186193)) (node (lf 3195205) (lf 111063023042602) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9666409167489918418951) (lf 3506553) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 12416622741) (lf 131955086458920) (lf 12416622741) (lf 12416622741)) (node (lf 51133398212635) (lf 778276) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775325369) (lf 120960775323736) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161436819) (lf 12885426211) (lf 14161436819) (lf 14161436819)) (node (lf 1564855) (lf 9298023803242437673012) (lf 1564855) (lf 1564855)) (node (lf 876645) (lf 122607492284452) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 972858889278357524) (lf 2056439) (lf 2056439))) (node (node (lf 270363) (lf 7600923328666862616592) (lf 270363) (lf 270363)) (node (lf 12101532535098593321030) (lf 1008918479602712640) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 136904835915977) (lf 127550328922192) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473693) (lf 12348686372) (lf 3473693) (lf 3473693))) (node (node (lf 127005875298439) (lf 918844285615931420) (lf 127005875298439) (lf 127005875298439)) (node (lf 62128917192721) (lf 1117010369023246422) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577896691) (lf 118758396592166) (lf 16577896691) (lf 16577896691)) (node (lf 3342667) (lf 101167015788594) (lf 3342667) (lf 3342667)))) (node (node (node (lf 15944059559947) (lf 10939924496) (lf 15944059559947) (lf 15944059559947)) (node (lf 135802102669479) (lf 1135024762163740712) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 1564752) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854496202495295672) (lf 909808493555515404) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1237015) (lf 131955086876784) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 117659824472116) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1004410480183771174) (lf 1990851) (lf 1990851)) (node (lf 8658034753) (lf 7305712375291212873748) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269911) (lf 981896878617214992) (lf 1269911) (lf 1269911)) (node (lf 12175328519691862294538) (lf 9298140903429819285568) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7181262891) (lf 11140382732) (lf 7181262891) (lf 7181262891)) (node (lf 3424553) (lf 118753162035236) (lf 3424553) (lf 3424553))) (node (node (lf 61026049810471) (lf 123155772080156) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089988771729391762) (lf 8265105228598277226574) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724918087124272316468) (lf 12349489202) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3490135) (lf 945863686236028996) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9731956871) (lf 1335336) (lf 9731956871) (lf 9731956871)) (node (lf 136351858475188) (lf 918844286823890990) (lf 136351858475188) (lf 136351858475188)) (node (lf 139103322218653) (lf 16375513151) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 12348375052) (lf 2072701) (lf 2072701))) (node (node (lf 1261056276323024916) (lf 1117015863829921888) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1026932878448541828) (lf 13691699254) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547845) (lf 107764958822468) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 1098959680724140052) (lf 3187075) (lf 3187075))) (node (node (lf 794657) (lf 8855401004873196158992) (lf 794657) (lf 794657)) (node (lf 121509793849541) (lf 9150512912042392404040) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449731119) (lf 9932455956) (lf 7449731119) (lf 7449731119)) (node (lf 3424567) (lf 8117369124431514189862) (lf 3424567) (lf 3424567))) (node (node (lf 1466419) (lf 927840484519739432) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 131956428636256) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147507) (lf 1507436) (lf 8121147507) (lf 8121147507)) (node (lf 3514795) (lf 120958627971164) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155659) (lf 3309923) (lf 8560262135479863541828) (lf 155659)) (node (lf 92487031301390908245950482) (lf 1135006070465789992) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8191327264458147414166) (lf 138555109113976) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113038991888536552793096246) (lf 118760409858116) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 11745222791) (lf 819754099167117364) (lf 11745222791) (lf 11745222791)) (node (lf 11585104751532957909034) (lf 113261375242286) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9298167940976811278492) (lf 122605478772748) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 14020102025499227619436) (lf 1044932977064558604) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3959660571) (lf 6641530507245635469328) (lf 3959660571) (lf 3959660571)) (node (lf 98531217821735768226848834) (lf 131953610063926) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449927719) (lf 118759604609112) (lf 7449927719) (lf 7449927719)) (node (lf 3293443) (lf 9003056024455457079316) (lf 3293443) (lf 3293443))) (node (node (lf 15100813469) (lf 9298167898639304491024) (lf 15100813469) (lf 15100813469)) (node (lf 14765629636) (lf 131954818023496) (lf 14765629636) (lf 14765629636)) (node (lf 16040943823) (lf 111060607123476) (lf 16040943823) (lf 16040943823)) (node (lf 3506491) (lf 945847186716491814) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3178869) (lf 127550597431376) (lf 1409392645)) (node (lf 29140480991253) (lf 112163608395816) (lf 29140480991253) (lf 29140480991253)) (node (lf 136903762043081) (lf 1564767) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528306077785) (lf 14093533264) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3422724115) (lf 1116992774085738550) (lf 3422724115) (lf 3422724115)) (node (lf 1482909) (lf 7084387492795500675124) (lf 1482909) (lf 1482909)) (node (lf 106389051217826615441096736) (lf 1004400583371014164) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1007727) (lf 990910671452045324) (lf 1007727) (lf 1007727))) (node (node (lf 51129237020685) (lf 7379508356586416799760) (lf 51129237020685) (lf 51129237020685)) (node (lf 44535120453701) (lf 918844288031850560) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454227497) (lf 122608834707526) (lf 62129454227497) (lf 62129454227497)) (node (lf 3277077) (lf 101167015542820) (lf 3277077) (lf 3277077))) (node (node (lf 10773348927598900822020) (lf 7379517370382741323804) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1071978770998018190) (lf 1008919579919646798) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132188991568) (lf 14093533220) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3162439) (lf 127555697705002) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 1008919572671741992) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 12819251250) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905641238713) (lf 14764834908) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3557007381) (lf 1116998271643877440) (lf 3557007381) (lf 3557007381)) (node (lf 1441222253865320480) (lf 8265042163909842763828) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 876579) (lf 6375997476) (lf 876579) (lf 876579)) (node (lf 2023647) (lf 7231871355800711905300) (lf 2023647) (lf 2023647))) (node (node (lf 221199) (lf 9298023783451228373008) (lf 221199) (lf 221199)) (node (lf 128107668906181) (lf 8855365002464456196160) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579048063176) (lf 990910678095855704) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473695) (lf 12348915748) (lf 3473695) (lf 3473695))) (node (node (lf 8486322024707295297670) (lf 8855337961075482624028) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033618214931) (lf 1135026966556016730) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880243) (lf 1507370) (lf 16577880243) (lf 16577880243)) (node (lf 3244369) (lf 891810588123512882) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1206980094170578948) (lf 819744752848519196) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9076653869361651925158) (lf 1135039055815114792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057693) (lf 14496292952) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255135803) (lf 91262015537164) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838659591) (lf 15033720928) (lf 5838659591) (lf 5838659591)) (node (lf 11953940559313576148996) (lf 138550545711156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852597349) (lf 12819300394) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 891813891221798932) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564823) (lf 8265069165716397735952) (lf 1564823) (lf 1564823)) (node (lf 129207314784459) (lf 927853686846767176) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930661) (lf 13288128524) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359023) (lf 990910671452045348) (lf 3359023) (lf 3359023))) (node (node (lf 16040452263) (lf 8855446047466539712540) (lf 16040452263) (lf 16040452263)) (node (lf 65426915254355) (lf 9150666037728258162766) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104933028069) (lf 127555295051826) (lf 139104933028069) (lf 139104933028069)) (node (lf 3178845) (lf 1044946176573243466) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 909835981749305414) (lf 1138821)) (node (lf 133602945179827) (lf 900822184887795752) (lf 133602945179827) (lf 133602945179827)) (node (lf 1777753) (lf 8855446079352376918102) (lf 1777753) (lf 1777753)) (node (lf 16712130743) (lf 134153572876356) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 112162266964020) (lf 1187857) (lf 1187857)) (node (lf 16845856947) (lf 131953073193006) (lf 16845856947) (lf 16845856947)) (node (lf 794719) (lf 122606686879756) (lf 794719) (lf 794719)) (node (lf 16980599029) (lf 127555697704972) (lf 16980599029) (lf 16980599029))) (node (node (lf 10537361555) (lf 8264843985735028801552) (lf 10537361555) (lf 10537361555)) (node (lf 127007486189767) (lf 109963645616186) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577798375) (lf 12819300460) (lf 16577798375) (lf 16577798375)) (node (lf 3457287) (lf 101166210138148) (lf 3457287) (lf 3457287))) (node (node (lf 1335331) (lf 927827290380107804) (lf 1335331) (lf 1335331)) (node (lf 61028331806791) (lf 9150548940839411433544) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040714415) (lf 120956211920916) (lf 16040714415) (lf 16040714415)) (node (lf 3408193) (lf 9002956955159259398182) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3342709) (lf 990910672525819992) (lf 4630683653)) (node (lf 1387172460461703188) (lf 1080973869248479272) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136354476007638) (lf 1564684) (lf 136354476007638) (lf 136354476007638)) (node (lf 13872528070710259417176) (lf 884816) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 10403094675) (lf 963872585778118714) (lf 10403094675) (lf 10403094675)) (node (lf 1135012671697354908) (lf 7379562419573154644020) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 141302345474265) (lf 972882532805312532) (lf 141302345474265) (lf 141302345474265)) (node (lf 909375) (lf 747678904554389524) (lf 909375) (lf 909375))) (node (node (lf 121506572230805) (lf 8264952072126085890064) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729796874311) (lf 8043681241621995257920) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129453998121) (lf 1004418179181199434) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408153) (lf 945853783786012708) (lf 3408153) (lf 3408153))) (node (node (lf 30239724199943) (lf 7379562406379015110684) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535523123217) (lf 15034056800) (lf 44535523123217) (lf 44535523123217)) (node (lf 1990771) (lf 884772) (lf 1990771) (lf 1990771)) (node (lf 3424585) (lf 120952453726250) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2885787659) (lf 3408255) (lf 2885787659) (lf 2885787659)) (node (lf 11437260579116744491030) (lf 14630469672) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 138003407855819) (lf 13154115652) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956054201) (lf 16375513196) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 99516339626117) (lf 1008916278633300040) (lf 99516339626117) (lf 99516339626117)) (node (lf 1581217) (lf 981896881033134132) (lf 1581217) (lf 1581217)) (node (lf 1990885) (lf 120952655151140) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 801722100888190996) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778263) (lf 8043681215233716191248) (lf 778263) (lf 778263)) (node (lf 1044953874296258756) (lf 131954281152576) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1117024664621465800) (lf 118760074477656) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3195173) (lf 107759387836452) (lf 3195173) (lf 3195173))) (node (node (lf 162734700568612) (lf 1008918477186793500) (lf 162734700568612) (lf 162734700568612)) (node (lf 102158438020456222074355730) (lf 1135039061183922288) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9224480056519836713138) (lf 655402) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3162451) (lf 1044932977064804402) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1140973575) (lf 10940022812) (lf 1140973575) (lf 1140973575)) (node (lf 106115288719541) (lf 8264952088618760306734) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709890977997) (lf 14967079004) (lf 123709890977997) (lf 123709890977997)) (node (lf 16980598971) (lf 118753161674764) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159239) (lf 16107462768) (lf 12282159239) (lf 12282159239)) (node (lf 112713432342661) (lf 7379535399074901999670) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 1004411580500721714) (lf 7315693637) (lf 7315693637)) (node (lf 17249018081) (lf 8560172037099036901396) (lf 17249018081) (lf 17249018081))) (node (node (lf 8191210140627507527822) (lf 117657408552976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416439435) (lf 1008918480139583560) (lf 120410416439435) (lf 120410416439435)) (node (lf 1639378441399517284) (lf 14496235532) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3522863) (lf 1044956066809085988) (lf 3522863) (lf 3522863))) (node (node (lf 1581231) (lf 864786790262095912) (lf 1581231) (lf 1581231)) (node (lf 65426781003799) (lf 131955757547606) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135043461982863588) (lf 13289062470) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3342685) (lf 120958627840080) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 990902974870585418) (lf 1204359)) (node (lf 133603213631667) (lf 927847081589604392) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120901719) (lf 9298276023513268551766) (lf 8120901719) (lf 8120901719)) (node (lf 16577781943) (lf 120959567364166) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035389081661512728588) (lf 1008905283517022260) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12953542837) (lf 9150548926545760272430) (lf 12953542837) (lf 12953542837)) (node (lf 1843423) (lf 122608834625548) (lf 1843423) (lf 1843423)) (node (lf 17249050845) (lf 1044943972181000204) (lf 17249050845) (lf 17249050845))) (node (node (lf 12550627475) (lf 112159850037264) (lf 12550627475) (lf 12550627475)) (node (lf 127008023109831) (lf 13691732026) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 945863686705791044) (lf 16040911015) (lf 16040911015)) (node (lf 3293453) (lf 1044926379994693668) (lf 3293453) (lf 3293453))) (node (node (lf 417827) (lf 1116978477548240924) (lf 417827) (lf 417827)) (node (lf 100949364644900102929465358) (lf 8855446071655795523656) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946257) (lf 11140382756) (lf 62129856946257) (lf 62129856946257)) (node (lf 3522881) (lf 1044932977064558634) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 3408249) (lf 1099005860212736104) (lf 1105927)) (node (lf 12148170901) (lf 117661435084840) (lf 12148170901) (lf 12148170901)) (node (lf 1794139) (lf 9932890132) (lf 1794139) (lf 1794139)) (node (lf 136905775554745) (lf 127557442535506) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161207443) (lf 900825483422752832) (lf 14161207443) (lf 14161207443)) (node (lf 516143) (lf 8043645206227906461748) (lf 516143) (lf 516143)) (node (lf 9445746397716005191840) (lf 1099000914557960212) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105583) (lf 891794094777729044) (lf 2105583) (lf 2105583))) (node (node (lf 14832378013) (lf 102264245534736) (lf 14832378013) (lf 14832378013)) (node (lf 57730333745221) (lf 9298059838636526469184) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751456828358694338600) (lf 122609640030288) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522841) (lf 107764488110116) (lf 3522841) (lf 3522841))) (node (node (lf 88859811120685952352403462) (lf 8265006121918684200988) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62128917192777) (lf 981902380201885782) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986896947) (lf 107763280150566) (lf 7986896947) (lf 7986896947)) (node (lf 3244363) (lf 1099005860212703274) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13624270987) (lf 1335363) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957911) (lf 16912449576) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 13557555274) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854497302812229816) (lf 801722100888010764) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 98966046916740) (lf 1671363) (lf 98966046916740) (lf 98966046916740)) (node (lf 614467) (lf 8265069185507607035956) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 860285396503117862) (lf 1892515) (lf 1892515)) (node (lf 8658067521) (lf 1098959680723828756) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 9298059812248247402512) (lf 1319055) (lf 1319055)) (node (lf 12175328519692063694914) (lf 8265105220901695832128) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255283307) (lf 127550597431391) (lf 8255283307) (lf 8255283307)) (node (lf 3326245) (lf 1098987168514752548) (lf 3326245) (lf 3326245))) (node (node (lf 10994736881380117200906) (lf 8855364982673246896156) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605361344659) (lf 131955220676686) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727597867061) (lf 15570108458) (lf 68727597867061) (lf 68727597867061)) (node (lf 3342675) (lf 9003056040948131495986) (lf 3342675) (lf 3342675)))) (node (node (node (lf 3154239495) (lf 105557613084712) (lf 3154239495) (lf 3154239495)) (node (lf 105565532897460) (lf 7379562416274619760686) (lf 105565532897460) (lf 105565532897460)) (node (lf 121510733389981) (lf 1564780) (lf 121510733389981) (lf 121510733389981)) (node (lf 16846250171) (lf 972868784883023884) (lf 16846250171) (lf 16846250171))) (node (node (lf 5972877333) (lf 1080981569252753494) (lf 5972877333) (lf 5972877333)) (node (lf 918844288368394372) (lf 109963377180726) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6778560549) (lf 1004421476105519154) (lf 6778560549) (lf 6778560549)) (node (lf 17248821441) (lf 945837291111841812) (lf 17248821441) (lf 17248821441))) (node (node (lf 6509830173) (lf 136349106503696) (lf 6509830173) (lf 6509830173)) (node (lf 8634004080183119200394) (lf 8043708267617806041160) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211023) (lf 16375513100) (lf 7584211023) (lf 7584211023)) (node (lf 3326259) (lf 801731996492840998) (lf 3326259) (lf 3326259))) (node (node (lf 1974465) (lf 864790088797028392) (lf 1974465) (lf 1974465)) (node (lf 135804250415315) (lf 131956025983066) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135041812513980596) (lf 14497022040) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3440993) (lf 990910677626093656) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597579) (lf 3457393) (lf 1098993765584617552) (lf 1597579)) (node (lf 8929043885775664726162) (lf 1008911876090232872) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8120901705) (lf 9150666047623862812768) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393833) (lf 13556645962) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1225023081257508876) (lf 12215148598) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 2072763) (lf 7600878312461798129716) (lf 2072763) (lf 2072763)) (node (lf 1843297) (lf 122610042732556) (lf 1843297) (lf 1843297)) (node (lf 1056887) (lf 120952453726220) (lf 1056887) (lf 1056887))) (node (node (lf 8043618171440365453450) (lf 1008885487810969616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486430125394151096454) (lf 138550948364346) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 1044942872669577284) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 12348375076) (lf 3457297) (lf 3457297))) (node (node (lf 10773132748219717271556) (lf 7084360458003596869660) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 113813078204559) (lf 9298239987019668127816) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323242088) (lf 13153894436) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227973) (lf 12348686378) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208351879) (lf 3539321) (lf 11208351879) (lf 11208351879)) (node (lf 16443187381) (lf 136353133035560) (lf 16443187381) (lf 16443187381)) (node (lf 104576584825608357357961242) (lf 1826852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283625) (lf 127557845188696) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7748434236364146507923) (lf 12886237248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564847) (lf 918844287226544180) (lf 1564847) (lf 1564847)) (node (lf 942181) (lf 107764957872164) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 1044916484390027284) (lf 2056431) (lf 2056431))) (node (node (lf 270359) (lf 105562780467216) (lf 270359) (lf 270359)) (node (lf 12101532535098593321028) (lf 1080976073640771648) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 136905372803301) (lf 972892974609006674) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490077) (lf 115461069619236) (lf 3490077) (lf 3490077))) (node (node (lf 819750800901554310) (lf 7600959364060951412764) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12396716473473078771784) (lf 1135024767532761174) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16846332147) (lf 120957419880486) (lf 16846332147) (lf 16846332147)) (node (lf 3359055) (lf 990893085037396018) (lf 3359055) (lf 3359055)))) (node (node (node (lf 15944059559941) (lf 1116982327450206224) (lf 15944059559941) (lf 15944059559941)) (node (lf 100617327796375) (lf 1008926169741606952) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 778320) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 81369229328396) (lf 2056315) (lf 2056315))) (node (node (lf 188435) (lf 13825761358) (lf 188435) (lf 188435)) (node (lf 1663171) (lf 119858847760436) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 945860936248999974) (lf 1990819) (lf 1990819)) (node (lf 8657969249) (lf 801722102901522452) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269903) (lf 1008918476381487120) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 8855446067257749012544) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 344076) (lf 16040943819) (lf 16040943819)) (node (lf 3162411) (lf 120952453726244) (lf 3162411) (lf 3162411))) (node (node (lf 11142328850567594852390) (lf 131951865233436) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1089990970752647314) (lf 8265123242996786741326) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13724936101522781798452) (lf 107764085456946) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3277145) (lf 972885284000301124) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11745239183) (lf 138546787147816) (lf 11745239183) (lf 11745239183)) (node (lf 136352328261814) (lf 7600959373956556062766) (lf 136352328261814) (lf 136352328261814)) (node (lf 139103053652125) (lf 16376127604) (lf 139103053652125) (lf 139103053652125)) (node (lf 68727732084845) (lf 118753161723916) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 153937533648916) (lf 1117024659922944112) (lf 153937533648916) (lf 153937533648916)) (node (lf 1630279) (lf 1008918478931623990) (lf 1630279) (lf 1630279)) (node (lf 134155989721284) (lf 122608835559494) (lf 134155989721284) (lf 134155989721284)) (node (lf 3219847) (lf 8560235087493820203028) (lf 3219847) (lf 3219847))) (node (node (lf 4362346513) (lf 9150548910053085855760) (lf 4362346513) (lf 4362346513)) (node (lf 120960038027460) (lf 9298086864632337252424) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194347) (lf 97866467393556) (lf 16175194347) (lf 16175194347)) (node (lf 3359035) (lf 801732000385220646) (lf 3359035) (lf 3359035))) (node (node (lf 32439284441139) (lf 12080021544) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116164807) (lf 136354475212896) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147495) (lf 16376070260) (lf 8121147495) (lf 8121147495)) (node (lf 3539297) (lf 1098999267706437724) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 548883) (lf 3342691) (lf 1044942872938086468) (lf 548883)) (node (lf 92487031319406406267060242) (lf 864791188308672552) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9076798002144061571222) (lf 8265123247394833252438) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130803) (lf 120959433146436) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706439) (lf 864790088797028387) (lf 13892706439) (lf 13892706439)) (node (lf 11585104751532957909018) (lf 117659421818926) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1135028616763637916) (lf 6375637004) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 14020102025499227619420) (lf 107764488110092) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6107144219) (lf 7084252365015470014480) (lf 6107144219) (lf 6107144219)) (node (lf 98531217785703672605851654) (lf 7379562422871689527354) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798631) (lf 122610043519064) (lf 7986798631) (lf 7986798631)) (node (lf 3318163) (lf 1098959680724369428) (lf 3318163) (lf 3318163))) (node (node (lf 15100813457) (lf 9150666003643397701648) (lf 15100813457) (lf 15100813457)) (node (lf 1695823) (lf 136352864600136) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 9932767252) (lf 16040943791) (lf 16040943791)) (node (lf 3522875) (lf 972868784883367974) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3228021) (lf 1099005860212703312) (lf 2483134469)) (node (lf 64324987412517) (lf 927851479636181032) (lf 64324987412517) (lf 64324987412517)) (node (lf 136904298930377) (lf 105013293342740) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872528070710259515496) (lf 14496235600) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5570207763) (lf 1135007172595253302) (lf 5570207763) (lf 5570207763)) (node (lf 2072757) (lf 7379535397975390371892) (lf 2072757) (lf 2072757)) (node (lf 106390194929471084095537184) (lf 122607895740436) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1007711) (lf 1044953867785797644) (lf 1007711) (lf 1007711))) (node (node (lf 10478164982626875818004) (lf 7600869285471334072336) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 48933166964805) (lf 7600959383852160712768) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731139051561) (lf 945864779774967878) (lf 57731139051561) (lf 57731139051561)) (node (lf 3293461) (lf 882803388063301668) (lf 3293461) (lf 3293461))) (node (node (lf 1368103) (lf 100066027552796) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 1080977173957705806) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194345) (lf 14496235556) (lf 16175194345) (lf 16175194345)) (node (lf 3211591) (lf 134152767569962) (lf 3211591) (lf 3211591)))) (node (node (node (lf 891803995751956615) (lf 3539325) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 30239992635415) (lf 1080977167783411752) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439131) (lf 14966734898) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905641107641) (lf 134155183489116) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3556941829) (lf 1135012670153392192) (lf 3556941829) (lf 3556941829)) (node (lf 1441222253865320480) (lf 8855337974269622157364) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 106994141370981130044981282) (lf 118760074313764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 8117315071340380995604) (lf 2023615) (lf 2023615))) (node (node (lf 778267) (lf 918844284810625040) (lf 778267) (lf 778267)) (node (lf 1044953874296258756) (lf 117660629778496) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1117024664621465828) (lf 1004423677678944344) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490079) (lf 134152767569956) (lf 3490079) (lf 3490079))) (node (node (lf 57727112241189) (lf 9150485866255372320796) (lf 57727112241189) (lf 57727112241189)) (node (lf 12470512453668972421186) (lf 1080987069562355808) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315731) (lf 13153894442) (lf 16846315731) (lf 16846315731)) (node (lf 3260753) (lf 9002902918560800620594) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1206980094371930116) (lf 864780749122306076) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 9076653869361651925142) (lf 1135043453861691432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567320846489067610) (lf 14967046232) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980599027) (lf 12348325900) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838921751) (lf 15033172035) (lf 5838921751) (lf 5838921751)) (node (lf 11953940559313576148996) (lf 8855446060660679245876) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258181) (lf 107764957872170) (lf 7047258181) (lf 7047258181)) (node (lf 17249050849) (lf 101165002522644) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826967) (lf 8855364976076177129488) (lf 1826967) (lf 1826967)) (node (lf 120410282221707) (lf 13691846728) (lf 120410282221707) (lf 120410282221707)) (node (lf 13429788193594314408036) (lf 13556596748) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440943) (lf 1044953867785797668) (lf 3440943) (lf 3440943))) (node (node (lf 16040452239) (lf 9150666010240467468316) (lf 16040452239) (lf 16040452239)) (node (lf 48934106587159) (lf 9298239990318203011150) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104933028021) (lf 11946262578) (lf 139104933028021) (lf 139104933028021)) (node (lf 3244381) (lf 111063023321162) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 945864778902536262) (lf 1204357)) (node (lf 133603213615283) (lf 1008908577555300392) (lf 133603213615283) (lf 133603213615283)) (node (lf 6510288983) (lf 9150593984532266614870) (lf 6510288983) (lf 6510288983)) (node (lf 16577880279) (lf 13288210502) (lf 16577880279) (lf 16577880279))) (node (node (lf 44531361898509) (lf 927840490224205876) (lf 44531361898509) (lf 44531361898509)) (node (lf 16845856923) (lf 136351119769646) (lf 16845856923) (lf 16845856923)) (node (lf 778331) (lf 122607492284428) (lf 778331) (lf 778331)) (node (lf 16980599005) (lf 12348915724) (lf 16980599005) (lf 16980599005))) (node (node (lf 10537361547) (lf 837748699420753936) (lf 10537361547) (lf 10537361547)) (node (lf 113812943986823) (lf 7896107285733515526202) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257863) (lf 891820484734795844) (lf 15638257863) (lf 15638257863)) (node (lf 3178765) (lf 91264834125860) (lf 3178765) (lf 3178765))) (node (node (lf 303139) (lf 10469310492) (lf 303139) (lf 303139)) (node (lf 61028197556239) (lf 8265123239698251857992) (lf 61028197556239) (lf 61028197556239)) (node (lf 8855513644349823500462) (lf 127553281785876) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3440961) (lf 1098969576329019430) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 9003002018643323879512) (lf 4630814725)) (node (lf 12416622771) (lf 1135017065582231592) (lf 12416622771) (lf 12416622771)) (node (lf 136354006221000) (lf 778252) (lf 136354006221000) (lf 136354006221000)) (node (lf 13872528070710125199448) (lf 16375513168) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 12013707411) (lf 1116994973108994106) (lf 12013707411) (lf 12013707411)) (node (lf 532543) (lf 918839889179967540) (lf 532543) (lf 532543)) (node (lf 123709890961569) (lf 972858889748545556) (lf 123709890961569) (lf 123709890961569)) (node (lf 115457138689183988937637950) (lf 81366679322644) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14832345243) (lf 8855247882485865283600) (lf 14832345243) (lf 14832345243)) (node (lf 57730333745223) (lf 8265042170506912530496) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500509225) (lf 1004421477716131914) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424537) (lf 972875381952888868) (lf 3424537) (lf 3424537))) (node (node (lf 56628003266567) (lf 7600923335263932383260) (lf 56628003266567) (lf 56628003266567)) (node (lf 62128917192783) (lf 16107798640) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986913395) (lf 16375513124) (lf 7986913395) (lf 7986913395)) (node (lf 3457353) (lf 127550328799274) (lf 3457353) (lf 3457353)))) (node (node (node (lf 5033271307) (lf 3506559) (lf 5033271307) (lf 5033271307)) (node (lf 11437512784544503578646) (lf 15033172008) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410684874907) (lf 14966882372) (lf 120410684874907) (lf 120410684874907)) (node (lf 136904835801273) (lf 81366276538380) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 810733704834072708) (lf 1671203) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953526433) (lf 1008918478797406260) (lf 12953526433) (lf 12953526433)) (node (lf 1876131) (lf 7248535588) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 101165002211348) (lf 8658067577) (lf 8658067577))) (node (node (lf 86441664369572614215221262) (lf 8265042144118633463824) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127557845983430) (lf 136352327729216) (lf 127557845983430) (lf 127557845983430)) (node (lf 1117024664621449416) (lf 122610042896472) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3227941) (lf 1098986069003108388) (lf 3227941) (lf 3227941))) (node (node (lf 32438747488267) (lf 1135019266753396764) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605361377491) (lf 117661569302606) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007157) (lf 14093533226) (lf 2007157) (lf 2007157)) (node (lf 3227987) (lf 97863783284786) (lf 3227987) (lf 3227987)))) (node (node (node (lf 3154255887) (lf 963859940924637212) (lf 3154255887) (lf 3154255887)) (node (lf 136901614297269) (lf 100067235512366) (lf 136901614297269) (lf 136901614297269)) (node (lf 139103322218715) (lf 15570821224) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846315739) (lf 127550328438796) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 16107044931) (lf 14429642887) (lf 14429642887)) (node (lf 125907571875973) (lf 102266795671606) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 1004418177570586674) (lf 7315693605) (lf 7315693605)) (node (lf 17249018049) (lf 9002893894868871446548) (lf 17249018049) (lf 17249018049))) (node (node (lf 270365) (lf 119856431841296) (lf 270365) (lf 270365)) (node (lf 129206509461643) (lf 1080976074177642568) (lf 129206509461643) (lf 129206509461643)) (node (lf 1639378441600868452) (lf 14764703756) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3162419) (lf 127550597431332) (lf 3162419) (lf 3162419))) (node (node (lf 1433745) (lf 927837185984806952) (lf 1433745) (lf 1433745)) (node (lf 103367511432038939215151126) (lf 136353804124246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298276040563618513076) (lf 13557497930) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3318163) (lf 127555697705040) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 8560262138778398425162) (lf 1335431)) (node (lf 133602945163411) (lf 12885426216) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526963769417) (lf 8855446081551400173658) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577650871) (lf 127556637229126) (lf 16577650871) (lf 16577650871))) (node (node (lf 1225023080250851340) (lf 837769597188259894) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1581243) (lf 8855446057362144362542) (lf 1581243) (lf 1581243)) (node (lf 1827035) (lf 14965932044) (lf 1827035) (lf 1827035)) (node (lf 16980549853) (lf 1044946171204288524) (lf 16980549853) (lf 16980549853))) (node (node (lf 14698111123) (lf 927820693310341136) (lf 14698111123) (lf 14698111123)) (node (lf 118211393151111) (lf 113262180548666) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 1004418178778546244) (lf 16577781959) (lf 16577781959)) (node (lf 3326221) (lf 91266713174052) (lf 3326221) (lf 3326221))) (node (node (lf 1368227) (lf 7084333436405832597532) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929432590) (lf 9150593976835685220424) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 70926084186217) (lf 344100) (lf 70926084186217) (lf 70926084186217)) (node (lf 3547567) (lf 1098976173398310954) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3424633) (lf 2617368583) (lf 2617368583)) (node (lf 16443154611) (lf 119860458373160) (lf 16443154611) (lf 16443154611)) (node (lf 51133398278219) (lf 14966489108) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775456473) (lf 14093746258) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013756563) (lf 112163072270400) (lf 12013756563) (lf 12013756563)) (node (lf 1581247) (lf 8265006135112823734324) (lf 1581247) (lf 1581247)) (node (lf 1153045214564941984) (lf 105014500835364) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105567) (lf 909808493555646484) (lf 2105567) (lf 2105567))) (node (node (lf 14832345237) (lf 7379562399781945344016) (lf 14832345237) (lf 14832345237)) (node (lf 57730333810761) (lf 13691781184) (lf 57730333810761) (lf 57730333810761)) (node (lf 136905372803303) (lf 122610042732624) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375389) (lf 108863999754276) (lf 3375389) (lf 3375389))) (node (node (lf 100617059360903) (lf 8855301932278463594524) (lf 100617059360903) (lf 100617059360903)) (node (lf 53331750363153) (lf 1008923977966157910) (lf 53331750363153) (lf 53331750363153)) (node (lf 8255332435) (lf 11140726822) (lf 8255332435) (lf 8255332435)) (node (lf 3260747) (lf 882806693980307506) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13624369291) (lf 734172510832263184) (lf 13624369291) (lf 13624369291)) (node (lf 135802102669491) (lf 981902372551442472) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 13556768842) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9187586568371679461560) (lf 101165002031116) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 810733704834072708) (lf 119860458971226) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 680003) (lf 8855364995867386429492) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 105015709843494) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 828760197903564820) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564833) (lf 927853683088670736) (lf 1564833) (lf 1564833)) (node (lf 12175256455500754599946) (lf 8265123235300205346880) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315742795) (lf 9932275724) (lf 7315742795) (lf 7315742795)) (node (lf 3162407) (lf 1044946171204288548) (lf 3162407) (lf 3162407))) (node (node (lf 1433647) (lf 117658213859356) (lf 1433647) (lf 1433647)) (node (lf 1089990970954113218) (lf 136353267253326) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724936103172250681444) (lf 884778) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3359063) (lf 1098976173398786098) (lf 3359063) (lf 3359063)))) (node (node (node (lf 5301985295) (lf 109962102112296) (lf 5301985295) (lf 5301985295)) (node (lf 1116998273120780468) (lf 105564793733166) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 139103322218701) (lf 884831) (lf 139103322218701) (lf 139103322218701)) (node (lf 16846119099) (lf 1098969576328445964) (lf 16846119099) (lf 16846119099))) (node (node (lf 153933775552532) (lf 1117010366271782998) (lf 153933775552532) (lf 153933775552532)) (node (lf 8412634141899923931268) (lf 7896107283534492270646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 1044932977064927282) (lf 16443580645) (lf 16443580645)) (node (lf 9482761497348356702400) (lf 990873288056635412) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 270353) (lf 138548129792016) (lf 270353) (lf 270353)) (node (lf 8634058123378647646346) (lf 8265069196502723313736) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584210991) (lf 9932406804) (lf 7584210991) (lf 7584210991)) (node (lf 3424565) (lf 1098969576328478758) (lf 3424565) (lf 3424565))) (node (node (lf 1974417) (lf 900818886352863272) (lf 1974417) (lf 1974417)) (node (lf 119311441748119) (lf 136354072559706) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135043461982748852) (lf 14765457500) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 3473761) (lf 118759604715608) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1044953867785797712) (lf 1335443)) (node (lf 8929061900174174208146) (lf 1080969471201902632) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12691900407449987498056) (lf 9298240000213807661152) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528440393817) (lf 118760812511306) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10738606222) (lf 963870386754863158) (lf 10738606222) (lf 10738606222)) (node (lf 1581237) (lf 100067638165556) (lf 1581237) (lf 1581237)) (node (lf 53332555800657) (lf 134155384815628) (lf 53332555800657) (lf 53332555800657)) (node (lf 1056879) (lf 127550328799244) (lf 1056879) (lf 1056879))) (node (node (lf 1286173) (lf 1134986279256391696) (lf 1286173) (lf 1286173)) (node (lf 8486466154191170060422) (lf 8265123232001670463546) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 107764958199876) (lf 1908841) (lf 1908841)) (node (lf 3490065) (lf 5369053220) (lf 3490065) (lf 3490065))) (node (node (lf 10773348927599102173218) (lf 7379508363183486566428) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1071978770998051014) (lf 9298276015816687157320) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577312605488510992464) (lf 13288128548) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3260741) (lf 115461069619242) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 134702591025301) (lf 138552156323880) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608357357895706) (lf 14966636582) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283609) (lf 14496399448) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1220629) (lf 963875884313002048) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 7600959377255090946100) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 108858027065380) (lf 876647) (lf 876647)) (node (lf 2056415) (lf 81371108507668) (lf 2056415) (lf 2056415))) (node (node (lf 270351) (lf 8043645186436697161744) (lf 270351) (lf 270351)) (node (lf 119310502125765) (lf 1135019269169315904) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789388489) (lf 1004423677276291154) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522845) (lf 118759604551716) (lf 3522845) (lf 3522845))) (node (node (lf 1035927981531652258) (lf 109961632350236) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12396644407632502259728) (lf 1008926176989413466) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16443662547) (lf 11140956198) (lf 16443662547) (lf 16443662547)) (node (lf 3490127) (lf 1044936280565940274) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9887580933094851559428) (lf 1134996725959720976) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 135801968418983) (lf 1080987063388209192) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 1826896) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615731) (lf 945837291111350284) (lf 8389615731) (lf 8389615731))) (node (node (lf 188423) (lf 14362632278) (lf 188423) (lf 188423)) (node (lf 1728707) (lf 123157382692916) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 105014501408806) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969217) (lf 7969795161945964691476) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564827) (lf 1080976070419546128) (lf 1564827) (lf 1564827)) (node (lf 120410416455883) (lf 9150593972437638709312) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250187) (lf 11945787404) (lf 16846250187) (lf 16846250187)) (node (lf 3260715) (lf 127550328799268) (lf 3260715) (lf 3260715))) (node (node (lf 11142328850567594852366) (lf 136349911810076) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206034056095482002) (lf 8855446074954330406990) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 108863597101106) (lf 139104933028083) (lf 139104933028083)) (node (lf 3359067) (lf 990899682509815876) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13892722831) (lf 11677319203) (lf 13892722831) (lf 13892722831)) (node (lf 136352328261812) (lf 109962840309806) (lf 136352328261812) (lf 136352328261812)) (node (lf 1135030266232520908) (lf 16375513183) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 68727732084829) (lf 127550328487948) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 153937533730838) (lf 1135039058432458864) (lf 153937533730838) (lf 153937533730838)) (node (lf 47834058006599) (lf 8265069186607118663734) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 14966784080) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 8117540251321749930004) (lf 3227907) (lf 3227907))) (node (node (lf 6509830161) (lf 8265123208911926280208) (lf 6509830161) (lf 6509830161)) (node (lf 13758972100) (lf 117661166649416) (lf 13758972100) (lf 13758972100)) (node (lf 16175194343) (lf 12349243412) (lf 16175194343) (lf 16175194343)) (node (lf 3391803) (lf 9002812839971183280166) (lf 3391803) (lf 3391803))) (node (node (lf 63225878454323) (lf 963869282075574312) (lf 63225878454323) (lf 63225878454323)) (node (lf 118211661586583) (lf 138553498501216) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 108864805060676) (lf 8121147479) (lf 8121147479)) (node (lf 3162467) (lf 134152767570028) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p35761 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x125425c512585be4492873c51b21cd43e60bf90f8a06f1b8481b509985a242628a7c4ef034942fe15890be86130b4c184507d89f241f20f5c2bd03d50e9e24d83a685ef0b6417b4453892e114a179c2d905e50de616e837886e70b741b9437185ba0dc22fbc1990bed0e8624d83a0873f126c1cf43a589360e92132c2bb04c909a615d826884d70aec13543d785be0f5a149c2b90525070e0cb81c2837f065c0df41c5832e071210cc199043108760cc821c87bf0b7c1ef43d985be0f620dec19703790c7e16d831e88171264205440989321022203c499080d098e15d826284cf0aec13342218332088210dc1990435087e0cc821e86430b6c190431d85b60c7218cc2db06310c6e16d831a86eb0b741ba437785ba0dda1eec2df07b9100e24c8402880b126420244b5892a12d222dc49708b5115e24b845688ab125c22a4459892e1162822c2dd208912ce24a84b28963125425844b7892a12da042c2db0109448616f9120a127126484950bb833242ea84ec2bb213915be0cb856ea29b00c482a514b826e034a8a4c0fb228f1fd4397c8390e5d070628d81c0a28b146c86845ef89ee151c26985ee8eb720e43ad47db8ff61f6a3bdc8390ef541de83b8204a287176c17387a11055450628c85110ca507a636681e902d90216022851b06410206042808100410b9e16882e6a27f44d42d543db85be0f6a89ec17322770414093513982ea1ff4093873f8f2e1cfa894c181225112ae24684aaa26f14442a551358afe15f426f51338fea20de41c8836a26314442a3512f8ede1e62896c6b30d761a621edc5cb07b544ae24c8613062210221edc0bb07b544a624686e1094e431416351278ab2013426381d3100e1d8e3c4876285f70dec17d512581620f72891c499092a10b2890c49709320f5a88fc5190a2a1b32102c1950409447616f80b107b542f637290bca2370b7c1ed481b832e14440df476590361d9288cc06f03c1445e36785d50d0d44568869110a227162c2c384dea223064c02681d489731bc425c510f883a2e2a5cbc415081e104c5cb505f809a417a886d0650e1d442e35d86b10cb1441e3688686a0bf0b542ad905f220d442601482e8a20f064c02981d485d313b417446fb89da15641688193009a00a437d47a18fde1e82393c7ef0e4d44162d485a70d99440e34b85f08e531e24394510189a2134c33c50498a36412287fc6c10d7a1aec0dc826b02c607aa1d1c49500fe0e8a87ec6f5096d43ee2bb82b500de077a162c6d5058943e624686dd077612a2172c2d109da0b9287bc4ef0ab2064c02681a503a643d6832874aa1e7435437186cca1db1bd487650f18c72192c36650ef80a6074a3b7c83f0edd43b624a8189097143ae03f809ea01743ac27984ef201543ae7a684eb1e9d400e801900109e240a2801c4eb09da400a127c2b3049d40de1579036a1d30b6c01f8089064107060cb804503ca0702873c2532091431e1dd83af12ad430e15786dd2186431c872c78b21c7212c3b250e182ae05a404f50df8fe643764228738a10b106c84250db8c02430286cc5a321af206c3de50d58cd2199c26f50d38aba163a868c197038141260cb9048a19f13dc3228546a19b051404c50cb820e10fa864c5770b45431e2bb81a903c141d624d808920e943163c987f98ff61fe2861c2b3206d430615981a90aee07840a48250a17f19940858286a17b15f436650bb8b9602ec10e50b98b76137c30485f2a153131c854856ca16f13a40d143098a1200e418450b5823e10d4859c67b090d196e33686cc8caf196c3598656a16312fc2b450af8eba1d3a856c6830ad942ae26390a9901a20fc3ff50a78d0617720cfc18f033d06960c78027034942962cc90a38aae15a2850c2d105d1427e2ac856890231e743aec82f10210be617c875c8df707543ae86fb0f320ba284ec61701e2099a84dc18f03490be641f8798803b007400682f8a13313c401682e8a12f029c064509589e608ac0d250938c2e03c4203509182ea053c253874110961fc2847c0c90ea21c9640c87248f631ec441f870ea11b18c431e86cca1170494033508981c617fc843c0ff0c5a20ee39987fb1075421615980e10c0209443168779109620ca06cc66b08ad034e06c800f01a5420e24a84b8a10318dc32486cc8adf144412c8041038515ae2b784bb0ad541fe2ab856ca0fb0b641a282f8a0f712fc2995079815a02ac0b650778ede20fc41250758b1a0e8a839c49b0b1a0e9a17ac2d905e941c624d83a2a0df15a4836c5910a91416682c875c9037212c40d506b907e1ec2834c2d905f51e9637d87a4a0cf02bc06a505585b24152832c83f0eb9418611d88088f67006406b47a78f4e1eca404c2c904fd1f462ac90608e071c0c3e846fd8dfa20223b8c7030ee11e9e37e87a6a0c70b6417c5061901a15b282fc35920bb1c1c3b0505b8f62416641f880ca0af1b442d1475990821d6282ac4fb05f51ee605780d68e0f1c1c3dc4757907e1d5a829c7f70e3b207c38e5051830604e2827c0eb01de0082826c0ed01d20082825c06f0135412602281c2858f0abc16345f7846202bc10e45f18bee13342f850479792103c5dd5045821e044c1bb504386520cd4709504184a609e20d0c18f034140fe5b683bb128d40f61da83ab174940ee81c8d77004e355a81cc0250056356281bc1810589) (ReplayFast.packedGroup 6 0x153e33291b08a9b1534264854ea49f01bc8be873aa19b05c438f873d219949360bf848d01361c6438e870b0fee03d4255524b828603da924c0c502de049a917d22f024d491e071814ea48b0514143524383fa42fa920c1fd050d48fe0578218a47b1df485f523b81e2102291cc603049d475e1db91d6a46f0d9c08c8458a4630d7c918470d8e1a03fa91ac11702d948ce8b3809aa4631ac435a845902ba41c28afc09b22be049a917c73d0f091c36397870c8e73119439c522b851248ac21f522d85621df4385828701b607ec133522b8f121e12383c15d08b10e561cb83950a021c1c1ad52298eb6072a913c1a70395489603092238e2e1e8a910c7b50dfd487e37e879aa43b06148f0521b8e5e1e3c16351998cd6466290cc81b20920d3a90bd07901a9485626584d70be5484e18783a4a4230c2c1a3520f9c56368c0e38db6a41b13dc2f9520b88ee12da904c7e10fe5481e0c2847923c148160bb809aa4070b1c09492018e7a1e4a380c59103f111ee373847a821f037c06e82050ee21c02086c10d021e00828ffc0e101fd47f60b6825d03d547ee0d38268a3f314b48b051478956451c08051f789f617ca8fac56d23e71c5c40b51f18c1e1b328f7c57b072917162e286cca3db15ec0ef51eb8dfa1d323a2c7930ff212aa383c7070e8947a60148064a3cf041409451e588ca1b4c254504b8fee1c7482551e3820a198c14451e18de212da8efc4fb20c5181630284c6a3bb1b548edc2c70d12476640c878c8f5f1ebc3fb5181830246028ebc17f08324756255914701fd474e37e880ea3a30d4c1ca51b58dbe46d28e7c6e708ee45d28e6c7550f45414e82984aaa397438c38c51c9858e471e8b680fea38b413413451c380ee0e5a8e0c17308ca46ea8dfc67708b546f630180e707e146ee1dd9180a373209403686f8a2ff15d48bf4099858e45bc04c51b78aee46d68c491770b411cfe39f8846a367042c3328288a363042c21f50cda19a04a28d7c5830b5546b628890d0a357038c07f51a98aea0e528d3c2e10709469628d831ea347057404f51a1820e118c8cfc661087d46764118795233705e48c3519986be11628cbc4ef232b453c8c9d0af0ad946461af9074a31f061423c84b6a31b046c33b8458a3170c2c1d045a586160e9436184088b3f169434f859ea31305cc8c3c6df058d461623884b6a2df1c7c3c9447b88f645ba8c1c78d058d460637082c7218a12a28bfc071072945f638e809aa2f713dc2a55179903a168a8bbc795104545d60c384b6a2e743743965171a2d212aa8b7c185096d45b63998792a2d715d42d151698ff220828b3c7bd0e3145962bd81e0a2c7143c2a55161813642dc2d1515f8e3a1cea8aec7030f3d456e330843ca2b3129c34488190fe5455e87c9155a0a6026a8a1c1852105449e3d08744a233156488890fd8ec61d1a877c38506fe0d7c24150cb8e0a1d1285ec14f100542de3908822a15b16041d250a789e2450a84ac5810b5542461858408a11701c404d50898da6214623284a68f0f1e1c3fe484f8176172c10f484d8016005406b484b8d0e13ac34441e9857a07a2424c193224d21162469090908710548444841804a422a41fc4eb214d20e627590ac906319a485e42fb85ba0bea417c2b5223120a624a90fc858b0abc16242e985a20ba240fc55b21dd1fee24790ca8fdf00ac84a47e3831e42da0cec18f0339077e15a81de83ab064c0ea41d38326074a1aec2d506b91e5e0be904a89531234254430585a60c12128c2b304a106ce0c881b2836b06440da41e1856a07821acc2d506b10936159824c850b0ac414241dd856a07720d1c18f0345081e0ca820685870abc16142c1855e0b02171c2d105c50f2616b83c8860f0b4c18343c785ae0f1a1e6c2d7079910fe247843e872b124c1ca47418f2e1d023cac7970f291e1e3cb87868edb1e5c3b647358f2e1cd2390c7970e41053e3fd814e8e7b1fec39e47bf8ff61efa3c4c7fb0fc51c7e3fd871e8e671fec39940098f1200223aac7890ea91c5e3c487168eeb1e243ba47058fde1c123f5c7ef0fd51f263f787c88e2b1fbc38a47d38fde1f4a384c81f0e11207640f881c8f5f207c3d74769903e1da23bbc8390eed1f6641c87d88f5b20e43d64819908a210a3f0c8450fc11dfe422877e9003212c400470b90961c2a3efc84b0fbd1f5e42587d68f7b212c3de477d90961df23bcc84b0ef1181640c8604900f206441447e990321fa23eec8190fb91f9e41787e68f8b20bc3e247b5905e1ed2388c82f0e211f0e42087c28e9320fc3a446f9907e1be23e6c83f0f991abe42886ae900b21343574803909e1aba400c8490d5d18164188604898f200c26347ff9002131a3a4c7ff098d1d1e40384c68e8b2014263414f8e8e053a3a1c745029d1d063a4814e8e1b1d0c0a7470b8e82053a01dc70b00751c26386803a80131c2400447058e0a0022380c70100111bfe37f80088df31be4004473982ea123425487f3108a1ce408281271086198c34387f110961df41148286a2a70e141bb5151806241a2143c2b1050d0a2615882888883123c220443d891e10f21f7c49107dd0fc624883f08727124c1c9439989260e621c8c49307210e5e249839686af0b541ab435b85aa0d6a1aac2d506a90f2e16b83ca894f123425344a3891a128a252c48d0949036624b80d88973)) (q (ReplayFast.packedGroup 6 0x16c484b85dd19aa20fc08f867b1b4e36a424484ad1b4616645b38baf065a16ac6cf858106390c0616b83c907960f8421a831f06ee367c6d08501009e155c5b388cf0602432a6b3c5b1014e0b5c0c7822b259a35cc9a583c907960f8421a831f06ee35946b385010aae10dc2638d6f100e1c942ee90970cf6047c24352cd831e4b349a985b1014e0f241e583e1086a0c7c1bb8e191c420f8c0278e3f26920c045b35353845616c40539345229e1d2c3a987510f9a1c9c40383cb212e177466a883f086a047c33d9351890e38ea9a7c55706b14d3612981c2a0ff35d472680a7099a132c2708023001e00346d790f5229e1d2c3a9874f0f9a1c9c3ae80c9023e0494723934d1bd24c8421a8377090e388c33d907ea69b2b2c1178dfca1eb088c1128de9268e087c6e08281038e43d46ec5347844608741298dfca68313240058d8f2682392c05384e1004616c49a390311ece063c115934b0fde0f2c3a98751086a1c9c40390970bba20fc08f867b090e40aa9a3c4e1268d4d2e0c792cca69308ac0c785b1014e0b5c37c8009104a1f549a153479b564d162d880a7031e08ac3f7874b0ea21f3440393438792176c1f0861b085d43d62ac81a121ea44429a0d343063e0f840539340a687385c05383e32683392c6d585b1031e4cfe1e492cda59a1fba931c61724c54cf60138d628eb31d643a6532384820ae415b813726454cee2219124a6731e8499bc02f09ea428299ac4f5005e426a999c4f30b66068c998c205265f1dbc3a5532d8c8e4cae11e85f0a6530b14385878aa64f08f43239102a40705cc90153258c8a09da990c0a926414c8e34b82aca64316e41e5531f84462de627a802f16f14c762ac856ca637191c2f853198f2a20f298bc6db262b18a441e93138f2a0b1a028c6db058d00de0c88051006e0022988c4cb09ae17b2987c3f3063d4c3637c8722a6171d5c0d9530989a613342a55307a14220442b4530583ee152266bc1a119ae1d4a981c2bd056e07e2980c55910714bfe8578568a5fb14042cc832d0a654bee0278358a5f347cc83f51d389c6140419685990a66474c2b447a78f4e0d624a8c9510d961ae497bc2bd056e43842d581f8a5eb002c83152f38ec21c5495952f1857a0adc87081f8a5df01dc86152ed8b7e446a975c0150016090406a52e9805e30e2973c6430a894b960268ce6a5c70be417352e18016005406a52df85720aec15e81bd002a088426981bea5bb0aac2fa52db809a018296cd1eb0a6549762ac8748a08f411c92e8bb692a34b2c4a852d780160bda96ac55b06b1411e1f08415208d4b3e2728229259d4b4e1e487ab8e061eaa968c49300ee053a967c5b319a94b363e98752a5970aec15e881aa593150c3284b79a1422de43d152c78e961d4c3a7906b0e2a1d741ac8061076615a2962c4f922a14b0e02792c18ea61c5403243058a020c1295fc5990ad14af6029855b06b54a7e027806499c3191c13e4cdd868a153266bc7a12141335631285da996f1d44651c8070bb1254665b929f12a1322e2df85ec92a3322c6708951047a335a645cca3196e25441118c8b0056426c3a8880719b9328e2d98ca319a9337666e8cd6a5770d1466fc4f905e533764a8822305760adc2ed861b04f9334e05d85cb0441328e15c82bb0b5a16c411080bb19b9322e6458ca312a2337c95d8cb704823384279823519aa088c8a792bd0e9e1a0c3ae856919a6453c3a987150e96419401390f72222013495982830aee01840b8882f024e1cf43b5507d806241f295ed2bb196e25441119194a577156466945678eba159a95cc7530e2a018295bd14f0e9e1d742778568a56b170410d52b3809a0192958c55922214abe388874ea55b04944d052ab87e64472954c3f306864a9e287831ea54b16e405483c8a54702c406a52a1900e1d4294fc4ef19bd4a762d985da972b176c4168b798eaa426a380c08d0e012dde15d82b704e9254615d82b704ea335a1f7c41507dd253e15886631001026636f817d013125264a8894916ee0ecc4a7494987760ebc4a4495192a22de41d88b94a53700bc17191cd03414a661e9840a8b8b17242e246898cc61a2294bcee71fe608ac79d52958aee0ee42d15293830e12e2948c15b08b547be03b91eea51f051404d528d80aa0dfa945c11b0cee115a944c6ed0ca94a1e0bd83b7228d4a1603c807b004149e63769278a4171b9c9055283a2de0b1a940c10524ff198c1434829831220a293ec61504d549ee369845f095149e60c284b4a4ef061c84152758dc249ce0bf83b70955039e30180e704a149c6232812887df038c2ff83eea4df1dec3c0526d8efe20123a3c7550e8d49ae2328a54982b106c2078c14a4d34134010820b04cd1cee40e873aa4cf118c5ff49d5876a0ea44ea5265875e27125c9cb93076a306a887c0e10c020942607c41517d52e5e5cb910f181d2e3620c8b8c94cf14a4533516b8a5645aa931c0f1081547560bd91d4a4c305ec07f4b8d881e106c5c6525f8bfe18a292ec41b208d02d605c80b502d9484e20c8b8697371b640bd841b23a92c86331866116412dee0bc82c492d3021c2c0921292a7254c4b48b9b07662dea4b4c3ad07722f924a9c98712d20eac4a9525b82260d9422c525997ae0ec44ba52578b1a02241d2523981ce48e292ac13120f1494e01880d4a4a30a248d8c77f0f19) (q (ReplayFast.packedGroup 6 0x453c25090f70e96048c09087cd0df21d243db83c901ca01d418187090e85200e6fe8e4d106213bc027818f0f6e1c3c06280648f6f156c83286f90e9206bc40f4723812236bc0c787250602008c00582d706f6393472384ef0aa61c3c38a90650ea606846ec8559009a074c3a481d7035613fc94f4553824a4acc6ec44a1a11e453a235c7cd0e45024639285b1014e0c0400782d70122134c27f846b1b5a13ac2a984a107921f3c38187cd0f6a209441f8da906f6368c6d085570ec6131c1c481911b3e146c6ca44a18b620bb4011800b07c21284412882b20d61c9c84b81251b520dec3db44a189d60bb425047b79b4636843b1838707120c6c6cf455389d6088c1148d99043e0a046cb8193223112861f085db0c361054250446b89fe16c405382ed00460b5c0c7822b09e611ac9a2914f0e961d4c3a887cd0e921c9c40383c90796154c2ab8555212e20fc2ee85db09221fec34084150bfe1e24631880288d713cc115818f05da11aa048c72506020bb40488dad031e08ac279846b909216c405388070e06176c1e4861b082a0f842178e3e81231c942d880a706020bb4275809108d608ac9a2914f0e961d443a787cd100e1d741e4883f0bb6105471e8e3b06f6389c8528e1e88d7368c0488dab09d61c9418082ed00161664235837b1b521a0c3db87ff902615aa3dbc5b1014e201c38185d70792186c31283e1094310bc6d3446b89d63684859876320d62034852409189d61c942d880a706020bb4011800b05ae147c83684a1012236a41bd8da31b42013c85987630f761edc83587b50e2e1c0c4068061079215a41f083b9063e23246cf800906061ffa048c5b1014e20e4406881510261f343f588070792038c27585b1024a1a0c41c846b0bae02445cd50b3870e0e2418e8d9e89431c94180906d0ab2365a048c683024a13ac2d880a7101a205440987cd0e2a1fac40383c9108211ac2eb80910942210a836c51f09d616c405382ed05de008c115906d229e1a043a587530ea21f3439388070792425c2ed812310851c9618082ed05de00c400582d71aee364c0c784f30b621c946c790b306f6361c6c88d850aae42d48378763070e0e2418e8d82a0df41ac406906ea16b155c27f850f0ffe360c3da83890ec542ce01887251b1e364c2d88d7706020bb417782d71b1a364485990b4a0db13cc2a5861b0bae209c3ae906d0ad542d634184f3031e42a441c84ff1026201c2eb861b0a951c9601887251b211dce3e987728e4b00c46c985b11aee13cc0c7830105ae1c946c18501216a363434190b3215142d60188d77031e0dec6c38d850aae3352392c0311aee16c4279818f05da002c16b8d87216a16c427984bf09fe140c95f831f1af220341f087cd079202a46be90e71afd0c06177803105e60c046c98d910e4a363c8a28d83067e361c6c585990c4a2ec45d7933f8dd61944990c6c30b5545160188d770e4a361c6c785011b2216c4279818f05ae42d666a90b38ab235ea66ad0ab257d1c9601882ef05e60f041a283411b161c946c14c69884e12e220fc625083d20c66e08253268e134c0e1430185de0bcc01183c106020d141a088311c821c9470d4831814e16c4418818f18d238fc70c83e3267d31a6279822b0b62029c8a7874b0ea61d443e68727100e0f241e59097107e17742ed8435023e19ec20a935090630f046d38d9f0e4b0f8c5d48403080a1acc30581531762420c1c7c41b17590c06053802306020e3c39287cf0eba36b46d588310b32368a418c00d175e36ac2728dad1b4620c42d586eb0dca1bcc3788bb117662cdc5d686250d0644a2418c5810afa0dd48528da08e4b36b46d585b1001a002c1e483cb07c210d46d18599175e1c9463485ab0b0220c41b98da098d31a54378847e906316042bf832117420e246cf4725886a36b461c8c3d1b521a0c21b8bb31b4244b44188376871f16c4053822b09e60e3c724914f0e961d4c3a887cd0e4e201c1e59097107e177421a811f2166390a1c7c4f3045616c4053838f0e4a39143f7874b0ea61d443e68727100e0f2c84b90b50bb91fbe0c787ee8e4b08ac0c78125212e1c94424c7510fdd0e3e279822b0b62029c8a7934b0e961d4c3a883c9079641ac39388070922038c21a909719aa20fc2ee85db023e048c090867b0d0219f430e80ff090e1cac63487df10021c2c21f838f0ec50c0617782f30046003c0058e4d1c9636bc71783011c820cfc70d85012642071c6e0914510914c8627192fd259b47ac0d0484989c60b5c0e190d11bfa094c0eb8dd91bd216e442451459c5e138c26990f5229e1d3c3ae92bf0ab23762180ce4b1c9a38bc2cc840d069e2ebc0f88a33038e45146e042ef806213ec17882ef09f20c0294fd0d11b8141fe02780609dbb10cc39486eb0d99359e23f84890226116a394c4330c1610aa180c023001e00349a083010e51233e1138edc8ec7013c9a74729899a132c27082d71b2235dc6c98d570b621ca48a7874b0ea61d4483287cd0e2a201c2ee867b0d0636346bf87631afa4c8421a8377090e361408f929e8ec708bc10f8281256235ea394c18f099a138411182271afa35fc10e821f04a60a046bc8d7b0a064462180c4cd099613842648023001e003400580a720fe16c46b38dad1ab20c043ea87cd0e521d8c41288cf044608a46cc821f05024ac46cb48cf9b5a) (ReplayFast.packedGroup 6 0xecc2ba83969a73062437a84b49a6f17042f64d358d6a1af434c4d2f8dc61942696c497246932ee0c190ea993b041c64b4c9982ea049a64bc1750251314e2d98204987f08ac1148cba8f37314c0ac81610a3e30fc3cd8c97193a0dcc05f8c990272147c1b98d47024a1b2435b84950936276c4e88d370b560ebc4ee4c998d921adc24d851f21ce34bc6a785ab1a7234da64bc79b18f6314c36486b70936147c64b8c991a7e439c6968d430b5634d469cc3892179326628f8c53187e0cbc1f182fd09320d3c5bf4c9798a6147c64c83e308ba125424c815902c234e44eb8139017e0dcc5f5849f192d34e61f18495093234e42308bea9933117463d849502b2058428f8c9906e6049405f813926ba34d269cc499092e0f8c5f4479b987e147c3cd83731a723272691c3e31a69345e1128cca8f37345c61f8c531a46139c01682e70f361bf469c92ad269214c430d93631a0d4ab669c8c3f1a6e16646a74d39987e314c69182fd0a3e0d1c24a84991a372dfc2078b829a2f346c63d8d169a37314c61f8d1b07c6348c24c8b7f18a60bf428f83469923290452783af14a120e641c89da987f30fc6488c3d017e05640b08c3118960b24323823d2082440c623813918da08949564c918a3e0dcc69c8c90a6cf26341d78990a6cb191c9b1c23d10114d865ea8bfb076225ca9afc00f20c54d7624f89daa0ef02942d99077259d4d6614e821aa69b00641bc4cb98932126c65c4a478752291a9a4c5030a02314a950c253043a00549a6529f84de10b292ed2a10345314e24c849b18a6021461f4cfd859209d266cc499093633f40428cd89093126424d8848a49f08c483351d3838e30fa69cc647224532161b98c849a470cbc1948d1a9a27064c271925c9837486c07d49e9983627a21b9c3731879175e34185d69a130b449808811221133562ac91d2998316c42ed437386e631e2655c3b307762f4a621c08d25b50dce1b98c430ab201340138c7309d21b2435b8cab257e16ac406881520ca1c540e992db03ae023494f81f886e7310c9a48cd506e515b63d184858e2e4b6a1b9c49709360dc426583730032003463986c90d6e16ac2ac802709d2125424b8cc10ea61d3c38a875d25664afc2b6811f0cf612146914cc18ab2009c274914f0446344c684924f1981344e40a87152566047c0674d09a57e45446894cd5988615640138c7309d2335408f92b30e2e205c95f8c5e99ab310c2ac802718e613a466a92b30e1e1c5c38a9065102e1d4c95892bf0ada453c140867b044633fc16482ac99ab4d246218c7319aa1564026802718e613a436486b7092a125c2d58d230b324afc406881520ca1c540e992db03ae02340fc82a3059234249ac8c1b9836118460f4d238ab2013401384e91a724d74406881520ca1c540e98d2325b54d762ac8495092e15b49adc463268311945f9524f8ab2013401384e90f321e8c3ce90650e2e1d740e992db257e348e0eb808d19fe336e16481f899ab1564026802709d2063c22e8c6326820dec66a8cc10f321e8c3ce90650e2e1d7495881d325b64afc0828171249e049a66acd171a26348c66d82d70b6233529acc495092e118c2328c16a6af0e241835355a142488e9118064a2bf05c48af534b871220348358762a6934d2463c8c730d921adc2d5934aa6a704dc9a8c23b01a54d2e271849518b2317c2cc90a5101a205483587150ec641fc1d88bfaa693009c61e534789d206829a0c137092a125c88c4cc185ce0ccc62f4cb9997202146605307a4460b9a85ec59917a9414e24a8499085534ae24a8bac9a230ec4038817f20a6026a66dc4990936140c2808cdb010a344221dc29b019d10e621d84392179338e24c849b19c6021469552c7815e087a0d2c4e903494a7e1648ca6847317040578239043d4996959922305d1487e90f8bee860f00e42848306a43f103c5fe46ff8dfe47b63da8762a26744cc3164c0f8836303a8edc11f01a546963418bd8a347047c0325179801e0f628b4c4d707bd451624a849713c22fe42308bfea243170410f50e786f6439a88cc6970905439e24b849b06e60dc400684cb20d142d68ec8684a1670aac0694cd7805e335a84bc07723d9423e134821aa0db1b7c2ba817d0766417e71182c69c7745a42d14e23a2f21e426bec1810dc2198422f82c5192b47643434c8d84a609d2631c499092e318a63dc5bf2241318e05883d893ab0b2413c4849992a0214646483f81c61b6c8e4483993c220c622f89d890571b5433091da900713b498347d3845242fa3a1c04523491c964ea926513791c8e37586588cb71b9432d4709a43e14ca2dbc1512345154e3769174835f1f4c20a83c880771d24026819320ca44440e982d70f9a1be41e583c901ca01d40d78303217e1dfc01d44bd897a089c1148d76897b35f41158d98894316dc2dc82868603013c2ab92c6812302446d78725014e0c04011800f0e1216b42dc8de9097a388c1bd8e4d1c8e04942a984a10e1e088c832821f05021d0a25ec04f0122008c3928daf0e1212f42dc8de90b5a130418082ed001e002c7178e4d1bb21c8c11190f5043e392c140905f070e0e2470d87b78a1e0c723a1d2b11bb11c2604887091bb11c8e963914e8e1302443918e2318f631fc6d78725014e008c007800b05ae39343848225100637a2384c4ef0ab6013c0c780a705ae)))) (q (q (ReplayFast.packedGroup 6 0x104c20e8beea91b4dd4713548b88c22e02a44d23b17194f8636e93e0a90f144c18c5485830e12d2a40c4c929012e5e4dc846116b52e365c68b9695ef038c0708af6a887513ca21548382de26d2a40c4cb0b1d2a862ff8aa0a8ff15741ba547d80160034045547b923a0ea448b5479807e0c72a3bc1fb217d51d69098bfca8e703c4a26826aa8e30064068546f88362d2a58fc661163d51b622f8acc8fb71f6c3c9546b8a161522a34c4d309ae163aa33c0c501f705bc163878f0f261cbc39e80faa8cb054c2035463929e1e2aa30c26704ca03b4868545f8d7a1b0c10a945ba8b609aaa2ec42724ed516e0ad8292a8b3065c0cc8264a7c305bc25387f50fe61cbc86e80fba7c203ea3f0c7e11009515e2858546a45f4a04082922e9a9f16246a7545581e25154931545382f2514aa2ac5cb04d5514e0628c1aa8a3101c20180ef0639513e16f82db080551360cc82df0b96137aa25c2e106fd51261068266a88f424c13a4f2f84523cbaa22c04304d5510e82784088c5f16fc2f9462b8c5e1a74315544188e61162a1fc5d514a9445e3519116992f325c252541f8812507c201543da236116aa1dcb6d083a2f22a1cc45b02b6102a39fc661020e1a1c39f8126a86f17544fe42858cc60a12a1ac77b049d50ce8b980f6a863108425c542f81e209aaa16c1892415509606291e508ca1fd43f9872f21ba03e40a18c98a78327740628ae0a2731ad436194249e6344e42544ee182f605dc48e4edb9dc23b6c7988f70919f233c7b18eb904523caa64bd0df192d12f625e93c0852b0a54a15c22104853cc6114822b1e6150a60a88456a84f060c9b45425884e1942a11c46522515086210923aa83f03ac1ee541b883a038ca0d541d88b2114c08b911aa8370bfca0cc5ff07e1505e36e84aa9db73b8475e4eb59db63ad29f9d3f30e5550563bd8250a8270d2c2128084a823103c5f640f3a0f203caa07c3ab16855036185858ea8171b547aa540982f2031490d80fca80f02dc0b654058dc23d52a01c67d1001500608d811507b920ee07f883b0c514ffe0788268a7fb108c32c530ba6161d2a9fdc92f27f30eb456b5273883249ca2b3c5670e9d4fde0a98408a7eb054c84153f38ef209429f8cec3044e3b2a9f7c0b727694fb63f0878ca7d7009c9f392daa7d3009c00093e7a55e06829f2c64f0a994f8e06280f6897b12f46f4cd93027b08946f4410181c203da07ec101027a03f29f0c143024d4f7e1158b78a7bb186c2a647398da61ce29edd3c9008a16349b853d9983a103c60953d78db63d529eac45d07094f4e02081c29eab05e48e44f2984523aba75acf551d6a08a479453d1909e09aa9e7c4730d314f366d38da3066236729ddd3bb18014f2e08d8292a793011486853c7968a0ea45ae53c5847a4f0e323827ea75701049d553c1897a36ba9dfc179277b0b1c98c862ca777106c5fd50439c7a410c70253b99c36392c1948e0ca76f010c1fd831ea76b0a2c10f53b381c2475a9d8c6cf0baa18a29cec17908320ea49ce53af8db205ec20d84aaa75b08a478553ab84b2070a9d4cda71b3a0c9c6cf53a7882a46aa9d2c18127391ebe3d784aaa74305e49d05149a29212aa9d1c2ff07e14e8620d939ca73f02bc10e539d8dc21d163a29036a26702d41ef4067882e44cc25540638c0218b2000c0670002018a986d30d01911c2638482e6800b03240028064a73702946295399906618a2918c3b92461451e0bd9146a70315748a950a58c1e4e027e8c17d1fa120fe27790a48baf13ac2eb4411882220fa999c22726654afe27192bea72f0904069528788324a1a938c17524e14e560bb91fea36f1b7c8db534982ea4d2264ec46119394e4e01381a0a0ef08a483b465b8572196a9c8c23f16ed4e3e01490a0a5fb138c97e538d89c64292968c2b525a1499e2309266a427106c90951bb82fe46ea9c5c1770581421636c9084a70f13d49c3533d805e4cf294cc60f253146160c29184a4b711d492d538982e60b128f2c17523c946662399198a2130b44884481f8326207a9c3c02f05cd4e16026855903a54e0e2218376a703137426d904f00420c4c204537f86c6020c1d0523b8c2e48ea9bec50b0a1a1b324b2c5c1046617ca4b1c963171e25341d88b74929325944a4537b8226115a5eec1850965258e4b183b7075a2f724b1c97f0752258a9bcce35065a38424b3c66f12cd4dde021831aa6eb384c1928e049303056c0a9813892cf044c1e7847508ad25964b38965075a0ee45ef496592ce25941d58980a6e715741bc4967876e0ed41d48966a6e3144c18e536f807e05b29b6d36d12ba0eb45d2536d876e0ea44ab4fd59faa0edc1da895e9fab25741dc8bc695ff2d0c1d68b2e95f32bfc1d68af8872701c41d883929fa30b04872882e9f8f060c03d816c9e0b3c149b68e01065a3822782d36d1bfd3bee13781be9de337346b48e2d21ee368a0d9c5030365233e467822504563f42467c8cf1df53b6e76d8227044a3bc276dcedb04563f1a770cf051faa08ac7704f05844e0894782536da6da38ac1948e0ea6db0ccc1928e16a6d7171410f5369893601fc0b6535d82f203ea9a4c461094d1f9e3f387ce91f723dc20788faa55b26c40628ab2a46b07f4116523180e21e4c85ec71f0135353e2c284de9a8f11b41af9231096e05440aa84591a871af48384d3f80e2) (ReplayFast.packedGroup 6 0x160425b815507493b66793822b044e3b62ad6c51b063956ae6d58d9d0652367aad4c61308113c9e75982291e4d569e26884cb0a9556962e2821aab472e2456085d5170d2e562798b94ab43378c6ef83271bb9170e2e385c30d99567e30786cd0b8e102aacecbb3159617545d8559b96ce2e8417f8ba8ab3314440e155978f8a1e72acac5bd0b761b32ac9c23d0c8a440a92fc6db24be0b1aac8c66d0525563e2a185aaa2cb05f41d6809a9a0f01dc8b24d039a0e340c0b6558d8af606a4417558b8d5218b2ac4c12721ba1e3416047458dbe06041da8744ab0f182430384deab0b0b1c0a4878f0e5e55d2ac1c17d24364e52ac0c5ff082a18b2abfc60b2afb0c2c848957b82c60e92abcd07f0f621d8aabbc17d2506026aa0cc0e3082a5062abac17701fd45b68b69186aae71a74163556f8a7655baab8c66b0cce1aec2128d2f0bca507c18890d4a98b1ba413994c49e531b74794556f8a824352ab6c6e30d3155ae1859256aad31aa42d14f2982fe0eec2554f1b9e523c6aab3c5df1a5d35264a88cc7038e3522ab2c60b0811558e1ea845aaac31bb421384b0aabf15dc03791f8aabb13e4831555b89a2135c1ee8015063954fea9f8a28aab30c64a4395578a2e1b32aaad37d0a8950fea1f8a5294fb15d42bb8a7caaa7065c0f553fba7f6554449283ab124d55461dc83b3157d4fee9fd8ac6aa9f05f4a65554d88f22f72aa5c4c920c5552601f831aaa8f05f41635545899a418a3b2c17d0dbe48c416345a18aee16843b281e0a9a31b5ca68476b8af647bc3b581e0aa8705f4a4a409987660262aa0c31f007e41c2a9fca530a522942a9ec03105e9325636a8c9516f554ee2ba83ab0b4554e635e86b10b5554de29c853f21a94f46078923b21264f249e855358a7a14dc86a553384fe099aa98d09723de1dae3df876a8f371e6c639552f8dda420a973c50b25cd54b636e86d316c554ae60b8c1f08c62792a91ca5d14c6118c4c854f38a5a167aa57c4f529e551ce0bb94aea8931844a2454558c2e51528e1c57b238551762779392a7ff1bb4a2e53db8c2e4ffa9e4c51b27914a660759298a4b719cc92d50f5804e43d2837c4ef20dd10e62478438835f029c0d751f9877247e28fec2bd23f9043e070810e9c7738eca0b4fef8a2a4f6a7c0cfef1f02071c79d521f8db2129a81ec81105c515b62b682e6981f303c90f48fb91f623ce20d841511e5407e28584f90a913eae0e5875b0f1d3e1ea3990929eb7548c81e83a9174d3a6e7ad8f871d363eac80f84e9038e4faaa94c3af08362f5a7d9d4cf1f65549e185923aa82350445fd5525969626c42308b48aa4740f45e3552181fe547e8b682c09ddb015c227811c9d8b3acc76281c71dd9547601c81b4aa3737c4a8cc3311bd529865308a28aa2f4de47125515830e43aaa89c515037d43f62ad90fd103d5446529841b149d543e931842caa0f541c51d4f9b8aae15647cd4dbb9c7a36ec0e38da6aa1b356ca85d0f71b61542687b8dd0aa0f28e41d78a30aa0b375487b8d709b7f39246d681c71b7d540e5138a2b075e28b2a80c07d013d532ea659186a9ff35941948d70a9fb14bc2968c00882305e420854cda99a2dbaa65d17729954b5602992d49b7b36f46d481c71c8553ee13e94f4a19700e48654d5b9ab6071c6b854f9975e2eb41d78ba0946b103c51a51cda66a47349c354f789d240d2a7acd9b29db53b46fc54f389da139c7b7500789d213bc27a9006a9e3145486854ef8a2a079486854ed838e36ca7bbd39b1eed36c66ea81c71b6153ae40385dd8b621772a74cb8516e60ebc5c154e78a5652d264bc175192d17ae1d58a448bc717ac2f1913491b723641da88daa9cb09f4117942e94c3106420e8a60a9c7179c69754e19b8e37541998dcca9bf0e6c86954a98b9652a2a6ec02b1b0147d62ac804d23ea0182a47c4ed20152fbe5f7948ea90705e4a414e3b8dba38eaa6dcb3d16760ed45924e238dbe388c8c454d988c22eaaa6bc1052405520e0bd9482a96b1b6ca5a82c6a9ab02d41ec54d38bfe5252a68c5290b45523ea478b86a81f1b0c2899451290d4f1e083846119312c9e9e38b2f164e2cc29e3d3c7076a503aa67c4e927d54a6e27a929aa99b0ebc5b254cb8dbe1682a64c0af01a12c9e1d78b26a8df51bc5a754c7a18a40da2cec6df0b3953162f38652a9870d7c1d054c182a6058c04f54bf8cc2041c231843c8f0f47943c391e2a81b144ca0654bd8baa52d45bd54bb924e0ea449254b988ee0e12a5bc3b1164d52d698c862aa96710749ca54b1909e498a428c6cf083621429d8d12b09bd497e98c925ea22f445c9d854af82f205bc48354ad9fde18947f949b388be26caa55c181095552a605d83dca94f11bc34c54a5a6da251aa15c29928554fde9fb9082a9471804a4a54a187762cf2033c17f0db20edc0335475a176102a4b5c3a912d52bfe57f8940a427484ca3a841d17052a562078a949527106c20a8a92a93f054c134549d841a1732a1cc6bd0d8650e2a03c1fd245d4ed636586c90d8609ac0b693b50d961b2405994068f5f1ebc19d549b81620342126c0e104994f669ec841b082a3032a4cc3f306953cce28983209d7f3afc1148f32a92f01fc1d04ee3844e3b8aa4ac6db2779524e03d8046a77f1b6c9df4e139c4e38f41968e12a9232b24562845f1585523e20a8b7e97df)) (q (ReplayFast.packedGroup 6 0xff418a88d71985256e2478b8087ff2dac4ad83b917810e8e2459277030e1ad435c86e7096602d4405848707b20f741d183a509ae0ffc822816ca163570c69380f905c60ba4247848b216249dc94981870d6a1ae437684b3016a2e0440583dd0746134c1bd854522c7352c1988d1ca163570c07c90b12106055c69382e9091e122c5c0880b12de0ee48b1858117e9458e16f85c3074a41c41eb83dd062a0d8400f84dea163570c24790878de232ce6598b809a4f03e4247815521061bc45c0880b00fe32ca667c36109bd30361cf83a10d8625e60b1840a91d30e7ca4b858112f20ee46064707873e0e8435e870686030c048a747e9823646fa07cc7e9091e12345f987e9092612345e982e901f21fa4667848d11d20e7c16d88e5197d23a62c086bd05d203e43f48ccf1a4e12344728b8311d22fec6a783b9079e25c422d815121d5349e249848f091a2f4c4728bf311d20c2c65f9439079e353a667c7e9199b12442468bea8fd3124c24887e9199a2f3c6a38ba8999b1fa46304cc9a1ba460a661d0d50d9932fe1cf907107e60c540ae8bdb08b5320ea1c839e8fd31fa4211840d05c6123c641846d0ffe2fda659c96f07722fd2641c423081a320a615c95907722eba5edc66f0ce6137a3f4c42305c6124c4148bdb0fd22f5c6a38bb0984f160483840f9881a03e46138c2b0846320e17187ff176130ae24680f91759309eae580f981f20d7c2ea87e901f20d7c612849308462f5a612c493091a2f4a3f4c40d05c61ffa07cc0f905c61fa4ae1882917b71034355848f02821a845fb93bd16912ed603f83a48fd33184247848d08462fca0a3c03120c503e6247849101f2051c5f4849309221234236835f17b517562498491179d11c6247849117690dc6248848d176d051eae580f985c60ba4247848b091a175423880f9184e30941b88377001a01543f482f71a3a30a461583a5028e12bc5df4c2b891e122c24686b50d7a1604aaa8423177d1fa6247848d0fd1309607c8c24984f03e423885d500ae0ddc612c37b18991ffe3558141029a1a84843472d8d860e6c20540f988e203e4247848d17e60fcc247842117020c9462840f988e2123c5d587ff08e203e20a3c3fb073a05b207cc0bf08ba10342478147028205342468bf308f2276407c872d21ba049a3ffcc7f09e21ffc1e387030f3e4264850802919051ffe23887ff05d2123c2468bf30842108c5c0832522c6349a405c493091e2f423ffc2e318fe350465983c70e061e7c84c44718baa110c224880b19861ffc6648421095a108c2388c2505c631c2612c2dd05d2122c6138cbf186a3094aaa85810d99309e16e82e918fe122c613909916ce23443cc8325186a1f341e38c2b1a4e0e6c3664c278916309caaa88d10b0230d43664cc9998630ba3ffc7ff1987124c2468cc29017124c246880b198711b41af8bd2997f004400f80d098d70034a3848db91b62332405c80b185d30d6286860f09bd30be2468bac9017112417182e909161084256842305e63474614937d0a9517562ea836506d61ffe2498ba08bab175418247e988422efa2eac493091e0d845e84305891e2eaa171c30505c514c60f793c8860b1754182853118ee31fc27282e9067e0bcc831837b004600c46178c57186a30ec18087ee8bab31ac63f8c770b321a0cae387e90ffd0b8e63f8c7705c63132182c305065a3142182cc7f18ee13941828c2f0baa32fa182cc770b32124c24683048f870d3c179453198fe31dc2cc84e50926123463283370c4a0ef43e187c9101e202c8588530990f1a0c2b542e389ca0ccc17195cc98c3123c2488be8907f00c4a4d47dd8dda12c21abc6e724ed0ba663f82e906ae1f7463b47e78dce12c23eed5cf0fba30ec62b95c520d6203441f47dd866e0cb419184c90fba1f9c17a800b18a231949878c608fcf13242668c51190e0d7c3f34c87863231941f98c608fcf3194ae48c608fbb0bbc3f387dd06f631aa3eec32305e90d5e1748c7f06ae574a3e3c6eb0b551f1637587c18c161942182c3050f521f141de441f802a03421abc4f909261234aea8ccf190e16641de87c10f8e1e9483587dd0fd20c141ab8cbf1986107cadf837b2b8e333220fc491091a0cfc20f8cc8ab7f124c24695beabab30bc27085d518ed51e61ce94788bab124c2468599077a1f2c3e187c90eaa203c405914f0ad215ac25f85d50a61574eae782e8aba300c43dc55cf89f231c2174c2e918995736249848d0b320ef2ae5c491175157261f983d6a2bb108487643578926123c1ab42e998fe457426695cb0f321e8cae4906b0eaa31dc61d95c5005e0ba462b8c61088644943f78c34ab9731dc61d802f05c957263cf87e918ee571c6355597ab8a35521e3c48f092216c41e342e3ab2e0b8a3f3c48f092216c4ae387e7078d571e247848d08cd4576626832306620c9463b8c65099a132461d8c51005e0ba463083f3063e005488d42e9891e12442d8915d05d1119e3418466a2bb45741e355c58926123c2ab8354860b124c248830486af013c1ab53b185b20bac9d855c3891e12345f955c18de212c2adfcb6f16ca2db4adec6f1212956ee2dc82048ed701dc3b550fd832643f2a52d4a516da0ec45b255b98bbe17946a755b78576183436655b582ee210aad9c6df2abd56b602295acab6314f429b84deab5f182c3294f278de2) (q (ReplayFast.packedGroup 6 0x3e438186910d721ad4358848b091a1224064908d05d22db2064c11f004616fc2e085ad092217c49098223019a33cc69e8caf014a0f2423580c8860b18fc256830486fb25e41d24305861610ca16fc0f9091a0c141e382df099a16f42df85bb079a303418595c30802235c20390710b022e0c5fd92e706fa14b452743cd860a123c24687ff17e50d560628ade85bf0f1c182848d185e0b7c1aa88e507fa353c65f836b06be137c30988d907990ff62468305185e0ff41af8bac87fb03e427d848d06fe2eb21aac3c7060a03e4246835509f613dc5d1921117050d561e38c2f05be0c14245848d11ca0d5216fc2df05ba0b6c64143559a9e23341aa8bdb09be0dac838816907fa1b32617c3052b852e8e07c84fb09ee0ba23ffc35f060a30ba1e3cccd060b0f1c3ff83048f3f103463b4305a106054c0aa85a5060a123c5c08d4716cd0c168418155079a055c63f80f909160c8c1dc83051a8e1c0c46a88d1175e0ba42c084f717450c166388c7f21060c8c0a9808d01f2123c2458cb31756160423b830518761e7c2f64c7f891e1ffc93b8c7e906b0c2c23847ff891e10342108423106a2e045fb87ff1499333e247842317ee330e2068cc2906b108c210840d18e2117407c85cf0d561a9c350846f199e2e1c5c48629106a20643434ccf8846351c2068bb114661ffe29787fe998703e441dc5cf0d5605040a686a1107531fe4b78d4712b131c61e384b10846103407c85cf0d56123c0a0814d0d4231c46a38c7781f2173c3558141029a1a8441d8bb098e320ec5fb43c7891e12441e38be8908f4c4c4234c6586be0e023cfcc570c1603e420383dd001e477c3cf4c578c1610948484c518b9e13ec27b8347189b103441d4c3b89ee16aa59dc2c72632189a1fec6bb07fa235a46cc07f02d2058c24586cd16760b6c18a830b01f2123446c8bdb09ee16ac5e0cfd516d92cee205844d073d1f3e406909e8f6b133c26e85ec8e0713ec17943ff89ee17b21e6c589062a0e92147c28f0cf10df607c85bf0b8216b424784911a6233dc6a080a9079a1f3c3da959685d30ba468c83371a390c16aca85bf0b76059420342e986660cc46a542e3888e0df207ccb3b05c603e41ff908302ae05540a98305096211b438182e90916235446888cd17461b0c6a783cf080d2e8e5ed86cd20e2183c1b584de96770b8c18280f907fe2e2c25843ff8e060b8c18280f905d2124c35986b1289e0ffc59d8ba3096605440a9845908ae44ac1e788dd09be0d945d04ba3860a0b8c1ff8b8b89262e2a59dc30505c60ffc2498b3b171711b45d04b3b81f20b8c1ff86f1092612cc0c38b7317aa0ee44b043ff8e060b8c18280f905d2351c57e82f301f21c0c1ff8afd8d6a1accabe43ff85d203e418287030d66513c46682e30de21bb42a283fe919b134c26a831506a90ffe17183051a8e0ffc5b34703892612445e7830505c60f1e6a395ca85c730941718491091a0f1c4668c2501f212442468702919b309418280f905d2124424682df119a30941718491091a0f1a466cbeb079e23941aa470388e22faa1e3c30b17d50dc608b802085c7309418280f905d212341e382df06e20f3c17188cd1a9e0d5418a8bdb09be0dac2b043559a9e0e7c1d2836b02c656a426f42e3878e0c141b883cf05be03e417482e306aa0bcc831835f0022353c1cf435586aa34641928d2886ab0cac1988d0e85c70f1c1828371079e0b7c174848d062a0b8c1af836b11b2137a171c371062a0f1c18283cf05be0b8c174870320c6004426f85510926123c62b8c71187631dc83783548e071c0c07c8c6491d31604a35437181f212442468b8b0f3e12442468b8b060a0dc41af88e901f20b8c1748afd1a96143c59d48e9892212344744afd892212345c5832b18a20b8c1748afd16774bd418f4afd8a1e31c23cfcc650e070cc462643c7892212341e38bea8803056c0b18d4308b50f1e18280f908e20f1c36186bd07364a4420343c781f211c418a82db060a0ba42468ba302c641c41af83c711b22f6a1e3c3051746058c838836d01d603e4238831705b60b8c1748c7f080235041e387030f3e2cec1718c7f091a0ffc68e88cd09e20b9c0118020880303e42388ba308020c140b1907106be0c548498afc96770d7c1794afd8916059436682e915fa1bac2a44afd85c60ba40a0848d0a8a1bcc59d943b15fa528c5e44ba381f211c418a82db060a0ba424684070d76183c46b907106d60d7c26f801105ee23341ff80f908e20c5417484070c16152a46bc15d073a116a238c4050806058c36183a4860b570c1828c60874754bc3059464860b11c418280f90746101c0a990830de21ad4a9784b302c6100c174848f10160c2c18a90710a8a2e041bd83fe88e303e4249848f0d661b0c841815508e241c45e8447181f20e8c359908302a6101416d84b12286184c307847105d2123c405848711c2333a238c0f907460ba437384b1210611dc0a9847111ae101c305861310160c2c179895b0a960ffa1d1cc6101f2570c1d18493091e235c1858bd091af124c24788d702a6055420486c3074a2f4246bd0830d661ad4204957b10150ffe07c82e322c50e8eae18d2701f2123c85883a3210e450c1ff848709610ffe24790b101f2570c69383a307fe421c841815705d2235c249848f1745235e16f848f091616042e183a507ae) (ReplayFast.packedGroup 6 0x157c224837698ff14f4ac34c778b860f72638c5b11729318627d85f498a3110c1ee449380e2124c3c787930e5e1c7c0a78c4d81ee04840494c3ba2de025a617c581062e0e92612d4b121391c0626584d70be905a664d8ce9009a331c61780272582331c6a6870102ca05a40ab815f05760adc612945d1aa235249928d02985f326c3608c3b0e020adc15c811f055a1ae434c8d4502ca05a40ab815f024a30bc6564c25984a453a61dc11f19361c0415b82b9055a1a5c6a88d4d09d619ec6638ce9184a15648ca4c258e020ae415d8c248e03055c0af816502d21c0411d8d028e03326c6638cad0056088c15e82b71a9a453c27787530e9e1c543ae8ce9009a427c3808060985f4e4468141b18ede06442d980a50e921be40d88c529853135c1ee4c258456089c656923f19e130663c987bf076615d403891d10701305e24c91f0981b0ecca654c0b83c6434209fc07f2982169204ec4f5271d025e04b813f0139302636b878f0f2220dc40e95690c59301e15980e10e812f4636a810708c6480a04cc07101312f26308826904d6083413f4bc38952482421f4bc1a31204149284bbd884e43b25dcc6a3050d2ede1b2941c97470c2ca4b4b918992134c2fa4b8b835201bc2bb882f2396026a136c26d27b52dde2f3865696af09c45a9c60d0cb12cee20c84aa967311141eb430189de0c02502d4371409295ea549262906717fc4a788332b01280e29581ca92ff4274217497981fa05e490d495b815256ea079c0f302d9236e76c8fc3044a3bba46cc4ed09ce13c481a42e580520b9246bc02721364abc02f48cda60e0002180c027060121f620a8bf090eb2ea420a8bb090c313442658546907713542678546901700a493247ff854a09fa3cfd23b27924f6a374c60d04cd06b627c850f0682152a01dc2b712a230a40c88cbd0f3e088c15282a719ce324c68f92e5004e15648a790f70e961d4c0ed90650ede07543ff8d21007633ec11d8ca9014a314c12481ad03521c14430887510fa048c160868128c500ee3ff8d21197a324c3cf82231a3e453c3a584ef19ce1564013895103220ae415d8ceb19a61ba468a82d70b6200ea3ffc79f047a33ea3cfcb7719f51ba605082b90576334c10c82351a2a029c65446ab89de4bfca2e46a785720aec11882188d43190c8bd462988361e3c39780e324c1189e4e48bb308ca2eb22eed1f3256517560c9804d0df116ee0c890ca8b170d1489b454589e649742ee44dba6160682237c993018a280a235c185097110069e480892b590ff679490c5230d0f363058402829b0af42c586cc81f3357c6ba82271ab103260a680f9079a108c064849317ae330c07c43cd81921752182c50f063103e60a680f907fa10041e6837109f612cc25881510dda322c18244018192202a1fec0c90926123c5e880c909260ff41c28ba087fb05341e6c0c917150dc6373846f09610c1622b86b109610b7e23780d8823304641b8414d819230920a0c8470d09032618280c917460b7c1fe8afd0282053424683cd06be2db21e6c30501922e8c0a082df07fa2bf424680f909f60dfc5b640c9860a0b7c35983fd289e2bf40a0814d01921ad424688cd08020f3446d84df06d641c403f8bc0879b0b7c06483cd01f1100618282df07fa2bf40a0814d01921ad407c848d06be41c41e6807f17062fec1dc897087fb050466643cd8dd61b942f643058282053416f86b50d6203e431f83cd06be0e7c18283f308590f3616f848d028203e431f8bc9081a20ea174c433085a0c2c1be4141829a0b7c0a0840d1a8e1bb463b4141829a351c16f86f50dce1bc424882e9079a2ee459c8bbd01f2173c35381410d42100485a8050879b0ba40a68d4705be1bb42488bba85d303e406482df0dce1bb40a685ed1746351c57e8b66829b0ba430d80c905be03e42e786ab091e05040a686a1092212341e68c0707fa2e3c1858afd081a18a4628883d0bda1e5416386e916ad0ff617483fd107a1e541e6848f02821234235805116ad11ae16f848f091a1bcc60b83b903e625fa1fec0f90b9e1aac3508629066e189a1e6c2e909220b7c378848f079a302437a8b53080203e41fe84f71aaa14ac52b43cd85d203e42e786ab028205343508c4d05be123c57e83cd1701100607c85cf0d560504350859916750ff616f86e705d2186c06485ed01f10f3616f86e705d2186c06483cd01f10ba616f82e9091e12442468c070dda302a174c2e905be1ae435a86b101f2123c245848d183218fcabf908d0c822e3c68583371a090ba606482df01f2123c37686e705d22bf45c883cd974617b21e3c18709650ba616f86ed091e1b9c06480f9095a17b427d83851785032616f80f90b9e03241e386ed0dea0ba42068ccf0d56123c0a086a109222d4c98a8c0a85d3032463082df078e1bc437680c901f216fc26684d30d6a1acc1be830b080e15140a98163096641c44ad82e906f61c0a1e3d5c301930f1c16f86b10d6a03e42df830506be032422b815b02ba0e943598491091a2edc203830b0c7e10ca1e3c2df0d621ad407c85bf060a0d7c064845702a21bb43cf84b286db0cfc38140c985be03e435886b50b7e0c141af80c8860b0e7c46b90708193572c16f80f90b7e137426d84cd09a61ad435886b306fa0c2c46b907106da0d7c3818305080e413c06486ed0de215141748b668193))))) (q (q (q (ReplayFast.packedGroup 6 0x577c0fc86f104fe333c06d815318d20c7c841840d0c9e418c78295211165577eaea84d9059209fca608cceabb7136416495db117957762c094eaabb7575426c82c904fe333caed80db2a41576eaea8197033232bc472840f11bd57662958c08abab33f426cc4d911e722040d4889c91bb133c26a93051173109409f44d98332065c86284d903ee20eca7a48b7881a49dc46e44d9832e066486284cf09aa53d42a381f50332065c8628df10192098c06d95d511020ad426c88c510ba22bc0be938b00de1e4c6e28ddb0506053a26cc4cf032e066486284d529ea151c1318153195e136420684b911e513660cc819729ea133c86284d50a8e37c42a5851f1102075ca3086c30bf2098c0b181531bea4efc1a188b7215a136445c55d59102075c0cc819709aa5752aebc1971b6336c46cb552182f25482a05c8f9281622fa44dc8a111360ebc45155d584c651840ad86bb0525227e450889f081e44a2ae4d5c906fd574e657827c840f16e410355cf8a86182c2128722a2c3057c8b04ccf8332065c66755b3885a0d3aa52c6d52a8d46fe2bb91be80cf18040334b3b82f62cea1fec18107f94db69b694a4aaff05f4ad9516580e245929c8c4252afd045608a93909e0309bc78055cd8482452aa55c6e129552ce62e38b38985f021c61754418cd651021d1c4230745558e08b9562aacf181cab3552d8dc254b21b7c58506dd1a9e05786a698bb032462e4d3b819234ea662c0c91989020616c81d71102020287ac4e921e94d1627993449e6305d4798473f88c61cfaa12c1752849043e0ca810e90a305bc42855cb8db6018aae4c38508ea0de2ae3c34120c5571603f9070ab8705f438c871d21c61e44417869f058d1c3620a80e30e1956fe0eb81f8ab7740dc87281e0918322a408288669173230442c83b11171565e231924890af1b54aa3938910ad563e0ec870aaaf707dc26784d52af555f62489246aaf7151c9ff8548aad305cc8ee5085835214ac84255558a56168aaa9c197059253d247dccaf085923760cc8197195e431447d4881910207c446e54eb8dd6563aa63c6e50b553e060cb8f80a86f15c482f519d80e255da476c0710dc255da46ec88103da23b48ce885b117a2204a1b88dd0dbe551ca58c7930e3e05f4a57c3b3211546760f788808b3b46742ce48e191ca21b423088e0a91b133c0cb84d50a92483aa38c17920bd51960be9186a8c732bc217544f88da0de226cc01b09b21bc425b846d06f2420c2d5834506fd50ee0cb8d5b9ab63562a1cc6ed096d30360be8c0ca86f02242c695528f9f1f3c9c254358f1e1cbc908543388c6460aa17c17701ed2ee65dc824ea7eb05bca19913aa5cb046c97253bd8b0e07aa9d1d26f0cae183413a439785b254d488242ff85fe1ef43eb83970d524e8a9c8c21305254e3e36c8062a65306041d793258aea417a89fc2d90dd6150c89f5211881e484298cc6330c7e1b3229ac50309d2071c29a531595be0eec49453138d861ad4328530f82aa057417d8138a6175234973d2e706620c9c707530785b219c433a95b08b7714242dd52f3844e2e52973cdff06563802972c1990cee0a4a971c17302e22162964c45b08aa19ac24452af95fa4252949ca4f131e285ca118a54a0bf1b7c82f52918386483a93ac6df2b0549be37592c8a4cb05e4160525da9824892928d4c724e948e61578107265148963068268a4371b4c25351498d6212da46ac52b29290b6616c88d49c0f381c70a83291c853b5606293c680cf14bc0334ecd82f64522757ceaf1d9a089c76a521181c64d72904c17f22a948062959580a3e31bb425a51d1a86a1e02606c5751819472e36a9576a37f1b7c2d151b1a49248045bd519582e6041c09351838cc21b54343516fa3624a028b1c4050d664fd28b0c1610d99432e27885b312b620b63ba882d0bb543163068264a16b53ac40947cfa0ca1f3a1aec0090f760d723a3c18f09de155c3a3909a99af13d466b50b180524b8c9c250a7844e429a16ec6bb0d62195216cc2d905ba0dfa848c42b0e52102a843c6d700e20ecc2ba852b22c141ce12d81c2a0df038c822c40f23a940d636b852b2b69401e2138ccc9f87190c9064f878b020e7a7a6c08920e53c0610486e89ddf46c485f4edfa242213c05b80d89db31834132914128c11f162a184250f8928fe51f8a389d77003c006812f02393556366844d18ed35462f48656947f262ca118a3e8f5f082413f4417882e14bc3d74d4d80ae0de26a5c3a915cd236e76c88da9a93061ca974d45883603849304d43a846240a188c3110c2e3e1a6a0c5bf0be934f67808ebb044e3b7a698c9dd169a2feca118c029a531ac42e64d278dc61962690c4430905347e23091289a3b32bc05d90929a331bb48a14d1581d60f4a687c0550ac1342e36186b50cb10dbe041836e9a0b401ca578f4d09c63d2a67dc5df0bca137a67bc3bb0e712d5e3778b5699e728e420d8a3c99e304dc06b4ceb8a2e182c1904ce980520b9a673d10900524892667c60d04d50f4e305840685b70b6c18880eb080e0f4c26f47098052139c2818708999b1b9c23b84b086df0dbc8384cc79cde049475e4cc3909e427265fc5811e650bbe17a82ef05e532f623e838499671bb42119276995f185ca1748db91b63d3a656c443295132a697992b099370c2c5da4c9383fa490c93792389907) (ReplayFast.packedGroup 6 0x81c122848d0592007c13e40c980560f7a00fc207048a123406485af003e33f416482a7053222f4436888102e60b043c590e30f1e1dec073877d0f261cf40c680e10182030c126825111be23c445588550d52478c1418fd103c2073c42d807519661be4472870f25b649c200fc5af0c36081c24682c9019206640cb8605003e08ec7648ecb1d5a3b0c7288ec1229e13ac2d9802709b201343a587510e9e4194403875d2562176498086810e1a219c07093f48e1b081c161878f0f261cbc39e913d00be035e070942e803f181400f81970022035c44488631d923b2c7568e511d8205cc8a782c10e961d3c3c990650eba1cf495893012279181600f80110446035c42b45af891a081c12282a519f9081e2d7848d019206640cb860519fa32bc66780db02a6081c78b8f7d10a63b241128893105a21621efc5b325e5081e0cb848d019216bc302801f0022081c1ef80d51ca10f7e0648197033239c473285af091a181467e8ccf02a6036c65780bf044a20cc4168892840f16bc24680c90c0a33f46678197033232bc16484dd099e1c3442e86410c8e214c10392dd09ba133c2fa8ccf02a6056c0cb8199195e137400f868d0d2e446c22b84b511c23dec1128ec6840f054c0ad84dd0332007c0cb8f0b1d5a029442f8207055a1a3434b911b08ae12d44708f12840f065c0cc8f0b1e12137400f828125ca4ac41ef875f1e221dc4103485f89ba133c96e485d8192007c008885d01aa215a42ec199032e217478c82251efd21760cc819704564eb242bc199032e4fc47564853803e004406a470d8b5e1234064860519fa333c0a980db032e0664657801f0022224c41680d50e1920b624682c9111219043239521081e420c44a470d819212342d7860511020b24444817905821e2c8718d07111e1e3c3ad8197033233f4657861b0e1a009c8a7874b0ede41ac3b1882d12b6214c2d98b9490a7137400f81971f1a3e0c1ef835f111920b68a787530e2a009c4408199032e3dd442992db0aee3f42386c0c90391181630d8199032e088c634823b047a216441986050e1a3c2a2d7c48d0592032441685af04fe4d8c111823b106520b6064848d059209fc9b18223047621622d7c48d0b5e0b2446288570f161df43c981970332229465788f70922220415a882d004e09fc11182a7054a0a640718179229e240443888af0ea604148f18715029e01bc96d482d891a16bc16480c9105a09fa42bd19b058223f40be81f710b920b60cb81991e16088c11d823d0e1b3ab478c80a50b6613ac4168c528b5f227424682c9019222040eb85af03f216443868223047608f442c8857106706640cb8e651ce239444198e7690b306640cb8f171efa3b247c78833814a20cc3f74857832e3654429c199032e13bc8a7874b0e9e1dbc3ae909f1eea3ddc76048338b664cc2386c809091916be0fb8197033232bc24682c9019209fc15382990b5e1b6c161878f0eb6072c29588f50c43038c20a95208c3f0a7c0fc460589de009c442914f054e0a9414f82990ea61d3c45388651132225c38a875d27121e2c3be91e3188622040eb81f90b22427a26cc70f0e2a41943a992b103fa453a246c0c9032e36ca0ecc35f2b89032626c829903b207dc44081a909b2032444082b50332065c15382a5053e229c458887310be51cc4638caf020a01bc16088f92afa1e4a064c1d903ea136444081a9116e13640ec81f711020a940d482b50332065c064889910ce216446088c5195e4b8c03788bf09221c32064c881035213640ec81f7054a0ad40cc81970daa215c0bc8793091a229442e88af10e232bc0379577020a23dc0649246891b06640cb88f3195e1b5441988de83b322cc26c888103ae0a9c152829f053207e40ec8881035606a4246823d0332065c13e8caf0b5e181447f88f9120214ac0bc841529a5181641d889b032e066465785af0daa0b0c3c7878b0e5e20dc30285f90d4609ac06d88530bfe21bca0581790c3e03dc3108eab024a3252429c77d11020ad4457887102f20414ac791e28c0b1b543028852913733140e38d3a90a723d447e883381c610547aa4605910215dc4a788af240222b22d7c8811186231c45488c5117e15dc36b852b092220ca246c881031a186c9ff8c691142214c44c88a710ca225c451848d206e1b8423294230cc615dc207878b2ad232545e0894f0ab215942d7860483b322040eb84d9053e07e415282a70352133c26a81d90a8e55ec63488a11132229c43284652302226c46e889e83b322040eb84d9053e07e414c82a5054e088c0d481d9116f31a444e41d99f02032444081a9056a066445b88531132229c4328897114622948c486df02e604142bb852b1f7e3a347d28f430f1601340ec8027129e1c2c2da810e916f22040eb8199032e1354657826328c2036c2fc86b3116e426475e93d70a56230a84cd52111893af69df88c710ce230c368816f277e210c45f48b3899e004483184cf09aa43142a484d9044622040eb8197291a22cca7a95531b7e575ca1d8599047608f40fc804d2076023403087170e2a1e8c3a9914f1e963dc484c8ebca18b136411184cf09aa1644459854b11e631a60cc819704de4312459cd05032e36fcaeb943b241e427c40a88170f421d548a78dab1b3a0ccc67444d99102075c0cc8017099e065c26a801109b20b24aea8caf2bb6)) (q (ReplayFast.packedGroup 6 0x1fee0d495c28fab0ed4a5544a18832494220bc5d9013d043e36c817f082d00de33281750836487c3f887df0ff60b54083843d0fe643743be87f50ef60ac436c8c9d19320a2414384a12492013c06180c1021e4a9442287d5006e1dd4887895a99c702040f54cd9808200f40b64cd1a7b60f6a665c2292735332600c80d4998b101c07580d4997308d48a54cb582e64f8a658c0710aea47e2653c22b2399225e30584250cb1027604e889690cb02744324397813a0e5a652c09d2631328604e95a4993f02746aa4c77813a31da079c09d01e5323e04e921699130274840414d813a0532642c09d29a9320604e959e98ff02749b545c3813a170a63dc09d2b2931e604e955898e70274adb4c6d813a3f1a633c09d26f9318e04e91048cb7027432d4c5f813a3b722e2c09d0b89316604e9254816b027405a4c4f813a47f20f4c09d03d1312e04e911e988f0274878448d813a1232621c09d211930fe04e90788d9b0274366416d813a05b261ec173199244f261bc09d0b8644ca61aca4f081e292a618c8550ca92f6e04e889706391f0637684230f812efe01380251d6111fe2cc909e855311fc1548480977344a450a4b2b83ee4db24cad14f004e4ae24b2c1f71249239626984cd0a911ea628487488d6f4d5c1c491ed0f5105661528482813b30f435b815918da30c404e8c4f21ce316463c830118bd027661886b7013a1e8c3aa933491c30b2413e489d899a151a424c40f165520c61d88a148fc344c413547aba35a07c4898479b89a617ca35bc22302b231b48a58c3d0d6e32041158c368d93150c60746b7987a312c0ac8c6d264e1b2463986b70f36313c19a8c668d6f056463686970d6e088c27d85f50b82311a3cdc6c918e61e6c62781c725351b260ac8c6d2b26312a35fc0af19e11ade35b822518791ade0fd815918da1adc6538c852b262f6a35bc15918da088c8a5449b8ede256a24cc50f064112561f181810f564a92245c29305590fae288854887d345a41bc43098c8a4d8a0c0c3e3061105ae2ac90a882cf14a4296899482b305649ea8bb882c307c40df4159891605ac0b3815902c213ec1f586b70302126424a8cb11a0619144b28c35047a0fa224ccc730d7e1e6a24ac4950932303c3228c4a892f276c1d789d08303060424a849709351b164728bd28d7f069c8e98c3c8d6f122c0c093968937263c527846114990fae891848b20a60cfc1a2879b034e227436486c50a3a2ee41768c7b07d6125424b818111c211742f385df0c8e0b6406983810d8a059c134816106d200849ac80bc89171adc35f845d0d320fae0c091450302125424b83eb1062276a1f5c495092e4d6a1f4c181092a125c56f8add08c226821c6c3b116810dce77782c08303117424a849902b2058424b837317e62fa415082ab02722d245fc80bf030250d4162437388ba12540ac816106e60e3415582a102722d4424c8bf1017e50d481b438d85562ffa1b9c45d092a12640ac81610916126c33d845f0cc22f4c5f5829b054a0a8409c8b1915be2d2c05f8c630562042c36a8c931606310c0d3808519120fac5df825318fe0e3442483731972089c61f8ce2871b0f8c1c483e9071a1f8422043eb8562059c24586c51a02099c66c81fb071a0fac93690be991333fc24c849b010a318c24a8adf177e349424c84951a462faa63fccef07c633b2621c1670d8a09ac0fd90bf0efa1e2c5bd4bbf817e069c1298bbf0f360dcc6448c9f044e323a5dfcbcb19962efc61fc6450be12f2e327827e97732ee41558bca977f2efc6a94bcb892a125c5e2cc3f17592efe1138cf4939f103c5d449cd81c63b324e5c9cb17962efc23189cc93972f144e7845f139530fe5d9845f17552f162308465178923064608ad0986b345c67a4bdb97b632d4650822719492f6e61f8cf9044a33425dcc4971a562406a6c89c891ff0bd4179800b09920c7247ec47924f123e636186b50b12161447bc8dd0ca923d636991d691e73afc1158ee291e3103c1d78bce91cb0ec41d98bfa91bf05ec06284652496492246ec5e90bc20632463c41b151d23169e4923a90e721cc0758404918742ec3f448c1a8da2b3a45fc84b0ec6416c85148bd84563b5a45bc66b279d22ce38792b29163182c32a48af820e565a456c6ed231d22ae36e85a2910b01bc442488d88c62232454c6ed20e20e7c0aa9083084e108c18f48a782fe01bc91947d1a57a41ac3e848a588ee0e02451c2a303f1228600f887a8deb1bd48c7489f8aee417a44ec16702d6011a44dc4750226414244cc4f70be9225e021936e912b150429d818c821b043409c454f86a6153a449c5432745223e0438020911b041c8ad93ed271122269e490752b5922161dd817f22ad21ce201923b0c1e0872438cc252b5a4f6a437c66108be20043f8921a90db1b0c35a865290cf00c495148658a26555a16cc2d919f5218e16c8c7e90bf0b645ed485d85b230d208cc2d90231043616c810c90b70b64ab7485985b255c242bc2d92a69215616c958690670b648e2482d85b256e23afc2d92a6d1c3616c95b08bc70b642f1460585b2353a2ecc2d9250916be16c926889bf0b6488944d985b244d2246c2d921e50a0e16c90b8849b0b6486a420785b241320e7c2d9209d008616c8020831b0b6426f40e78f1e1e2c3bd877d1771007e2468207048a007c11e8cfc803f) (q (ReplayFast.packedGroup 6 0x4b4e969837eaafb09a43279098aaf70414924557184ce516410351eda3da065c13154018b9650044274833a8b220caab7c5c3080d49863fa872f24c155663318c94816f02dc0b65557a0fe47cc85148f78a6e1bac43188f6aaa71bac329553782f24772a9ac41316a953fe0e78406a38b13648e254e5816a31da5b4c41916d1349e3058d26a9b307ec940403788c200da60bcc170d99535642b8c46a9a7160ca8954bb851a086aa5bccd921a152ae29f818ca91b0a341178c7ea917007c16c548998f64832a3dd3c90695032e06580cd0041472607191c8a8db0cb470d544581c65112a35c183013d511607f82ff0e55451635d9144a87701344ca54358afa15fc8404e039c06256c6ee503d89da40f42b447758eea205a9c3c8150f424e1c6cd4f3f9e7e2de47ee540b8afa15fc46e886ca7eb185c21453f1a5160f6c88f53e7834e06fc625c95118954f5e99f85e5227d4efe9bb93bea7ab4f242879445063d4f2e15d860d072e34bcab3868d0bca136483c510590ca44129dfd3c924fa0c623a3c2d50e8d4eb62d5909526e54e8e37585a70c72340a462c8c5195d476636a868523b22dea107c20f042a09d29cdca2f145611944c45397830e027a9bec11908a949ae935898ea6df481c216536d82b60164103536ba23e120a592cb6d164a2dc4a1189ba84430a4405b8220a6b7112433c535988ca26fa8acc6d322b141462db9050a6af44a499acb0326630384a905321a252285a88ac5b721c243ac88a5169a2d2287298ccc3f01a14c1e59b93a517594bce0d48d06920324045d6507388c22db27d1c40d069e41ca767c01306412bce63d85ec94f728945798a7a9c9f3e8c0928ece805b00b4727504fa09e2d3a1eac3d501b14b960719520947f28fc50952e390aa340a5edc09d1e662f6a96ece811be141de35993209d0337ac1998df8871f0e3c5d847af84d21ebc1354e799cfe394c73c90771d014b5e26484d30bd94b4e1bc844b07094b261968daa9c3338b470c832d1c914b06a72827ea4f349e46d152b99b8e0cc46e8512fa25e256a3d3c55b00a60e243d3935695e706a457952a5a5ea1eda5b4c40f16d14a1670c832b1c7d49e66d3832b1b3d49c615d818d0c2a1714a3045bb85a616ea936c61708593d8e2d98f62a4d32b148948aaca4ab28e49d28a12959f2abc9d28acea48f56b418c937724f948ce65795ad2475487e0df81bd09924b5a90dcb6d23022c9290bca39147a4e8450946198a1a1862900c0130f6d47f65d69181166d47e659293a516d947b630a8266a3af106c56f51d38c2a09aa8e2c561031942961b0856085b7429416d9298a2d3103c50c46718cea19c444a50cf98ce433a54cca9315313f4e507866314c530de36b862c983f1b643678c1e89e313c427a948f1ee50a4e14986711fa527a661b86cc93c727a4232845f13c5458636186b50ca9456e28795a8a2af1b1c0b28408a28b158442e51419c7e382c1988e2c8ee71dcc95251358ce20a4a891c6bb224526ce23289b2a2674504329860d0389448e2b08614a23f19dc9e55115813a0c82889c5c32235443e1b190709987330c8495105813a0c7a879ccd9037943c635d828d04d51a563478694a1cf185436650d584de237432950c5807a070a85cc98b018a27e27a3c9cf17593ac67a38f2504523ac285ad4ff1ac542a604e831a9e673ccc1a5509984d209ac846c22f04fd42069898d0b11ba09d27c0cf451f023baa799c351084a3cca83cc6e318e541ce20694889ed7312c0e14f2f84b61b3269ec18b04fa09640b64873a17621ca60bcc170c26063267acd3d19ea3cbc7b5505b968e103c5a55053921624f44b8942312ed413e4ef8bfd28463012826c2d910d93f4e33a818c857b0af443290e89f8f25841d789709f8302d488d46958d2a1b327d2c4891a420dfa7c7c8650639185630a861103193e362af86cc9f071d0c7094f81844a3f027bfc8dd04853df631a86410d993dee1138e828bef17142fb484990922cba7bbc63b0c9a1b327bac5c90cf10ca67248e0b065238626eacdc71b920ca46ea4f559706522c4df4f1990aa194a126c51d04990fee1a583fb06a124ee28c907289034b2424043a995fe0ea449d4f178d761ac43294f1387a2120a788d31515c13c2e057821c9e1321542464eef979209f255bc3b7156d350627d8d409dcf24a4062890a9dc7445496d4edd9cd63c7c01292da9daf1b8c765c24d0d313b2642f8d4e9d8f00143a94ec38232115a393c281109d001601287270e2a00120ced2c103393b0685781a09d7f42bc6434ebd8d0615121e5c4c10aa20f2c21a83789cef009c9f38e769d5b073c2024e77804e41fa738c60b28a13996a5d892c843b171410e4d55831e06447874d4b87560ea460f49d38756274a676cced1aaa0eac6a54d5599da2b5c1da8ad49aa7169ca354d4f8abe0de2228c45122c12756322823d13a934ee1b285609a573eac1634d2592260ec45134985a96e24da4b5c96b17c60eb44c2496b876e25aa691c85f08b1345e2758683216a321a61bc85f186d340e15c93070d993406027899483030f8c05385b125a6060267fc3892af133ee08c836700b133e6366869905720ab267acd3d045608947e94cf19dce08947dd4cef9cce3d040928eb099db2b1c55f83af15892706232845f13813266a3d83ad076e2912422c0e90179) (ReplayFast.packedGroup 6 0xc046f75643ac8637aab43c00b063d579eaf38dfb2d0715646e24a7b94f636caa47c5370a7a169c2d488a12d06523ab42c5371142182c01f88629d7f13bc75f81a0ad0755940b284d70a6e16a4450860b2aca507cb438f5b02b6348a579d6850b52169c579968309f2418c0078537114231246fd8d611b365a24b2086550122182c8898df2ad1313bc4508591044623dc2a892ff229d5a1e30583cd283e1114631403f863e0c1401f836120e15a165799680ad072bccb4096850a6e14f42d385a91142164462496410caa5a0c43156858b222bccb4088a111ee5a0e2a895e6ad03484c6fa5541aa820c12af3cdf51bd637c4198903c95e737d45798543071d2bce6fa8af32bce150c60782ed068214e429f85a70b5207d40f881f7114216446248dfb291e135c6e2838106c20d941b48d611d5a073c6149125002a02e481d808b02da062c08f92b30e2e366c40b967f89de427aaf3c37b0a86303c1a085390a7e169c2d488a11892523c26b8561228a217caf3548f831a21742e18402a70f0ec456f45678ace0682579c3230b222bcc33d8dfb1bd64e1c2b54af395e6523ab3ec08b187d523e19185911bf635846f5948f19d21e743ae909f1b892bce2a1853f0b4e16a46248af2acc30054b3051038482440ab24c2412c92310a606c9131422289c6068a2cacf7312ca5b5501830e54029bbd5ad26ed593e37891ae9f77593c7dd5679848217c2b3bc6f3212959d627d8c8a9a4b349451556738d76181c8e2533b86fe4cec1c256718d9a319c2c753bd8baa1d2a15ec085057a4ef2a72d4e502d959be1d28087235959b66fd8deb207a47342ac8f1ca07b37ec81e8deaacd713e48985377a7b60c649bb851704d159962c69664acd3182c18f56679c4e38f41998e04accb02240f55663880e303ab30c013023a336220fc00b083d597e30a8264acbb518440d565ba7920d3ab2cc4f70a8d33466688cd2acaf58b4b255655a7920d22b29c0312ab95946a4d80d1015a116a843c177210d308617680329823308420a8c10ac9f3fcc1138f3a9e17366c6fe82270456376c7858d7e81d303a4912564d99b246b2b25d04927a65592b20c63d0c625902b24c5bd0d162262b23c7432c8b424c8248403080a14649e95643864e37b2b20c48d18f62262ad4c79f037a4f240df80ef2b5158166fb86831bf53e5e05b821e9e3718141cf4eaf9d5e3c6c112822b1f2d4a2e9459604ac27103cb09563f870a0dfc2248d4eac7b2ccc2958b30ac33586418f563b96c6117c5ac5639966a2cbc22f8b2cac6f2e0c8948b28ac6b03143925491a92249a24f2d5c913c92fde60289df23422fdab19c5ab212a51fab04c4ad2c12121a1c6c93d071a2d2ab18c0e11601093669a824cac5f1034972cba925ca2cdab14d629169558b6212923aac572d1c20a8b4eac532d041d78b4cac4f23c4a085625884a5592b11c8a102313d8e7b18f2aa02b3eb440f9014ac4332fc2d5536ba6d60ab2b0fc6dd0da22ffab0ecf710d063db2b0dd4dd213558668808864ac2f4eb41bf5615861a0d840c6561397e2117c5f45611a0ea0212097c135025e05b2b07c11908b556d636b95b4ac1b1a3463351238d86448ab05ca57085902de05980b6ac13217c36655e98afe14725a9c6ed16a5500613f82750dda3efe30686509e47103c5434f1b9e363c8a510ca212bd13d0e7748f43044a3efa9c1d40124c531469c184d718a1539622894e4a3f3041c8d84b6996d247e2b03cf5b06ed58169bd82ac8e7f51cc39f56038aba157c6238860ac0311b42a955ff958203144df55fd8bea3e36a348c7a9eb715747c64c2998520de24aecf5b12b957ee51495f994a20ed452755f7944a28ec1da8a38abeb353c9b98c72abe718145da52cd95be44a455950c78aba157c7bb4ee38ab23b8a7add0c712be0ec45d349d39eb6274a29ac53509d24b32af8cad315be0ebc570414d829a4eac0f454cd8d1653325b6cc731ed52da65b48b6cabdf17942464a35946a28e2af6c72f285d57ae63982748e7f031439f54dd805e5372510c52f14422d82af4ca21143d455e8ab8c16a1cf0aec87355e7a83e303aaf2cc830d99578e30685aeabc313442658548978f10645d64ba591ba4582016c029005925764ae8ba507662f1aa66c6bb0d621942a27c3a50d861af42e6860493cb3e941c245bb8b66029402685590b75274ea668b6c913b513c1c2482789a62272388c711104d1c9639289c313a62792aefcbad12b20eec5d7499393b6103c4eb416782ce279c2978992abb718141d255d7947624541dd8a388adb00a42b655d5841609aa510c52d0a522882ae1c46d095a56e68808c4aab6f2ec4519852b175d56c684992bda952231282ec6d52339207e40f905d2579278e24e89e29a071bac681447f89c611fa4e6c40f139948e60b99238821f0edc08755a589de4c72453c3bb114d567e03c809eaa771b7ca9d485990b62162a5dc5c92975307e36b8c1ea11305d4844517f876645fa110c5c90441558e3379562ab2f110c1bd84cb06ee006426683dc9897069c62555958a321b3287ac22b21e9124e0bb849286bb0b541ae5239891e48e260dc179183545ae36b916a86230c4491d50fd85aa43f2a9dc52d2a754f4630b93d08b5f51642d75593a0ea4f22ac7d09d03725132ac3cbad17420ec44ac544fa89e0dfa8e2c8a12389)))) (q (q (ReplayFast.packedGroup 6 0x53d27f5d4ad1fd55b3e0f294f4ad9b009c2a256cb884e3462b64cd6901223892af6ce31012235b2a50d0e9010a07aaa21c6df058e55dc3c781492bd916260f1826a861b0c342c4839e9273528449c53f99ab2355c1158d74874341d49e483a0924f249caa893f8925f18148384927924e0eac497516392e60eac4b05009a2c6100a662c60f19893d3e0588eac90ef007c43b428b85160ab27a5c60b2885236680488d91e9e13947a556c78b8e100ab62c257051a1b32b61c88f07490ae615c8218ad830464b39510f8042223c88756bf970a14ac5c356bd82aa420a854d36921515aee373917485970b2c37b56b9813a5a6a550c60115415ade25a81532ac95ad6b3090d0a77f32bc9df4ddd845e2a6610782ac952b38341138ddc95272a645498a949187230c10d56b39bba0f7c70651d7a3ae2b8aa00c27f084e5002af2c4ad2bc95846b08834a9f1b3e342f943a187420e7c04394f0ad63332406a8207015e09aab33d3c904d540feb3396a5207e0cd4700503fad4a38aa6dac1c71b6935e60e38dc0973b363c0e38d7896fb2e745cc83af16f9307e60f86d30dba308a2c7c58f0d99223e041888e9fab3f5481f8b6ead5f2e346dd5047a08e36eab56c0bd082d5aae0f9827e93df15dc2ba89eead5307cc13a56a782ee2e2aab1d56304315a9619883371c1104ce211827e825b04cc096816c99930034664458f9896163a65bc4f3196e426aa31d46304f95a8e55993a115bd0a460b682911f2d5a86103826aad3f0fccb36569d93ba0ee44854c099812466a804c8d909e613a480455b9ab724342b4dc42708460c6aa0cca410eca2462533c5c322391f6e3ed941894cb299c53247e18c2a1f82b4ccae508be2b727a6cbd315160d7c7a6526ba4d6293a60bc6b3182d5a568498c0ea5bf14ac86444558226115247dc8fb04f9088696f8220ac27293c9d28a16982f1aec3618c169927584c6494221837e43cc1108c4a9ddb02e4776569187ae51a4b36568b805239aab42c6bb0d861b1c60b5683a4ae4124b324f4dacca41247a64c9396062fac58c8c9317e55396078861729ca498a408c8110ad159ce42f845aa87f169c6814a05a87e2814571560da7122852af3d25b12ce06329fed60d0d4119de669867729514b9628786a0a37b46f450c47098e1231d2938c559213e41640ea4f399b3a0c946cf4f0d815e31fa767c60b27f935c621383509a4b003c8894c419ada35c419a8d6286df0dbc7674af5a9ea28ca1ffc3ff0b224b7457a4a7b80262272384d36d18810ffe1ff95e70c6e22842d38d030e12108c20681f514f64b9490394b9055929ee0f883ff2bce18dc38484230a6e150c206853d03ea088c6248c6325ca22842d395e70de20dfc2af92711a4a5a421ffd5e70e1216447869309085e4f6c1ff8d9b1bf64cf453d8223241a3ce414e847b04363c2e06984bc94f75a0c97f43ffabce3c3421793db2612169c0fa87090de2481ca5c83ff14f60ab4b3982b91e1559ce21793db1a4a2b0264fc3f5193d2ade55b8922acd31824b344af38d1a3292384caf325ba1c22826c8a10afa15fc826559d825e12228aac17f22aa2cea0a0c6d5028155be5be895507622e62a9ac8a128161f1aa47c6eb1142340c63f503d87e6521a579d03d0a862bcca478c49207a29ec3758af30c86169c2c88dfb1b8a35846f585590052366c78592feaa370c9470d4ca39946204a53dc2230b2237ec6b08deb1b8a00a42ac8a7aa91f4f6c215536d8ab24bfa6a1c911123a350c48f503d9e1a10ccaf348038052200a7cdc559100534966f58c491be20c946cd8ded16f2143c6924985930a2cba692c6a104463c2a64ccc991a49204640882e68e1353d42c887089e7f058c9b647099bf235846f587091b653ce62f8959d1bf93c36191859115eb37ecb41903c94733cdc78e8f3b1e1a1e9c79c484990921064a9a4a3783e24f221b8c37106a1262e51c8a13131628dc230918091ef07c4868437191ee2bcc1b886f12106055c25885a70a8614dc29e965319be40ec1bd8dfb15ea59cc9444af58a6e14f445085912c823e6c1118a7ba5fe366a47bc371007f14dc57986f1114207c42d3908302a600fc868881b002a183463986e92512340c2e48237043d00fe57986f12106054c0f883710a86489401f968b14f500fe1b88af30de2420c0a9922502aa169c0fa81f10a8607dc6fa951b007e0e945b98a2915ea29fc4a58b290af655ba01fc6f1096211b479f908302ae169c29b853d0a86228401f968511ee59049444f3f8de2420c0ab815502a6169c29e85431142182c1d1948f10ba3d6c838955a86e32bcc37884b122860dc40698f3f09f200c417d96951bf55a466f591cd1b355a265f78df49e7f0dc457986f122863cfc069556f83523f4242ed15b031a2174ab752ff89de4bfc84d4fab9f5649921b8c3712d1e2bcc37885a72106055caf383712d225a34258837b1bf65a24b4bcd9b1bfa08ac6bf569584465a22b49ca4b082a294ab44cd611be25a246cd5691999a5a3e43a8df486e32bcc37884b12bce13e40d6908302a6450c2d388a1080a10241b8968f090e110c8a2568f8de2169c27c908302a6102425888a12d1d0dc68418157199a0dc2b47c37b22890dc61b89069001e31dab36c5c307ad579e2c895e69e7f16441118f3f2a3659b2b46cc7b07fd5a2ea8d8df4ad13) (q (ReplayFast.packedGroup 6 0x3a32663ccc71ed93996330845f22b12b5673283ad076e2b52aa4c15d02aa04e2a95c16304ce4312a43c7432cca5524a4341cf839e4a2a4f1c9e32a5509960428264a45744c4430965e95771bac32a42838d661aec36182829373042c915497fa6c225fa4cec9b915760aac4ce575785462b924dcc2a7054a0a7c4dc535580524d52baac87307b52c7e58f8c94aea725c48c0893ca87f18dca1f57519b364a6c6f540cf815a033a91fcdfd044e376a3dcc2350f71046608c83dca157009c96d4f3786464a6a78ec5592156427a29ac1c70a69335678e8f4519aa3cda21dc0af046a10ec91f574f931e03144fe574d846a0992b87c6bb0d66312cb87574b8d66095c10e574982f21b7c2968d2aae8f442c6858b6c9a4b34948344c17982e100a3dcc0af0332105c09887b8ae8b3cfc8918268ae675ccc2a656d58c9e3372ad9d6d52b655d0e13786e8ae83169cb61573f84ee498cb9ec84f195d0a0e3668ca5242a0a0ab9dc1f7175d30ee61d9464ae734f6c9e48c248d23003c17a468b8d221a2c2f38c670a8d5cde0f891acae6b05f40495733a26e0ffab98cc0f085a37d22b3c4ef0acd5a1e17982f509925a1a882c3f922095cbe27c83eaae5b134426592151d955cae5d78ba1176225648438a32a14300b485043f787ee05b2b94cf170d315c9e9bb9262a587009c9619392a3e74acc8f9931c825305140478128ae3b08ec09c40cd819a00ca950c4cd09924a82199c59906662042b5ed71d2d791f5620c87d4abdf0ee4ac248f5834e25440cb95ee82971b4c47a814b250d45f63fb814922f9052e0a4814302964932b8fc4252e3d5c9607184132ae9497e0bc841524bd471e20a817701c6471c8cd572381c6104c07f5721884643b2b8fc2710f3d5af6210830b15fa5af41d2558582ee107436d9171ab0a55da17fc07121160bfc38c516b8dba0ebc8b8916aae3b0c2c9fbc6b50d8610849fb571b8c5240da911d22306a15c66b1f837f21a61b325e3cbc716cd23e647c83a4ace33d6cb384fdf9fbe47347a05717a2c2515ab8ac1370709237645088dc805b5374016516fa2de4e228dfc605221d45de8df9177206d52063a888070bb64a742d88fca96df52047c64b658d9a095c650494796de251c1d98b64ae272dcc1d9894aae23054422c4315862a1022719ce33012235ba193c3271c2d5c3e12d81bea37b46f4503570d99b224ea50fca1f2252297ab85c4331c795c262968c22a77f4f249df4d298d6634a2b83d12304d55c1620e8bb09a3f2b144cf8aad1a3e2b0ab1ac1f72c695c0ea36918ca9bf0c742108320a8db144ca6f4e159c860cb470a5031a8da392a680d0311a023a9aa4cc60b1a5d3f06216949908650fde1fb8fc0849b1a64896824cad7f22dc6a78698aa97190ca9fc82724193da6277919328b93d9e7b385991ed1226644c868b188534066808f66a9fb219418f5017995e49f41904d019a02405a5dcc3af1771402e6de9506938f13bc7b741b185a606c24e2c31b0632002caa5416782ce26244e3852b13893f5e026822b13293ee679c8fbb1bfa37ac11383251f711356294862a899f135426785489ee754fca7e96be94af295c84e4f0791e63f5c7b982251e0d13c6278900aae033244b0956ff89f6051ab7ec1f70a995bee98e905927091e6e264879aab4319aca0e5383a70642729d4cdbf25d3356c7718db09eab3d54b1b4f2f83ca3cba55ccab922522b9a945d4ad081541ce81f92a72615377e7178da3044e3782622c03b25d2311254ad5a127522a546ef8227064e3902678ccf11e752dae0fb928a9377486c4dd907316d531166228c7d07be30e2a43c74303d65994a43528ba1d6274a7b8d28b1a990fa605c8057089e0fa27b7d6f91ede13ac7b856f989d213942718f729bbf377c6cf4e1b988e15326efcddf044e386ab7bc3b5140158f6510963c9b1f392c6c7822b1b555bd60e18ce2a807164ca0151ab8e5e46aab79c17902ee25023afc75f2a715bc628b8320addf16a47ad4b97927e250422f8944936726cc5cb56ed946e0d2a439d23b10e539761858f1a857339ac751822b1cb9087615c821ca70f2b4c9c38928819f04ac0674cbf8d8632bc13580ed197d20c68948830add724f49d28970add3002c00a96d6ad8f55c435d960e9c6302447185157a95a5b1c8ab56e7847a19142f756e58b0653c2b71c2a10ffd5b8662581c4812b05dc04a4b1f8cc62c7ab6fd2d7191659ca941c17d2506024aacac1bf2a264404aca56dd84fa0ffab6dc6cd0a3a217ab6ac0d525465b52b4cd6c10905488e24c834899d3488c674567d8d7a1162af1c6ed084e1962ac7c42725114b660f8834b27920ffa3f1c7e309d24b625ebcbd712ea0ecc60052e398d659f406852a5867e4a9286ac53d25c531a663490d49e733ce46d14d718a8635c29b0c26f2bc50f563589360822f045c1ea4c1f893a307a767c6ed1d9d2f6e3658bda836308a40d854458826511216dc4cd05b521be247886eab1305ccac451458d864512971c6eb25c5435630690d4a91b563c9ed53618d7a52327e3d69915bd1b169b086c51f8d5b6688796d7861e5b0a886c04d256644340e946c587761b120cec02703391ece00687b2adab02ac20556d39e7647347ec56d19e7e099ab42d4a907ae0f7465781e301695186269861128c152b63599684a44700a4911547ba8f6) (ReplayFast.packedGroup 6 0x2bce01d8af2a5ef00ecb364cfb807633ea978c03b2d19499e01d967aa42b00ecb0c51ff80765902889c03b22253e5e01d8f96a3cf00ecb30518b807658228b6c03b2c0d02de01d80b6825f00ec09750f38076580a863c03b218d3d6e01d8f5a96db00ec5b650e18076535234ac03b0d2934f601d8d3c93d300ec4f44f8f80763e3a7b5c03b1ed53df601d8f7c9eef00ec7bb50cf807643ca784c03b1e11336601d8cd8813b00ec04e4865807621921cbc03b072d329601d8ca4994300ec6504c77807631da079c03b01e5323e01d8c8e991300ec6444c8580763212640c03b190131fe01d8c7e8b8700ec2e14c7b807631ea63cc03b18f142c601d93689a5b00ec6964c6d807631b2633c03b18cd318e01d8c6298bf00ec62f45c58076171262cc03b18b102d601d80b4988f00ec623448d80761232621c03b188530fe01d8c3e8d9b00ec366416d807605b257fcd1b08262faa196c32d1be10fde01d83f6930b244450883ad14290ea657f83a913092bfe4c283b715fd2fe65fa8c03169a2f444ee48399072499c9a08bf89a970a5c506417588ca05d48f290df23cd33e688d8cd7807651a42e14117803248542f9811706f131f60bc91fe965700ec970808b191d2886b1e8a211421274e59589d298eb0b3c13f4c6f8076169ca474c5b8076433c34696e692af0ee41d5895698ab1bc46a5866b09ee439a628c6e92b3131260628aca916717544594c4581c61b8420794529873003c1099570986700ecafe492fac2a24ba616c58124ae59ba4eac4ed2161254601d94888e8b1a0c98e470989f2143c1a085488dff13e4834448f83ca46b21f6c77d29b2090a072d3890f1a20643c987890e7a1e2c36a8173055e123c4158661232a4684a5f94331096009416a804f214616c40539557101a41ac3e68763079201c491c83ed01ca200437c857b10fd1b063608bd507722dca360c3b30d811b2e59483ad16811b1e2c095411f0d1b061d68b848d730abc15a8a76857714bca4a42b783ea29da0b4c02709de47ca0b2c0310709027e2d880a72685018e0fb89dd13be263c29586d713620b0c3c788372b02275c0b289db013e18b403185f9134e03c40b48421137e5d240d3909882d3061c2599093139207bc23692bc813f061c4c781f713ba14ac36b82c30f1e20dcac089d70f16103420e9277096626fc35989c908da07bca60809f133644ac20390db0c2652a465789a682cb277c4c781f713ba14ac36b89b105861e3c41b958113ae106c1da83af02ca4e3c4df89d1139209fc4d3830b00fe530c52b4165883605ec24e81f713ba45ac3a2912913a226fc03f918b13920a9c1af883882bf05dc8b6957482af47dc1a5403b8d721b2c97b90e1007630e462d86ff02ae30b463a815f06f631540b4830082bf00ec0b28cde82af4c0c6248c390b22055c37f815f02721ae481d86c10d960aec36382b713aa33e411187088dff0594b29803a8d930b5402786fe82d330cc1158c49061231f20b2c03b0d961ae40b2834125ed0596365803b0d7205941a292f682cb25440b286c702d210241a786c925e1254635c803b02ae420c1a286cb25ed071e1bd8c5080773114637803b12a230e40e38cd6988b311462482bb1a1b08ec67e4ce58ab22042622c03b057600b462289d521c24c0c2c88d0d1f363392622cc4512a2069c1ff92f0988b0aec15b8cfd04fa08bc30d8c44a5974b2cb26565d8a225972bb0c19709b2160ca3094d2aebf08d49f7575d884a0d3abadc6eb235d5d2e2e08c60ae1b52b4a7f56f39a9a0e02651c1251c892996327859783ea09fa272c4e50b2e188c651856a945f299451756d789060e02b18c0e32c6124360bb817b12195b4627693548f530b4c3d456b184b243cab42d3c9235a0d2ab2bd75b1b455056a0a8766a1b7438c3bc90daab874f7c0e655558aee0782a53c6d72aa94486137922498a3565c834800d001e3142353c4ef2135137611b9120835f13bc3f78751100e1d4c11585b1035e330200dc01b09b90b6e26b82da8bef1a9c2fb49b98cca26e2a4ec6c72e191846308949c802f005cae142918d820a42991d323294d4a9627c92a49a971b9c6a54c0b8d865d2a309c03d18150c563098314805b0b84016564982f65bca1eac6c107a95826b04848893cb22744f25627893a589a5edc51317b5590627b9640ac6b0aecb425459a8b25b429fec8532d61327e64f911299f71a4c9fe481189da204226ec01319f50b6e26e82da90df1b4c43755c380165b5a493c323124d0a462e48290aa83143caa0551f884a595aa53d64922054b2623b95c2a3f70b64ab6517d831a0d948e247418fe2438c3fe82b50e82078406d91faa06309bc3cf4d4b8cd6529a4b2cac5157e33b41d8896497c745f45cd4b7da06238ba52fcda32592367a196cdf9065a37b2523cbe316f917ae52385eb03ee297a523c1f7076a291a5f3d63519d92f8e6a58be7076a2f8a65ac1792a3e32d285bc09b216e22aa4e5c45d0702272abadc02b1b0d5d6613981f8addf2cbc1dd8b30ac430cdc6fc4bcd8dde07e259fcb8117122ca491c89be967b2cf436f86d517992cf659e86d1167d558e3789620a68f13a43dd906b0eaa20349a3852d214542eeb779602a0f713a42cc907b0d55230e244848306f642ec46187e92ac5456621195649edb160462f47e38a061f8a774cee9004a))) (q (ReplayFast.packedGroup 6 0x268c546919b0f1e20dc36f81790a56560454394212476295c9c18a8b081a45ac9d094bd150a23cc8cc8a908723018c45282bf03ee07bc4d18a8d23361e3c41b86df07222a3c13f852b2b024f6c543439180c622940fb81ef151a466c3c987bf0ff21b7c0bc93ff15162a842559181081a103c22e8a872a4e32bcb1693d121262a1417e94a90aea0e441a9918c954307bc9ff8a8b00c629ac0fb8a8d114a0ebc54294c118ae32ec5438c451335018e45282bf03ee07bc4d18a8d23361e3c41b86df00c62a2c4288aa1151e14acac0862d2b962a1c2fc8a6f155a29fc21094210f3e4f249604aad83de22940fb89a3151a466c0318a8b030e1e4440e953b21d62a12550c1ef00c62a2c42888a503ee268c546919b0f1e1cbc0bc93ff14fe5d2407f8c7d034e036c8908a6e90a307bc20688511a922a3a428c851081a22940f78415150e0d5c93b8a910d662a0caa6846d2982266c544840707822232428c40d078d018e45281f703de2a348cd87930f7e1fe43ea8a7f150653040318851081a103c5439565027e0bf45428575075e0e448c0835308ba0e02428c1ef114a0a9c5489423054a266a031c1ef114a0afc0fb8a8d23361e4c3fc82a715222a3c42893a1054a018a4ffcc3d16350d561aa89da934707bc4f849518aea2902479c1f7150655aca7c47d780420f4476143f182f2038cb9184130e561cbc3eb878f2ae60fc2465cc491391232665d8a84914b07cc0f78a76901f555487291888ebf49645fe4645921627441d889da8bc7191411e953f0b4e11bea9f82df8dca254205ec2df0a95007666686e708ee007405e83730dce1a8416fc68d18cd02f6153801d017a228423b86e705be401c831800d001e11bc76792ed199a0a0c4528f5b096e054406c8379105a2bca237c01d05be191c66643bd89de464c0d042df803a02f431788a108ee1b9c25884b70506054c2f98c7b05be477c21783810016102c396937085bf11dc00e86e7017a12c425b815308f6473ca16947305be228424e867b08420a0c13f85f30b8210342e78267077a2b8c550931715650ef619f83230be6170463d80d31f0233c47a185990ad6205440787c90dfa0ef41c38b6f2d9e166423792fd1dc90b7e00e85cf017a228423d8477285a1b9c33d8591298e0b7c25882a7278a13648038421067e034c81d85c12ec253d42f18f8119e23d0c271856b1d8233522f1cae313ea497c4ff42df803a1b9c23b91df001a0e0425b8151017a2284a639539275a15fc2be85e305be47ec3174669934635621b9c3450961007615391cf114211dca1686e70d320dcca5d8669003a401c3af84b104f2108445e95e513f9007633484770dce1a641b994bb003a581a45eceb11bd2089c45e466988f6034a28ec80d20ca4e146e2437386e611dc37380bd11423b2c288942d225a12c425b81532af90dce23b86e7017a473c4508ecb1a6a44b434c942d2a720dcc258833f157e14721b9c4770dce1a64a9c942d08f619b405e91cf11423b2c27f865d1a6a22dc00e867b28e6034c8318ac1165226fc4648b0d170a232c00780c518fe364c1b98bc11db623cc2d996f902d5007605e91cf114211dca1686e706460074831800f0d3234d476586690cda31fc55695392416054c93e8abf837207e2556c51123a632bcb2f8153096a193c21749a3824a36a2333cd91194635ca143c105050d0c5e19186c122c5007623b86e70d3252ec4d1801d096241f425e401d934633f423b86e7017a473c4508ecb0a1e1a643338669225a22dca168317064615341c08f27003a0de218bc8a125121c3418b49a388ee1b9c34c8669225a02f48e7847b285a19eca9c8aad157e268c13c8651062f103418b49a391423c6457189a319de2b1c72b8e7b1d1a3a3c015852926d92b1e5638ffb024a3baa4d1c99d120a57bc4d14ac799de465c2ac8e4e957f0c8c05e8146955b11dc3738699297611ec7854317956624a45709275153d02f627d82a709f202f4b0182eb155a0c5a4ecd0bf050e04144ec4aad88ee1b9c34c95391a6a1384264942d239e07e40eb8aad2542184c55f83a5096204cca434abf897a249c7784aada39e50b423b86e70d3254e40fc81d70cf65994a0c8d5b1b7e5bec6d8431789f613e417586e708ee5ca434c95391ee637e205ec2a72c0611dc37384fb0d3219b469a912d116e0bc417584f90992473c450847b285a12c425b83812a7251cc0a8815302aa0c5c05e81fb06e72ca45c0837316190c5e2178f1703f207ac9509606817b2ab41d29341062e02f48874aad9a9e004c00c831d18ee102a492c925157e2ab48368ac6ac0f12f4560560388f60a9c069541994a2285ca0c8a28abfb094ca5d55e595c62b6c570903512514d0e9a1842c807700ecb58428380760a0aa13c03b284d3db601d8f6ca63300ec98c50bb807642ea692c03b1a49441601d9104ab3b00ecb5c559580765c62345c03b0d15305e01d8c16a9fb00ecba354e5807659c25b2c03b16c9536601d94fc96df00ec5b74f8d80763e32a6ac03b2d21226601d88989e5f00ec79754b780765b12a47c03b296d386e01d8e1aa5c700ec971548980765b6aa34c03b2b2942a601d90a8a71f00ecb5a4a678076299a2c7c03b0b1d4da601d95e4a68700eca72534180765a7a981c03b2b3904b601d812c993f00ec64f4f0d80763c3242ec03b10b9) (q (ReplayFast.packedGroup 6 0x4f9a3eac4f718f60632394c12511651c6e2878e7106091c2e19f91de8da721940c646c998ce152a32dc1250fde08ac763462bad7a2ea21fbc44707ed176e2e18a67224a0fd422286cc89ab108c37688b085231aec148826680b316dc02c4491a82a20ba237cff71f423a2c4058fdc878b0a840fc43c3a1da450c37881f8872701340278dca864f13dc321854686375b9c3498c5a856f11bc2f8426d9e0a093c8bc82f4849f3c1417795168223052c18c8c79022244020c4d04303120cd419341899bfe0cbc704414b813a0c6a07bc935126225dc4b88465280d019e031892103122a2c03383b704da29fa033c18915160adc53f84191c4e0adc031806714fe0624545892102962a4407b8a7708320e447948a8d16761a740bb88810e520e4c53780e1272a1cac39887790e3a093c8458a850b023db432d885714e653140fe8a6a872709c46f8439182ee1fd43fb872f0e3a03fc0a49204856f0624545806701ee29dc031892102ee0adc2068425150e0e4425291ab0fe90e461c982a113350ade1c8899b03122a2c15b80f714ee018c490817700ce0f0c25487f50e5e37c4139827114d629bc062810087870e444cd8189151603dc53b839388ca0a8c548439181ee0a8453b42b780ce220436e86d3151a043c548418981ee29dc0c4839100ce0adc031892102ee01c453f94452e422a1a1c8cbbd00cd0ade033806312420eb45de8a7e831303dc53b818900ce1bbc0318921150a2ef453f8a83285a351c5489083231e2a24211899b150e5c9439587310fbe1c7440e94bf23420f144f882b707720e4215bc063124221fc902809700da01740fa86c929e62a3207bc063124205dc03382bf05821e3c3c9872f0e3e1e2407b82b714fe5c9454384230726422c5428a8300ce108c47e8ccd1a8e266c1d18a9115120f04a5f439380c624841dc83ad15062a1466684d515210ade07b8063124205dc16087930f12019c213849113360adc3ee83a3150611b41e09007151252fc54842b780ce03dc031892102ee0b043c688190f261cf43c582af150e0adc1c9845d2ac10e4e07184911336019c21387890e7a186c43f888300c624841c9805b00ba2a0c8038a910fba1b542368a89020e4654a5f8661286648e492480c10786212c8dc85da8923019c4568a828727019c21380631242433468c899a856f2a1c071849100ce109c031892102ee34643ee899b08ba04a43858107151211b454140f7951603dc3158a8681ef03dc535806312422a2c2508a7f02ee019c440860b084a0adc8c08393150a315c1858163215a2a3438d8a910dc62164a7186cd0a3e50da38dc45f1506530c54443938dc2018c8ce8920856f019c031892107760ec45468a850b024e42136c06700c624841dd83b1151a577454240f780c6248454584a114fe05dc16087930f7e1cf43c7877704da29cc15b80f705562a4207bc0631242128453f80670c562a1c212860b02ee0b043c987bf0f1e1cbc3318a8301ee46ec64a8a8d0b9e49ba07bc063124205dc22e845f15120e4c06d8981017e03da315c0e3081e50121c9d25b00ce018c4908881084a259cab28c5727620bf4542838306a60e4a15bca7304460afc0338063124222044cd8c45018a3b54abd8a871512117430582ad0cd61b8cab686cd0b9e177c2f2882d246a13645428a6f151a34fc17e962c84db2a2c031892102ee0b043c9873d0f1e1cbc14d899b053a237c548410f8a86559c9eb40e586860d1461683fe80cf043c15b810f0b22019c5478063124205f436d826d15161bc4163878f0f261cbc38f93a7150e5af42108a852b82450c038845d1336024c5418ccd08da2a440728a8884db231c54786db00c624840be810f00ce40dc9d0971b225250144bc879307622a1c22e8149017e1c7c54280930616049485695491335043e546810f1516018c49088c71e521fdc40e87f5106e0eec54789f10a56529c3548c36821f2a3c03380631242043c54296bd150e40d44f8410f80c62484547908713e1019e5478a7f083a018c4908067150a01c41d6810f240a1c6c39787d90eb620dca59941b14de2a1c4f8852f01fa07340e5862b0456069c1368a6a857705f415d439183ea2a32087c067151e29dc36d806312422a140388a7f075a55da033ca8f14fe10741c889f114fe2a3c54580631242043c17e806714de14bc0bf86d90866210c91d8a8687230e4454682b707222a342c082bf10a21f545484851951e018c490817d00a21e2c3be878f0eb61bc4440847b0b5627c4ad3851f292a072ca5185f90d4617fc0d38a6f0cb62a1c6578c5514e607ec4ec47d59506135653b8a8d240e351c4cd8a8917a2118c072439194fe018c49085910a9a2a3c29483b91c55018e0fb88a5134607bc546817923361b7c3c787930e5e1d6c41b87f900c629ac1c88a7f0a5a1f54b9181cd15162a1c4288cb312f22a3c11584d4872307bc0318a6b114a07dc54686df072229bc07088f327fe2a2c45c93a528a60ebc464899a917307bc1c88a6f11e64ffc54588a5057e018c13a81f7151a103c54388b9150a0ebc6f848f3914a07dc0f789a3151a466c3c78837151e14acae588c710a22a2a1c8c06303de229415f8391151e09fc479439183de0e449e488a503ee2a348cd87930ff21b7c0bc93ff154258b45458f23095523ce0f783912792018c53588a503ee) (ReplayFast.packedGroup 6 0x34a462e803110ce0a9498c4c5d808246b40f88c4b11ca0c8c2b781d708de316e6cd8c55a39a3e647f090f71d0d312e02085110ade070c12e80f1048a11bc62584f1189a315488e849a98ab144402081c301e215bc6fa8323254e590a626ca8b267a3cd2625c511008246b40f881e5015615bc0cb84f9006259ac0c6802105ba15841b491508937126c79a8f3d1e4a44bc173449ba13647343a58fb709363f6a611d23f1b3511be2888041038609748d682230ade079415b846f11790ade288819723fe0ada237c2230a224b848d681f12b32034c309812b2296214c664820700620aac0f680bf08de10341c28b37167a25e2237c22325c21444acc80d30c2604ac8a588531992081c2b780f117ba00c411180d3023e11bc0b28f46825704ac098816c8a2f145c7174c1fa202319a603c6db0daa308a5efc1f70e112e6e057823124a50fde0658138862f4aec18f832305ea093c17984cb099a0c5c61595390b0256f462f4317801a0c8c4e98375062e003c1ee95392c9e51f45cd84af07ed2e6eb8891e0952f37dc6b08125139123fe5ef8d07152d196e12988448737498c94f436d8d9a0a3463f431f86da0c7c71b833f05dd0db619f83f32d0d0c7e19f8b9b05de0bcc26482f500160c7c1f98f5906da0cfc5cd82ef257623fc1c382f309920bd4005831f07e640741fc93b7001a54f481d8e99180e404ca3c839b0cb64da460f465b9d32196c80c4c1f8d2a4c0a603c7630f762d9c3aa93470fde3bf232dcef51eb2196c80e4bfda8ba47ac83d4b9b867e0bd400582f309920c7c1f984cd2a7a40ec95d82ef06da36940078e350b3235ac6c490f526da373a255cc1f09552dbe11a939e95d70ecc5ec4a35946a28fa4adc28d26b51dce3b9895a85670acc15782b115d509b61368f05049e0bd41799597088e003c266943c967705fc85b4b0d80de026c8b391ee95ab39e473e4ac786fe27222eec5dd213d2afe27792c2955b18f45464aa1876a505a128c1a9105e1aa41284a918b6600bc8534a8f802a087a546c6311eb61f52545c029005e356228bd51b1c19099684e83210a2e0992544c2fb2e892a1e27c83fe81d3169c4508d030b5232840748c6e85ff038c0bb82fe950705bc3c787930e5e1c7c626814e94ff10bc8764a778c02351407081a927e529be30b909893e31d0c61648a9a0e2021c45449d990ae322217fc3ad05fd25969a5938c8a131424a8e48b9810a01143eb41e989a616f40f481c481b3115c06c8b9110bd228e32783fe85131fc43fb877d0e3a4a3c1444061811a0e4c0304871879a16fca0f4335866a36d236cce0b066a392235ccd6906563592356c323242517ce164822f2ba5137ead494f489b30e940b18408896f2284a2894ff06c61146a28840702c6309a21cc8a1221d0fd626b915687cf38bc3418e2c87cb327c8898c771a460fd4228431b95aa259216fc2df0be1086e00584f92b8d045e871877d248a555205bc3bb02fe1b6420d8e3b1736451c356814902864932059ca6f0b8208dc14e821f0166005405b821b022e06641f286c329de09a41a8920d072e0c6a1f2c5c1046e0a7410f8019016e086c42790930d2e3b7c349868d033231cc5b2972d22a60e0cb474117816e170411b93ef0d2e1a4c3468199096e0aac2f28a8318e615c426c860509be17cc43880d92126503c14e82a3043e045c00790630d72019c1c18ba1166e2d9c4e48bab2b362ea45d78077075605cc807900d20220f941f386df087121c605d884f2eaa5c0c1ee45f38d2e1a3425b85f3016e1a4ca4285e5150631cc2e081990c0a0a7415181170702274c98345f3896e1794349868d150631cc2e0819909be136445144b7846e29fc25b85f3118e095c05b96888be712dc11b85c10be629bc05b85c1046e4fbc34b86930d1a13dc1ed80d9053a170410f8019002a2764a6c818907062d9a25bc0b7046e424c14e884e816f1a5c34980b722ea27c421985c1016e1a4c34b917513e212dc0cc8a830d1a10ac30b88c709be181407881f7046e191c912972710e2312c05d88b907b927c62e082371f8602dc349869722ea07dc54185c1046e066414e821f1dbe003c00c801513e2055c0f78a76950b53d4ba84a778d2e1a4c216972d0c2e503446349f18d2e1a4c3468c73105a27c4799838120a922e6869918c896f179421940b7846e02dc32382a304fd02de2e08237053a087c25b80b705560a8c0c58a6f0d2e29dc00c8edf0d2606645428427084222e4906972d29ea51ec1bb9610950b33ec96e8b6691730c8cba844b78d2605542e08237053a087c0598a8327de1a3425b86c3117209a225bc6930d2e055425b8a830d1a31cc93688c6950708dc53fc29d256929de53786970709045e11b86970d26170410f8edf022d29ce2e082370be529be11b86970b82066427d829d043e086c76f800f003217cc82a89f1070129ae306839694cf312c86849f18d261a34639882d2be9045e00c83792bea132c08b49d98b8206649c0937309f618124d1c40d2d29266e45084d892cf415400792ec9103075c44084de8e8331743a0494f98ba500a490cc5d180d23ce62e894e91933174916414f98ba053a357cc5d0d5d201662e88049003317440048c78d261a3436648b983d2499a452cffd1e82089c7de48839fda3fec2cc8ff890ff3c5c5b6485197064d645c4484384a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21fe48f8a4905fe296a43cc01d29711f0e4e48bab17651c0e2e782428787173c368851f0786253a329d3e51a91187e09c8d2a89bb069c0f5445380da55da1e1c5f90ca10c5e4e480d30ca5083e1079134843b19743434139834e599206cc0d91be103d60f895a881b3087406c81f70b02561a06cc21d03ee561c06c92bb002203d410e843320ee22844b48f87215a0ba40ae815502c6071c18b8d7f02722a5a18bc0310162223a10ec0d9257607dc18b86f12c9e16ac2bf821d05ea289400590d129e9087606c81f504390bbe0189318843b1084b1740d981ea004410e84f901b21bc48419143258a054c4e48df51afe337c37f88751892003c91d93f7190250ac15385ec843b41dc07a801101b21bc484181531bea102443a40f583ee004418f81ad03ea07c46fa821d1afe0bbc51e8915142633cc157817d0db60b1cade83c301ea28c424989c885df00440d68a3729e9087600881ad1bf2453418f8df5043a18946fe421d802206b451b94f514790366008838f1be9004600882a708a6087400882ef054e14ec1a283412ac21bb4a9796cb114205440a99159258a13e437f8487001e217c26e86c322c24bb406c8ba489bb310c63986cd0c0e50aa177c011043a0bbc21395612bc61bb4767952f2d96195c8858d0b1aa22ddc3e1848711422154692815120aa116c005836b19d50bbe00882ef16ee114e15284890c4e37da177c21d063e37c400882ef29ea007c22984fb20aa1784005800f227e187ca6081ef037a3c0426e86e88c3f257492b861e88a7087418f82ef003e53d46f8886d1e2e1f1c229895d2dd2495c5e68b6c88a721b43e38df1063e2ed4a7c42ef9be2004410e887905de21b43e395d7176a541a177c4fb0bc244fcaeb95f32a0d03662688f5b2ce5004610e8df10e060bbc18f8425084e114c2db895f176a525c65d86c30d6a21b427d905512ce0034008916d105a122406c44539be2087417784272bbe08741778427084a1c0c83b86eb2bba1f1ca9c9553209a41544b38cd7001a58cc2298bc51bed0bbe43f87030cae453410e834f1a161f1c1778df113a637d4a7a80452c8a53f43768f4693a7575c68c90b91afd21fe381821d069e342c3e38df10a6253d46fd8a3b0b3237e2381c4f922a22b2c6cd8d7f044a5a5c6ed80b32e95194e6248d7e85df35046938966843b337c6a2870310da194ca9e831f081a0bcc17782f5099a002c0078b67043a1bbc3759307052b35944e9421d9e2e21b420695af18e6446c10e937910fe53d44fc829524a9194e17a800f05e6133466f87030dda194c306886d2a7a0874a158aca843b088c10e84bc9a8b337c6a24d65976a3f526a2c7030cad34a627984ef20512cc659883b716b9348e1639187180d2eae2318baa93eb1a343498f6b1e5e299a4f5c9f522ee27aa67dc53929551f562d387d4805f33ec01780271d2533eeb458f4898df4dec20f8ec28e370d0438d4a8b95164cf46ce488f911e008463790708e03034c1558700977f35fc5df802b1ccd33c627d85c1133533bea6e8e69004a3aca66bd0551a821c0c006842728fe359a66ad2131e96346a651c2251182376a650cd6107fe37ac2c88a371be237b41928dc5005233946fd4c95a35a53c42d54c7da9520e8a638d28d18df015c0b64c5f884a09fa18ec31d084a0c8262ec60d10652e9e5c684311be9257e0fb94f892af335c1ee4947928e255c5d383ad12bd31562378748989b003c63b4c4b886637d2423c6d5108e460a546c105248127a69e495130749055e1a7834b02ae41542f885bf003a543a4e5d12328b123d60fa827691d30d8478d48c1846e209e2e080b30be91b3e28783f306864aa418c8015223613342e3930911d23222350c643068a337c35092d7003a10ca339c02f18e1197e428894b17062ca48dd8b848bf7295c44493da8ba3034caff8d7e8b1710ccb40449b81a64ab46bf446f8bf6197c2e886cf10024e6215bc85f25ed0986020959904ba03c4130849b056e209c23780410ade147c8d681d700c6090c570892915b656d4571449b80825cda130c0412e6e11bc02080db04c2126c5708ac10b1603c456d8413235a075c0f680631566057c494458b8082566224dc2b7104e01042b7824304ba5662130c2b7104e01042b785110386098412e958f0486144402081c301e246b40eb846f01b6018c56d8adf1e222b8436e9044891f13e42c542b7893613dc020856f02a614440cb87ab091e46b40e186430c7a18c43ea8c43056e123454681f10ce65cbca9780f1054a272c79f911905da3d1c7fa449b8082126c078959889370104acc8041091e098427b804102c6054c2888197093623044f4449b89ee010424d88c18c7a1eaa24dc2610a22065c3ea8f5b0936008c79f449b89ee0974122846f008215bc8d681d703e20fac1918c5509363d142768f34904f144402081c304c246b40f2846f0ade054c0cb81f1104e13dcb2c863d188623d41f5885f151a0c8c79f80310c864c8c12083831fbe47c446048278a2201048d681f103860974078824503ae11bc2b78c4b20fa13c46268827223a126c19193dd1b3637f46b08dfb21ee3e647c890cb1f3d209e28880410386097413080f1048a46b40f2846f0ade058c0a98197099a209c4728649064627a424d4c4b808214448d681f102a6058c2b781c304ba098462588270caa) (ReplayFast.packedGroup 6 0x1a7e46886db0daa2ec45d98a2708460e5ca66449181c2560c0d4869d0d3e1242465c0b707fa2cdc314817916ce07dc0c38baf23360eac3c78ba10e5e03fc06d85b721611a2605b8b6703e207bc6154629975a2f1c48a93a487fb07cc4ac81ed00ce02dc5b381f5175e28cc0bb955f0da20a8c5d940b7946618ac5d6817b07fa18a44ac81f503da2ebcaef80670dba02dc5c5906f17622becb8f8ba88c5307cc1fec62b175a28cc3448223166e0ff40fb8063095232ec314827f062d18a665d94c11392315c6228ba889532ebc5d690370f261efc5d094f925de470c9d28afb05fa103491d89ce87fb1a243158bad166e40dc3c9871f02f6088c4ac84a908ba28b43148baf2bbe0ff44fc8ba3139e02fc465898118ad18a63158bad02f628cc3448b37206e1e4c38f8a2d044618a4aee8067176209fcb8d8a77062e2ea457d873385365ce2315ca330d12088c3158b3702f21ccc4ac8b15175e35445d8827f00a20c5c3c7878d08f64874235883710322ecc22e840d222d354615788d1084e5774b659561021e2e844e4845d17664e24249814323612c560bc919b0f261c7ca578ba12d7a2ea481a80e3176232d4b6589c88e6718ac59b8733146518ae31581f312b118ae0fa862a8d132b2c14f8acb0d12354425482a7162912a659b8179175a40dc3c9871f145a1fe437084a92252577caee838e9aa31a2456582a7166e354458a91fc9aa307dc5d694f9162a44a4206813f139d2c5615286268d1328cc59b868912b21cce0fb93ff03de018c5d78bb12b6e1b7c8cd878f0f1620dc86d958115f62ea4a1080f10c2e4f2484c4689966e05e456588d1011a1a240fc8a6f17621ccc3c9805094df1bc421385432a6a16ac13794348e672cdc519808d0d1207e43998b151742019c0bc8bb100a24e9c3c58ba921c650c4683958d02a6069c5378afa962b05e4aee96bd17624e9c5d44689946605e456581f1175e466c3c787930f161e343ad873d0e3e2064a578ba12d7a495c3448ba905fa1f6c5d84689884e0a9c37695612d9611744e4861b0dbe0abc5d98299162a45bcaac913b0d1203241e181cc8c53075c0318b3702f22eb481b87930e3e28b4aee956b176218a45d4462b977a02345d78a3317625cac81a862a945b25645d09587211516562ca867d0d5d0f9e1f38e28944f108c3ee4913944e244c1d98a2c9a8b06f401e89e89a4f52348494d258dde30c2119c2332635347614c848a8c3345148918618967701c42ba8b3a9a17030c42595568fb705e43ed805098a309846284cf38c0e1732345c4f72a961a2c66b4cefa79230b208cc46d096102d60b680b502312bd627794f685eb07bc95d82f305ea132400590d115e933ae17682db2761335e32192d7064d31766078df4977304ac4264ba3966e2ec49d08bac973f22f48eb4a67815e494a524c17b094e437cabd492f925e576a50fd38520b24c024d1cf61239a4002419d1e714cd209e21391f08c2b4e249f691a0864307dc528845d0dba0ed41d783210c2a28a40f994c1104e103409f8a40904f520c25387fd0f2a290462b82a72d560b1c24d4615986a07cc990432188ba120c1908a29148217661af8ba286431b740f99483186a129c3fa87fd0fb21e542ec835f06411766524960d13190c860f9895d292e076417e86c30d7a16dca60845b07b609ac8c391bc86230cfc17595e903190c3eb848b9e842f09f46fa4199a98207bc10b8199118a09ac3599277181e36ec43d834f03de066446294c124fa44540aa81f3042e2f241a882eb125e18520ccd4c103e6085c5e4832104fe0d4417682eb069e06641058615061e46fa10bd4c106a20bac190826f0c1a09ac10b88271f7d085ea60860d04d60d44176832104de4ff46678d4905d60d3c37183110bb2085c419807f125d0c4635a86b121260c4469d94a88bb35304667835105da1764a3586b52db21b8c190860d04de4ff481d8d4903e607dc04682ad05024ea461a926b149e287c5dc8e9a906707ec68e821303e607dc04682ad113620cc81d8c352822416c90793a92336589c3c5877d217e2fca30ac1f329820d44176832104fe185493b81870d66575420b461583e607bc0fb8615118a303c419cdbb2e0118560f9908d06410dbe298834e86430d441a781f70a6253d4190836f29824894131826914a60664359861524ee13ec17595071fd50dbe1a7853129ea5304a8a922519010c860f7879f069e14c426884d706de20cc005800f0642530488d9515244a268c6fa436f89a20dba419c34f0a6253d462e88330d6649dc640d5111be931261568dfb1b8a0a0477147e190c21f8261cd1232d41301e0f193c8979b00647a7486d90da1f1a5e2cfeb14a50536a4e814c975722b406940b78a5602da17fc41305fd10e62c084388f531b5c96f403b82b600ea0c8c1910f51274e35d89d28037003400d42db8c1e0b6a016c02d19dd2e9636f8c0696ef006461c462f89f618ba00bc015002d2a5e78896a2882b10548d54a5b914245f251ec1931e3928ee20f92e28e7f047c39f4a31907648aa509c2e121410cce27383328f6b1ed4b6f49f982f2510a0a6c14d24cd274e3599104825305c409449698dc65ca24b3c32320e5226644c920c92bf01c45ea495d86be0e824a7cff31fb24f7c79d4915922a07dc5b383b5175d24565b383b712b1223e0a981631f2d)) (q (ReplayFast.packedGroup 6 0x24c14f8b4c879f10ac6fa42058542050e0a18b4c83a355ac0334143812603fe03b808281fb034c9e08d7e81970b246bf407783e62d340658c03239e2fec370807717ea0a9c15589dd27820a7423089fe8197032c2068b4d0daa01dc5fa8179011a0b1c3c9878d0e7a1e2440c80fd13ba55345a680cb011a01dc5fa86d502f20b1c3c9873d0f121e3440c80fd13ba0a94570878b21c61e54206866100c60ad44778bfb2822117c6be84192a6e212c2e98b85027e2f542bd81430d5d03f633086d502f2041c231861517a21cc46858126819701dc5fa8661169a1b5433d8179011a0b1c3c9878d0f12206406582a513ba2fe423186150e62342c07d40cb969a1b540bc82c70f1a20643c5877d0f261cf403b8bf515c222bc4ee8979017e0a6c58d9243217e1f4c58281fb230635f422e8bfb22ea154c4c086b32a6501de07f89dd169a110460186d5079e2b8407e817900c60ad40eb88eb11de34c49c4960108da351c8ba87930f1630045ea86b30d621ad43be857b00ee232c23792d101c2038c06e8b0517da0a640658b1b170a4a048f1866311e607ec10281d1119217f465787711c364f242638e1926c6271a220c3cf054e2b821e7c0fd01fe27745a683cf1806473c5fd86e1281103f620680fd08da0f1a1e7c67b01fe2774062822301a635fc698960104fd03fe5a6889b05560a9405f8c0316f61e3c39783cf17f603fc65d8bd4879f11d444d91750d624dec0b292a28287425c6838507147903fe9ce9211170a032c5f640fd97f6504420c8b85019707cc5a6814306ca0d9c45094c1079e032c20380ff070a2fec67586e1081a03f21e7c47508e611b42218d31081a0f4c9dd414380c617645ea80770af6075c0f98b4d14a216dc1c0944108ba11d42368d3117f610349dd8143206256ec0d48b04828707cc57089dd18062d348d88143196903fe45080cb080e0f3c07f440788420f1a1e7c8a1019602a45ea81f3079e0a9c69843cf969a27740b78063081a0f1c5fd93bb0dc203fc5a682c71bee1e2c13790e314a24bcc58240ff81a64f046c640cb830651ac44d925b2b3e058c03d838519d6032c43382eb067e4a2a07ecb4d13ba119460182a728122b82054c30b06be1c1a049c08312e605f415f809317f6128481b87930e3e101c468940512e6024c250817d17f640dc3c9871f080e0afc4864093857e024c4ee869d079e234c38e87912711024e4b9817d08f6300c36a82c70f1e1e4c397871f2a9a103407f8149012625cc1e789dd01fa02a45ea40fd82fa11ec60186d5058e1e3c3979165170a5b2c0418c012a9a4e9c2108bec815305f44ee847b18061b54163878b0efa1e4c3c4878f0e5e020c4ee847b18060614477829b08f2351c58d8b2109660e045fa840d06a6042c22091b324fe548407e80a901be009445943cf92e605f415f808311a61b549c487930f1a1e2440c83cf17aa351c5fa861508c6198445f8730879f4e24157849301b603840718b0517da185c1e7469d92e605f434e871d0f220b0234ec973111a047c15f97350292020c34e8ccd081a5482446cbfb09421b84941814900de01c4a028067111a2f52469c973169a020c601817d055e21e45fd84a1206e1e4c38f840711a6023c541890d81c62fb4ab581f891a74e94468c1f9111b55aca08440792e62f54362908a879f22848b28b850842101c1e0888d17ea11b41e78381070a0d949d8469d969a2fe4b9a8d4712bd1a6e037809281cf04140b980e103fa039c163869b0d3a474454648cb820a0a6458d489f8d361a942d144a197f612845c2405980f201623fdc23d118e0ab23f1ccf5292117dea5b85f68fab08c478647318c2a52fc21b882a8db73a9c73687e31ce91a7e0c781951e551a267518f7b1cd5193632682ca8c530c8c2178bef1c251246502974f1b250886129822082671f042f98132859f0b3c0c54413993e11349a64411a0563d947d98ea487fb4e6c1da952287e316a43ea42bb82de2432003c76f18a616cc003874883bf239437188a10d1e319c0c684f908ee1b8c45b837f03be16344a48df083bf41e4b418379001a004c00c96f482bf368c717822b1bbe4e7c6c3413981a63b9c6bf40a386d6121a041c0b716ce23441fe8b370c52020c206970508261bb45d4860b01461a248418d4902a605544ac81f922b20eb451b8ba12b7a16046138cdf07fe42ec29e885c81470ff459b8a3302f202dc5b380a300ce018c0f88959175e1b7c658974902722e82051c0b716ce020cb82840d07fa2cdc519817911a20aec5d781f712b201bc3cb91cb0ff62ecc9e58afa8107028c04183fd166e07c40f78baf12b21b7c0af81492aed028e04180b707fa2cdc0bc8b6700ce028cb9181df17510aee296889e83bf020c05b83fd166e18a40ef81f719662ebc5d895b71811077e04180b707fa2cdc3148b6712b2561471384231761028e398872f0e3a1e3c3cb919b2e762562041c0b707fa2cdc519862916ce1a2403388cb12b207e41d686f1174216042488afb01462ea420883f117620bf46398f27215a0e7c0418c82814728cc05b8b6707fa2cdc3448067119625642488afb03f20eb45d085810c521bc4037817911a6185c366869f058e25e4941878f0f160094397875b21c655d405180df0db62ec429782bb296a073435487ef277a077a36dc0f1144e108c1e984452579) (q (ReplayFast.packedGroup 6 0x2f40a086e50b2219ec364854b0cda1a3c28781fd10f20e1410182a71be249e44508323250a13bc2b588170eaa08a460b8ba68453219c427903b117a426a101c32303fa21e421941fd86460504b99832319bd02f637284f7017a074e45088571885074611d827e82eb12bc16741418282020a0b2c23b179505062d3814111424384372832309f21b2433586bb035a21e4aae800f18ee10cc2f1840317de57b20a1d0af213505061918879070a169c45090e10d2e05040a191410a1e4f3454580cb2b4e0634270847d0dca164433d81f503e20a742b588170eaa1a3c153909b04ee2d949e884bd109a4a9a0a1c5a71142438421483f90d2905062d388a121c20c8c985842903ea0a74153973e82130b648bd4101a7ea1a5207bc26104cd032e26984d7099a3c2498440c7aada197423d82a7053a19ec0bc8093012a461c3c5877d01a6186c06580c71b5e40e46ac86691b5a365c27591f2819736346c98d9103f2075c6ab8a1f1af5031e0638e4d1c8e37646ba812502d1031e064822b13420a1c555409988ee020a032c06505560262032c065054a0262032c0650132020c09b806519924b8404a8b4b17fe25c44508093017e52943c7872f018e32ac1dc8b8302ca00840558c5717d6038ca1740c7817e27e2032cadf012a2d2c4b880cb16322ffca52878b0efa1e4c38f809902fa024c041810100ca1f4c1148bf324fe11d40a2809b18ca32aa032c101018e52943c688190f161df43c9871f0f1e1d6c331811f0dbe05f48ec86870ac611744c080f724fe0a1485f810908d21f943f690650e2e074c032869a81ef07ec0fe822501ed0406a52878d10321e2c3be878f0eee1d6c39786630dbe05f46bf810123b21a1c11692351b2611740fd8b030c6a26041358a4f034e27e42cc8d2a8203050408080db285d0506925927e820307ec0fe822701ef2c0c306826b149e069c0e44099812622844b880951696032c58c89db23121e3c3c9809915be020c39e872f0dbe55ec062845d12f227e4a17840d19560ee406d80e307020e145c18beb06c60d8467540c3905a231a04cc9db01962c6404a8b4b012625c48c4878b0efa0a9c5ff928103f61e4c39e80830cc61e3440c817d01321174241913b220e03dc05f8702813302545a5897101962c644ed809323121e2c3be82a717fe478c3c980832502198c111878d10321efc38f86df02fa2284061810102ea050c2e785e9286605043438bf30aca158c42f809906be074404b83b9061a197a0e8c1252b7e207c87b8eb68133024c36f82af12e2238c473809882eb090478b82dd20fa0e12080c101012625c404a8b4b01962c6415380c313b646243c5877d17fe478c94081fb0f26020c331878d10321efc36f817d055e238c47388a10286173ca19814117e615942b1817501331b145e98575013201c47118801009a16d41ca41758bc217a41af860508b250742b08ca502b60c547bf40c393b646243c5877d17fe020c94082230f1a2064082817d0c3609bc07b8b0317e620e4ac482032866030c5ca8da8828746241f6878a820302545a5897101962c644ed809323120a9c3c9873d02fa02fc89d883913b625c404a8b4b0126462404192370f1e1cbc05f841f020205949b0410182fa040458140f78f16438c3c9871f0f1e1dec1378a4f1606038412894af1e99032e14c809516962b7c07b80cb01c6024c36f897105861e3c397942f018a0a6c4ed40cb81962fac0a184252a4d050e049809516961b7c4b886c5233a2f4a07bcb0301c202545a58adf053632d44ed40d78c2a2ffa065cb83012602545a586df12e205f4527957f1962019c5e99665034e5d2204ac29f01ee032c1508093012a035c0a189d71326038c9308f288287032c15082bb01ee025406b809301a6050c0628adb081e3ca41dd904b0885050e04983bb0dba35fc13889cd1602292cb53844281af034c06b40958542034c07b80cb012a035e4ed8adf018a35fc0628271149e2c0c0708142812b03dc06582a105760a5c04983bb0dba034c06b89ab054627840ba89bf24e610649d987f50fe21fdc4d387ad0efa1c741388c25213a0bf40fd833b067249fc291814502124d5404a417581260eec36e81d10e3e20842398b3b219205d2239c4250dde147c23941d18136422c037817583a2274206bc0930c161bbc06b817504e2330c612909d081a10949bb81fb1e521fc43be84a1020a0a1c32e86a50d9a1634033806f0e8105d604980d702e912861518b1c82eb5d5c0628cfd1afd035e1dd86dd0c3611948f287f50fe21fcc3fe872f0efa437440c84a101ae04143318cf722761e1c0ba92811096441c4488a9f0186030494e8921104a01b42ea40d795562bbc06280d6894347943f8877d04e2330c84e840d03f64a04a128aaa81ef032c15082bb012625c448586dd094225dc232829f1dce24a4263896d052e24d407b8a4904e2103466144c788ca1b742078a49052e24d2250c2a1054e12841388138894333f409c4473912e2d5c67e40cb81961bbc220d18f0105032e14f80cb08822ef44df444181965a74049898f0a5a43b46f8864f1c55032e0498441019611cc3688ee702ee03144fe8bbd1582557c221447393c203145724463881a34e20a1d42f0e56438c3bc82510885024e102809302864f04065c0d30195110e0f68066888350b4041409381fe) (ReplayFast.packedGroup 6 0x595c71781a503ab08946f041a5801237346b493c9034a1d4c3a787150eba075405282b8834b453c0d29024857300247158e2d034a1d2c026823d0012063c7158e0f05a6140468987050b7200d471289f51a8106ae9e49657045613cc0d58df105921fbc3a587530ea21d3c3b78715100e1d740ea8ccb048a206c0de81bf0016005426484d304fa186c6608e2520c65d7488d41d59f9e3e4c741967f25b616441b941ab803637c20c0c5a70b520db200dc2c9045e3232003ce012cae483c6f880091c5a35546c3801b030236dc6e68da31c5e5b246b48ef10ab20134694909b035206ac3a5800720ca07546f041819c02361c00d800f1be238b490784f90012595c00f8223119e0ae47178c0b07aa08ac6318f0f2daa1c241ca8e271ea249e41f68181109e3d6200dc01b241e00241f88e2f0456368a1f6c3ed1e3d0fc66f8920f0c9e389c30d8e2d0012595c6e68da31c5e35a42ac804d1a52426c06481af0e963784712906503ab08bc39381d487db0a049d18ee306e7023466d401b9c0237c490784f900360e5217bd4b70559006e90785a91be20b2427c801f11c209fc14c822f0be60a9c00d854b068a389c17b912320d20dec1b98c0e85ef13e42a58345059209fc2f9909902a612e4607401b89f2143429c927d183e5a8417b816300350e561648cdb0a8e530413e850d21310dd63e38cf1267d0d8e1da898884370d04384821b2cd22aea10cccd31a2a0862193c2352ba10c565bc96b2861b1224241837f21de0d9442a959485bf034c24842d9896212cc359949e85773464069409583e60252148cf5b06fd0a166248d6084ef369c71f95091ad9097e6bb8d571b0a0c046c8400986120022128c5a728ad08a60f89654843f135c1b08e5c84074a2c21641fd82ba05548a48456832b15d40ca41df80e215d486c91a88283190c27b81410c86169c2d492f1054e0b7a0dbcf9b1b2d065636b85a282830c9ca2b850d118e335a084c80b1b8900260418df100120424b7f8d7f028206546fb8d61024a1a846fa849f036e484caa689be836f1f745c141958212002407b41418212002407b83810012042407b8df71be213dc3508df5093e0cac6f6850f035a4c1431e86310fba22847ad83f100c904260048109070900261918dfb0012143c1a08deb06fe35840a0867b05ca1e743ae84ed1b365d446e291cd003e275484f822303ae16442f7946d15590506172879d0eba13b498e8dc4801305046f583451bea37c40048ded064613dc4608ddb036e35fc12088671be612540ca8db2836f13dc4608ddb001237dc6f682d3014a06dc6d98039017e35845df87291b8906de0a08deb001237c40cac261068a37d427b8195036e206c0eb81f124ae018c89895610d8906de0db879f28c21ba4607801d0bd9065628881c321a231440f88a30801305046f582ed1bda0b4c6fd83231be213dc1bd8def1ac2013c1c486b70ec636cc3dd81970a2209844608ddb032a077c6bf8025014a002401a89cb0385077e27b88c122064c8c09b82410c7a1ba435e884d1ed50506170838506920b84650868a821337ac6f8810909ee366c8e682232e66354c31e8c7b1131042619883251bea4b946f640f79be2358427c80f72dfe37ec66f8d7f06f6366c6f78ca3060103de27c8df11ac2337c1bd8dfb1bde051c6cd96970601031e04890628023031c07b91ad0026002c9e482a3054e065c13f86e30a7a193c2a081f9021234d493b845d00223354b1b4109818e0a9c151827f0c9e03dc8d684f90a7a07e42a086e3007a5c3c9e48695290a018c00883a5070a28a42548b2881ef0a9c06382a3099a132c0cb80f7112a09fa07bc0c701ee07bc0f881e527ca386c008866b018e1534371825b0d2a0a8c27c82ab09620e147ea89ba81ef0a9c06382a304e9031e15390b309f21384288867b1afe03dc0a081c3005a079406388bd04be1a546cd822b1ffe3a447d38ffd024a47ca063c0f703ae031c1918108828303dc06382a7036e0a7400a8219117a0c8c0eb810989f2316a07bcd7f018e14fc26682a3054e0a7427c93c9235a206c00a803d043e03dc45e86c303f22ed44a793972be1031e27c8ca109f2031c080c3850105031e153854d02021b8c347810903de031a084d0491fde31ca063c45d018e0a9c2a681010546132c00892571292077c90d40c7854e153408082a3055607bc063810922965a5a084c2a700222b02063c0c70935040626686e3235a206c76c8015053a087a022c60d1035004619180112e5e0c8c008854d0dc60aac080874320924f2420080451fde22243058b6d0cda0a8c34a8a2703de0a9c078854d031605b41488eed27ca0f4a080c141002a0c8c008930b054e153431b93e511ca0a74080821f2cba07bc92b832300224c2c9f2810882830c8c008930b054e4f9447291ad24ae0a7408081ef0213249c6f841018a2e3ce47dc822b258e35fa008c2a70646004428881090b4e07d437281f12792050489b84f925ce4c2cad3881b235a03b400a801319de0a74155851f18fe07f4571827f04ce17e4896810106ea2b1c557816f292907f69858bcb1f71050600881f1103622845354109914204248bd857d03a5040623b8100819746b467780bd802658fa008c8a10646169c0658141017a07f429e853710ae1c3476b83ff0ac20dec00841fd82822a1c19195a70b4e)))) (q (q (ReplayFast.packedGroup 6 0x71c17d800b001a24ec0de94f126d20e6a145c3952cae0c8c0468e0101a20b9c3d1871705163b7475c428b83de0e54700832325360a2c9e48d87241e329c1cec0091c5d0a2e7008323239a088c94d8349081a0a2a1cac39d04460e540688e01064602348e68e6b0ada3c7a1cec39501a200bc70081ef03e653042db832303ee0e74b4282e70f461c5c1de8df1241e09fc5e5864b0c720d241f680af06da51b40308d68877b0c8c94d8da2873b31b4426439585c2000a183c2e1200613b4273800920490a2e00382e103e607bca60828b27920d2c1a480090a2246b43098bb917964a5a145cdf1241e2f2c7134283a7b608bc65742799ad238b46e6804d19cd0926a8a95ad030e16dca60903f2b3a42a49b18132848305b4095828b04d507a62698511211d076e06983551afd073e35494a681f7122407d41099bf637ac0848d60838b2a2c6f588cd1ac106ae5818bd325e6293a0cfcc151821055e61a96252a2103ee3138dbc81ab14a42968a5281a313c40048d04819f2d4c3068009251102863488cf880830d0c210956280073804003800300825bfc06780a12ca6076a067c14709920284018861301a2532420f80d318d6033a068c03102620a9464740cf92fe070a050c23b01a6051c92984c90c263162020ce01000e000c06a804101420d3c28d823b0c264eac0d540a181aa055c11d80d326a62e6c4338e2f1bbe028471283e72d9a35a2050cf611eba1a0c05040419c02000c003824901aa033c0f4823504460104152829f05320a9c06880fb1fda38bc6d18d29033e1d3c3ae8d291f3a1d147f840fb98d602fc22e837b091212b4b1989c9167a03ec59b40d1806203440558c6b083e526c19f8197048209e417589cb039e120c25792c9038a30fa0e7c46d2d82583c2688f17039e10b213cc19720d2122424384c9095e34b4b6381c583c60712120c3811fda4df43e141e981aa033c19f81e910ce034c92992e101563164120842d08f628147f94241a4c6102c35986bb03c65b820f4ca67019e109c018914b10ce065c78b8c6f2ada3eec7e38fec819f065c01884fb0482230414182790c7e034c92980cf19924bac09882ab015655c40f485f484f3090427d81970506453419f80312cf20074ad942499c02001c00180411be90356020907d1c4d0106020861b081a00c406a8241220617c48fb92a30fce331460740d581aa010430d840d1fd613e489881f12b525a4a0d2c4f9226d05ae27c854a8083010406ac031047610340cb935101aa05ac62c8c07081a2f3461a40418082294a0b5c13717b90106206819700825bfc004834f22160904433914d0062034cae6870124a631bc664838118b20e741bc4041881a00c432b916105ba1444aae83412a3e05ac020803d034704ac20f416b96da1bb461a4003800e38040018db702d610340d281a30476076a123c37b0105068e6d181a3048e18944338d691c4a38b4013945d0b620f7c3a88de1100e06cc2eb8e28848f05ac71741db8cae2f120d9c23500621afa0d1c1a5204a05ac8138f5f09e602fc7d78e9f0ab2009ca2e874b0ea61d3c83287150eba4ac49c2930103b6427c85583bd2566415c0b8873b227506762718f6082d7090443384fb0062103406995cd0e02214c6648bdd2e1a30d2001ce01000e000c6f88e27034a38bc0abc2c9047600c4b7f8ce10c8e1c2c0ab40039c02001c6f8823b10ce173c0d2803117361a7c9a980d301aa31640018f631ebe3c3c7ac8f611ede3d7428182d70d0605ac78f40a185562b92001c03101aa02840698867017e000c7c590251f9e3a84113802703464ccc30d8623048a091c13c8ecd10522b7a001c4f300620354050811f10ce0c1c7c2901b1a663f2c74c90190b66089c013945d0d060674999874b27d23afc7b491f309ca000c12487570b26155435781b30eda43ea183c03101aa02846648867072a0c1c7bc8e731f12089c0138ebc860f16c416b830720423a74281945d0e96344c7d643079ad21a0c2d8802728ba3da42a2874b0ea23afc11387a50f9a201c7e683cb0bae0e1c1ce8529060e3f121cac11f0b9e0e0422a8395157e1a2474e843715b90e567e4822715950b6611a8a66834b069411d8df0834713cca4081a28437086c0d641a5834a41f46fa84f9034a41f48a5851f006200241ca88a103e207b4b32870914a25c5c16c8ce3015e2f347dd916913f64ca45004395801241f48a5851f00620e540fb81f30f720f1c5288fbb13d628021cac8672296034c00483c5053616442d485a71e1a3fc47f48ff31fda3eec68b42d9819e0b642588bdd0fce10ec358848a834b0e5431c9060800f38040d2800687db09d4a60826a86e718e416493a3072e0ab20d2cdf1034a0dcc830863904760e5601893fd19f90dce0d28df10ade144411d861303550ae62e38c6284b3526c20f9698834b37c411d8cfd1be2483c12c8df1241e069411d82c9034e00c4067827f26a204dc09582ab1c5201a430984c90a2a1f1c66d942722a22e441c08bab1c5e0d4c03180930ed6587c8d285a0834b37c4907823b03c6069412c81ab8256034a0d2cd0d1be1001e6f88da3000e38040d28d87241e07940eb8dcd1c5a483c0d58e2f09f63bc411182251bc2094c53994bb1ef906ae11590f71ad1069600381d70012361c717822b1de1001e70080071b0e368c6f8801b0356) (ReplayFast.packedGroup 6 0xa9c2e8401187d6002400841818dd207ec91281811e0217420c0c1a7007a520c0fb809300720714a6d8b2f135a2cd45838b2712ba1b740c08a57165a1fc44249348838b069c0fb803d01261b7c16387930f161fe43be81fd0302071458889a9154e5ce46228b0e83fb07dc01c8b991626291c85f8b7112ba2e4a0e2c1f7007a024c01c8181162226a453883af2112203c585840d00d223e20c0c77d0cc64a0408b8998807b07f40f78181030e16dc9658531072a0714196803d0966433c21787330ba107f60e281f703de06040c385b7259614c41968093007a4e5c30984d10992530486791ed054a08d46bf88831ac204944df41c5807a06049cb861309a21324a60818703de16dc86791ed00f25454298942107b607f41bc8381010500f60c093970c26061c0f785b7219e00f49658531038a5a141a780830a32065c0c382ed25922ddc20b41c583024e5c30984c903de061c2db92cb0a620e54104879b065a0bd404682f30ba2236408f81c485eb11e42e8420983024e5c30984d1099253040c381ef0b6e433c8f6851900f200f41ca82090b5e08d401982f52b525a2217ad2c905e90e560c081870dda07bc9cb94c10b6e00f430990cf259644cc26484d1118247b20c0c181007207dc04981f30932228450b9397072a01a41d58a851452020c00e82eb05da2954274847909ce263a274d3ff14a607dc049919b0f161b7c03182b50aee220c2038a4b0bfe497c33f880089cf007452a8a8908da282452680e1247112660c0849903ee024c01c9515272e0e5403c83ab145228cc9ff834510c2227224cc181030e07dca978df5010621ec2a688612d265454a60959f19d622721cad515148106061ca93ff030e50e40c080f729e906060fb94f5072a4ffcaf08180872b07dca7a839510c233740c0d515272e01e40c04395a9ea07dc0c3952f0a9a37ec19181f306ae0f1c6fa808d072a54549cb807b244612646b08dc5009a21d4aa6837b1472009c4ca82231891139643e8c04872b49dc35981872a5e136ca7a81f70a9a37ec2758323011a53046b08dc5081215b40d68dea85630ac41ca44dba9ea00246fe44d59be637ac6fe8d9b184619ca250c4a109a9080e27d8c8b2622080a263c22f2bf90116022965c85a30b4489382e489632f8c9d744a983e256c2250c0091d9d105620a878e87f30d7cb3e81d8873b03146bf432f865e35fa1cbc3f92de10cbe01c81f717cd0c7697c907e85cf158c62a423f8a6249720d7c1590709067657f84191a35060644e808280bf0d4c586402f94c237d2002cda3030200246b4802f004e34a400393930ea61c5402f819d024a4acc7d8822b0009017e6b4802f000e06040048d2927261d3c3ae805f0b22408c84f8fac833b000cb2b800700be164477b8eb91df23afc6c9405f9b46063c0ce845d030207dc2c88d69001200bc0138d291c02001c00181a11df2364c3a587530e9e419438a875d21463bcc0e38ef505ae16c476881f50ab201349c292b10e92159c340805f142e15e4aa38fd10f16141c479405f922230f402f419d9c5a067481c8d690b2206bc700800706f6368c35585570ab23ea20d7c591035d067681c85911c5a067400381af805e3e6c78f419d9b4606040048d690b2200bc3558e010aae4aec7178e1d1c4e071c0d78e24830338ac6d18d69005e001c0ce93930e9e1d7471685910941057e1978e12805f35a401381f10b220b840178181241e38b49e48f0502bd060601782e10b2235a471686ab25361564a70402f873a00bc9ef8d86805f37c40178d6909ea16447178e2d047e0e5c6e6402f9be200bc830415f902215646e6402f8b9e0b8401784fd20ee54e40f887c70dd6554c328857f0b02266c0c093c902be483c79b41818b9e1f1c2be857f05c213f47828181289a377c8e6418185c2173c83b95531e0a13f43e3899b0dd654e40f88cf31086483c94d415f863a40f4005924f19e500be170815f0a8600ba0afcb790b9e37c417383232612088c6ef815f015e095c0c042e789ea35a4013859105ce1e743ae8e2d0943427c6e6419d89d206721cbc02923b617721b9d3851e3d0c662a1975a805f07c4700802f10360ffc164827504462de46d1402f8a7a1bac29b800920062284306802f0c9e09c413785a7072e318c9d1885f27a20dcc08f8d1906321b1c677855f0e1a3dd42e193d523a6058ca2743199c0222846b4831926161284764804919d112861bf8b68805f00bc2c88ff11c023e6c6e64495834e0772248c46d0701121e0d694f488fb30b42a6447399922caa197ce0f065e38aa234ca4f14820ec448c445792ee2e241d68bd888ab25acab7439fab260e7a21dc8ad157910de484893712aa18544a64429a03e4c4a200c7950b290fc684d83e789e62bd21e5d2571a89037e7a98f210f4e3c52006c019001a338a06ec0dd01be1c121cac105029d00ee0cb82c903f2006c01d85b72d590ade2d48c630a7e0ada145c695025e120a13cc35306fd00e613c8007011a35a401c8da3299e373201cc279000e07dc5288d690516000c6c381ef03e638040468e2b2e5e002438484f9260a407c6db8e2f1c1e13fc5da803913de368c01284f309b639dc9f593e92a62388c50a4279811a09e2145c3951b0e368c14582e1000e0e54b2b808d1c5a35a4a2e87530e2a41fc4208e1d1c520dec51943bd86f6)) (q (ReplayFast.packedGroup 6 0x5404a8a81f7277e04cc039c073012504ce0f0939700f240eca8a80830702386452f86a706f21d4c21a87eb03c22df470c81e1030e50e424e81f71ee6119c7214075850a04cc9ff8075000208bc13e8249095a0a649cb807900f616dca6095012a2a08ec0c381f708da308411f95b9108a060441d901706960dec17588a118710a16315813284934e5c03d94c12a0254549ff81f724ee23143599223050a09aa099c20900e65454a808133000207840c3952f04fe09f411793bf118a18a2099d39700f616dca809515041200e403983ab030e00042569353264e020c2368133034e433c12995b9097a0a64558974913f504ce104803900e600040f095150b6e4c9c206808304920b9c70c859b08da4d4c81d84ad2a020eac22e81f7026610bca6a82f3045e0ab41408317131a2854a3389fa862f023497442f396fa545c2d8861b14be40ec25e8b9485cf061c00089c52b5a56744e992c08493078400082491e090a16b35965a847f12b421094d4841307dc04941e1800207dc32996fc80eb09fc000407380e601d45c441c5a6a200020b3c8ad08f251ac0e8954880e7020c03a807303e64e5c0348167196658044568b7f01c62cfa0b3c073010654540f78a7d272e00040f981f704fa09fc2a682a526a20a6411781c50506231430992c903c2059c2ce8ea920663c0c09289ac82cf07dc333816683c301cc000808303e609fc13e8299045e07bc0e288c505064e5c30992c9047a07dc2a680390b3258742b28083000201cc0f9827f04fa0a6411781ef038a231414193970c264b241c0835309fe10340d382a526a240ec11180692a2a29f424e8039011a063c353874b0ea61f241df81e1116a2ccc53a82b505cd07862b282af23361e4c3c587bf21c60e640f082d305ce2a020e2c001010607cc039827f044607dc2a68039011a10bc5f783c71ece38fc8e68599200a0dec680407580e6473c041407380e600e40fb94e880e72e0c0f98b29197626fc0398075038a2b02100c1f706be0764214837e838b40dc3c9873d0f1e1cbc46f4075a06e1e4c39e85b700ea0714564829d154d071676a8b891702045e8cc808280eb32ec2db811700ea2b2208bc105000240dc3c5877d0f261e240f98275048a32ec2db8117157a46645618d1f08c2199421e90bf081e1dca08bccbb0b6e01d681b87930e7a04140f980392492117448a849f07f23d52039c1ef197601fc000822304760a64153903b038a186c13789e904122e2481b878b21c608fc434886b133226244d289a90aee06a48618663022e07740398075040222cc9868e50847f40dc3c688190f161df4871878f0ef61b740468465047e29c45068aed0aee06a486190c103ba051435192031dc655a211fc08d29ae45bc331955923c6212c94e871125b508260f98b28838b00041538299045e07bc0f98cbb290616dc4708209164a0714102823f12ba26b453a8b35165a2ccc58382b50aee21bc2ff8036847f2e24894845d07f22702104c40d118a2e32102c1f7000215342f984312d5d07f64398b9e8303567c610802081fb00e40fb80fd2a0503deb7b89f6807b00e40fb88b706be291a017c3631321000601e803903ee07cc0008323005e1534b108c4a805f00bc0f98001007a00e40fb80f70a621c24a7a95f881fb17ac01c40f7805e020c0f98001064600f401c81f7065a13e426788e5001257cc6fe80f72c0a0e0452382ab054e1b8cb5f87b3065d00be041838503ee07cc000832300723a042a6861b001223940178deb1b3637f419293df1bda35fc9558cb909a900be01c95191be900061048001007a00e40fb8317197653e2000c20901fa023400080d320760a12000c02f0412060417582ed05e607bc2db94c101fa07dc08f818318da51ac14d80010a6243448d690cf09a2134c8f692c7261e07f41024001a98200f401c81f7011a3584000870f0e2e1c5483288170ea60e5400f8dc529ea37ec26d8559270a0d041a280092e2e13ac2b48df5047e4894b129629233623c43c590e303550e566cd945d1bf5076e206849b2252076a179c20901fa32ec069903b19760234142423f83ee1bdc430885d181d08261118dfb1ac23714046804d132a366a0fec03903fa37ec01c808d0b323a347f18ee919fd07f67f285991fcd06060fe8d60827f228449740fd855600bc0c082a7093604fc371820901fa22c4004889684130aac0698d7f2e9e04fc371803d03b61034894845d070a0e041a289690c663d6ca4594f50a2a2bca07ec1f701fa00e401e81db1bea30d400f88f10dc601fc10485df0bca24ba104c6570caa1504303892e827f00f4b9882ab03ee03f401e81db047e103409f8208847f0aac0f780d300ce07dc07e803d03b653046fa912908ba0e141c082eb067e0a74b9c823f19361cb43178d34847f00e41d781f7047e0bcc3498f8c85e744b4a3a88bc847f2b8c4fd908515390826a94803883030aac1538316805f07dc01e8039005e32eca74402f83de00f40c08ba7086607dc2a6803d09be00ba0e2ca1114564e6c8944181830214c40fb8a2929ea358438481fc830300f40c081c483fb02340688dc50ada37aa0e2c19d079d06060c081ef298200f4046860b0816174411182a710a207146b08dfb1b8a37dc0268d21132a28e20e2c03d037a06fc0058df70992418c7d2418190ee07bca60823f0302) (q (ReplayFast.packedGroup 6 0x3cb208bc03b24d6391411f8a3e80a700dc212800100f60b240f78011007604cc02984c905d63bec08b4133806e0004a60807b045e5d0c1648011007607dc326840d053207bca348839090636f494940538002530403d822f006e5d0c0f780532a2610d4164840d047640ec1118011011a020c61080a11ab636c496d804d0ab21c5c4ca81dd102e36bc17d93011b79028601d929280a700ec000803711420cfc31d801103ee19345da9489006e0004a60807b045e5d0c1648011007607dc20681ef290600e40d381bd037e002c264906900ee018cb14961f05821e4c3c587f921c606ac68384a717b211944e8403780760284099836f0076000403d80a103c204cc164827d04b6069c0cb801103ee0b2c11d903b290608bc01c840d067e0e6c21681ef006e11740e3848909060164a4b8c21086a11141e880210b1e00d42a881dd1ae6081412682c10f16438c47f85991cde398c74a8e971cfe3a140c7838900a602941ae424da92e00e4109c1f72c51081601c81f7225258a20eec39300c21c3c38b906b102e0d6c7108223007202344ca92bf1ead00de008803b03ee000416580a100f60b2413e825b03c204cc19f839b085a07bc01b808303ee02a41c08365089a163a01bc00100f60b2413e80a103c200ec0998323053207bc21683e1067e0e6c20681a7002207dc16588392b72005463b89570ae20e1c0318001047640ec01d82c9290600e40468d6f006e0b04894878b077e438c3e5848503b900de00082c9002200ec8278b4b169226c401b8b0882670004164827d086604ca0f0c53100e904ce0998531247504ce0398b8d1f050286000807b059209f41178011298200ec01c81f70be609ac36180a100e608145c6843101fa2944afb903f2b8a076406a837b07fa40aa050c00100f60b24117803b014223ec1a740a1800201ec2f982c904fa004401d80a1067e06648238a348143000403d82c9045e00ec47d835080f7000400885b729820b2467e82ad04fe333c10781ef014201d427e93c921e201ec3028f7701ff0d4481f807280f7004400082c9055a0a0403d81ef00ea4f24099803b007207dca8381e1070902860088001059233f403d82ad050200ec01c81f7038a028400d80ff0266084ca8380fd067e0662109c00100220b24156828104fe33f403d81c50142006c09980ff007653040c0833f18ae066451a4133862e36fa07fc00119fa0b2400882ad04fe07140508213003601ec2db820f0502530466780ff176a57cc989813300e6386418b818180e600ec01c81f72bf104ce01d800118be0bac08bc0fb146903fe14080110076000401c81f7022e03fc1a78c5f081a4fc441c8dbd14a2293cba793e126cd045ea6094930502004401d848906f601640108c2101ff01cc07e83171c3102860088001059216dc245827f00761af467e94c10c1a09ac2988bb501fe0a1203dc00126a240ea008d4c1007600040f78133054e33f4050811700f600440c080d32075004609994c103de01ecab6866b1a6a183466786e3053a00e40fb885b17be00445da829504d60e0463f80191a9d01ee30680b32cce01ea0c0c117014204cc00082a719fa1834a608ccf0dc600ec01c81f71a6a55b4697866b01a6060419f8bb5050a03fc00d824d05d6240480540ff807207dc76d8f070b3203fa142c03903ee57c20c0c2a7000204cc67e860d01a6028469a94c1007600e40fb818104d612f42988bb519d9060600080a11a6a04cc371829d054e31fc007801b0076045c33d803903ee418c27095fb030e36fa08bc101014304cc00082a719fa1834a608ccf0c360a740f7867b0b6e00ec0fb86970d2a06043278285022e0bcc05082e685e70a148a584f91ae636442858dad1c9a07dc11587ef196e1d4c2d687150c0a434c030428580024d4c81d4117854e06040008cfd022e0a14173c29d03de0004099864f27a21834a6081f711ca01cc0088967151e09aa142c29d054e000467e81ef02660604327860d0d2a16dca60803b03ee0286b2a80a10691045e1538697050a19ec046914b022e355c8fa8d7a822f19ec0f7829d02660a9c0008cfd0d2e060430682850d1e16dc17381171aba15646ba91930fdd045e22e86e30cf607dc04691f5063a372ca72837b1392045c0628acd13722aa2173c08d1ab247d46cb428589de09262758dae83031a5c000867b26a640ec0418181003608fc6df89c7030d08fe01d803903c30c845274187811a36c48fa8d5a83031a5c0998001054e33f43068d2f26a6103422e81f3007607dc0c084bd157106060f982a708ba1a5c099800119fa1834697840d26a606040c394c104d607dc041837b074200ec01c85991db657c20c3c03b1b224ab48948354830304cc00082a719fa183434a829d03de16dca60803b03ee01d49e480a1a8da09ac1bf884f090101ee00083090c8e23141a78073033a384a01dd5012a2a00ec8e783570dce07dc03d92bb063e04cc9ff8cb300e60284127407b80760d5c000807b00ea193c099c001054e5aaa03dd39700f6545401d96bb06ae537c1cb85130d2901d6782834b00e500ee0f9803a80e707dc039403b830e540403a943922ea1acca60800111c242649cb861309a25aac117822326c601a40e281f70266101c07f8001034e07dc04180631842555401d876721c60f043ec878b23362d1c1f78b4e8267) (ReplayFast.packedGroup 6 0xec039800103e600440c18053197651ac2db807d00b2018401b827505364f440ce814b1c25018600882ab000207cc0fb864b0c725cbc80f9653006e5784366889b05363dd41f64059802251ac03c8cbb000207dcae4963f06fe03fc2ae8e1a80a700d4008818316d600e201dd213086601cc00881f7197651ac03e854d1c264f246dd80fc806b000401b96ab0106004465d81832b3e00040fb80352b920dfc86390f301fd00d6008946b00d200040298271006a069c104803b23361e2c871955500c500ee00880391976084a01ac08305da004401a803b00a6000419f864f05d600e401b946b197607dc01e903b261e32440088323023e00e40468d5b1b7e36c41c989c70bba16646c788d701be3682029c001006e5aa201ec60d27f900ee04182ed0002004401c803728d601f42db8cbb030607dc15582c9053633f430693d100764b2c1f693fd03f6414444d845d00ee58a48cd803d0f162c645f98bff0efa042c93f403d807207dcb13912880770044a35807d069e4f240cc4037854a004201ac01128d601f465d800103ee0c2415586470c8203fc175823d186500be65d8010803f050cad24011803e07cc01a81f7006e00bc008803d1076018427c823f0709004601d801f03e607dc00894c10072541c03f85a5146900f6000803d04de00d431c864b005e07bc008803b03ee014c02c837f070a5394224848280b3007c0f980350022530401d8bdf02ae0282029c02f006e007c2db94c100fe1694029823f07f1014e00f81f3007a0a6415981ef0076520c0fb8a510022014c5118a19143628748b489ed140e180c2bb886e80a700ec00f801124d607cc01e82990566520c0fb8a5105821b7c3c987f900b2014c53140598076007c0f99483186a129a029c2c10f2a07dc52886df0072282c7e98a59163e47743018594805f00f414c8037000208ec81d803b003e07cca41803503ee29441848011007202342a680732bee00bc07e83b50756080450e8a631fa6283c52e926b0dbe535c8ee95790c2900f6000803503ee007c52881f30612004401d803904fe0ab4327803d00e657dc01780fd01ee0ed41008a1d14c6297493591f8807b16dc0008035003e07cc107827f298209d4667803b007207dc02c8671112a311c2c2855d06fe541a00fc01f006f00040fb80352daa193c9f283232d56088c068808d006e00f42b691cd1b2d00f60468d9d1c1650ec6e340379ac647346ac401f800200d41848075044608bc11d801f0c3609bc0f7803d10362f7c03d903b006e014a03dc07b049236b203dc4ef09e63932029cd751ab2355c0648d5e806f023401b909b0ea61c5496d8dd91af603246e140379b5a365c6d78d991b2a35dc2dd8d9e803f007c01b81f3000201d411782230076520c191803506120044a60808d04fa018427084f9069207bc29888c5213217e402991cd1b2e15b46ac405380a6382a03ac0370002007c0f9827f007a0166000803503de09d45ef94c109f2018429d80110b6e00ec01c81f7055a19c41078293188e0454302801b064e434ca49805900423084a7c4061800253040fb827f04fa08bc3f04053807207dc7068e051526067ca3793d9056a0b1436a8400807b07bc01a80370692143c00f8541000200d43258011007607dc041837f070a120c1b3830c806f0714039803700a6000401a83090079014e01c8d810662362a01ec039257245049e6808d007a0cc47068fd71ac500f672093df1c0900de000803500e607dc47281f3003e0c2401d803917be13e4b97901f2be62c9c01b8223045e08ec81d803d24f200e494286a70e961d4c3b7871500a639046f193311995014e01c808d06561ae496d8dc8807b00e46c5832b1b0500de000803503ee153431c864b03e600441f682f704e900d600082c9006a08f400882ad006e16dc1078c60806f00d400880ff265a000201ac011007600041648035007a4a4c01a80ff000201ec1178037002200ec0fb864d03c213f403a801f01f60dfc1c290c709063e942248cf30da500f601c840d2d4a0d440394035a982000403d822f006e5d0c30d823b2076088c04681ef006a00f490c80531b7e356c6d889c7009a4b6c4ca87131b5e3664403929c80a707dc029803d006e530401d8039186a315c6484053a982000403d822f006e5d0c0f78035007a486401d82c9002202346dd8a3f047e49ac208403d800201ec01b803503de186c11d903b045e01cc01e8e13279236ec0c0403d80720cdc7258de507be36aa01ac03b007207dc01a80732bf2014c01a81ef2982000403d822f006e5d0c008803b007a487c07d403d80e6004401d81f70002193403d94c1045e00dcba182c9007a120c030403d807610ac00881f70002193420685b7007a0e0422e80a7292e07641f986bd08b5029e01d803903ee4d5c593403d807600e40fb835f007a2c9c392942326690186000807b138e0a640f794c1045e00dcba1823b2076004401d81f728d2061c6de868313c614b47254053806a01cc0f7803b007207dc70c93c91b7e57e201ac011007607dc000864d081a01ec14c81ef298208bc01b9743047640ec1648039084a0cfc02981171b7e35cc6c881bd27ce35140df9469001600d400a866f099210d4834911b00c20ef47228125092e01da030c22303ba0e4c03084bb0986131438787150df21d4c05380a52136))))) (q (q (q (ReplayFast.packedGroup 6 0xda406c40e585da0dba058c53f0a72573c0f895a907fe00c40d680b107320b2c20182b306d24b12058c1f12b520ffc01886ff29360c74892860f0571005eaee80e5002e56f49578c5d01ca005cb3b834f2bba56f495780b1000a0c8c13f8223207616446078a37016f36ec36d8da71c7a2ff471f40a3822e1f6c0a14017821a57740fa827f054e14fc0728581002e02dcae0846b0972054c0aa8c2701461eac77740a3881e08c405140b7821a57740fa827f054e087cb7190ef016d087e07295dd021a07d413e952704fe02c42c881ad215a30b47c3903b02ba05540b18bc90972103c118855106d6303c15482232e3a24040e8cf6525fe40b2086c0e5021a570429f95dd0b020744607883515fa170c207821f071d07460728df4821b0394aee810d035a42b47c38155038e12e42388c5c821b160400b95dd0a7e1eac1ff40e5821a06dc072410d8b0259dcade9077298e02c4aee801703a20cfc8568f8724ae10b41748155038e020c1af836105da52a421c810d253220e41888d45213a09fc111903b0b2239146d4936d1ba50746ade90770b0257747e082e8825b28dc13440b184c6074409686f10d6657742c0825d0b5202c41a78a3729ea0ada058c33f064e02c417442b7abba320212ec581002e0972131c1d10b02005c018825d87fe07c4b4241d1825a1bccaee81d0825b57742c085ab025a0974018906106e10976aee90612bba16042d580170a7e1eac0fa812d06e206b4856839b02aa058c05784170972098c6078216846314fcaee840f080e0d840d6837e8387078463141b7816e07c45328299045e0a942d382c9036e0d1429f85390c9e070c37884210b860adc1eb840f06ca11320e1c8fb0302523c9c78eed05c506de327859702820d14191864f025a164411184f1005a08bc164827d048a068e0d18d9d036e36b20b2ca53142e1884525407d8192028403d861500f904b60fa81650259068e8e6909b265e380a096c5a9019614e429f907d07fe097409681a3068608c40e1425d84ba266a118c0b10bb60f920e1d26302c1068e2a1842d240e18aa096c0cb20fa0ffc29c841f11ed032e0fa80cb179608c4327827d085e10cca3180f10a22184c0d1812d2439068e0658bcb0462193ca3185a9083e07c464a40cb834614f4324863720fa0ffc28881c306fe3d6c0e2825d191207c4065425da9a6160cbb0825d28924b8486841c38386068c65c853d0c6e41f41ff85112ec254ac1fe82fb04c204b20e1d07d0201068e83e83ff0a22569c217843303461bc466480d325c2461490381c306ee17ea0d1c511046a4274acc93d3218a068a244c37f18e24b4a242c1e5030500ae015801e8407228410140018002506221bc001086d0ade45082b681872284061448180024fea22ac00108a9115e000845688d300042344473800211ca12cc8a104b1087e450821e88f72284692444d91421862032c00100c911264508a6e82eb00040ba443d8002336a218c00112250b3e00082ce88570004b754139800204e220bc8a1179902d645080b4862322841884411800221fa207c8a119f5101e45088e88803228461843f791420fda1fac8a107e90ff645089d887cb22841f243f9914222e218dc00106350fce0008924821f228408743c580020f121f7c8a10fad0fb6000875e87d7000432243e1800226121d4c00107510f4645091fa879f22848e943c78002251a1dfc8a1287d0ef60009752875f0004bac43a191425a821cdc8a12e810e664508c16872f000454b439591425c1a1c9c0012e250e360009648871300045cb436f8002561a1b1c001270d0d760008a3a86b72284b6c43579142583a198c00117ad0cbe0008938864f2284b614325914252b2190c0011a850c7645095e6862f000455b430d8002326217dc8a123150bde000838c85e7000460642e780021cfa165c8a11d590b1645090e6856722848a2429591424382149c0010d890a1645094fe84db0004aeb425b91424352127c8a122450936450940a8493228479f423f91424e8a109c0011e21083e4508670821b22840864209800234f2103c8a12101081600090528403000477341f99142340a0fbc8a1227d07ce000931483df228443141e19142217a0eec8a110b107664508854838b228438641bf800251ca0dec00128f906ae4508604833f000477041998002258a0cbc0011291063600089528317228424641879142081a045c0010115060e00081f8830300040c54167800224a20abc0011245052e000892c8043228401041438002246a099c0011205045e000891082230004487410b9142063207fc001122d03f6000898281f700044a540f7800224da06fc00112f9034600089608193000448540a780022462050c00112ed0236000893080ff00044ba407d800225ba03dc001127901e6000893480ef00044b64075800225ea039c0011285018e000891c80c30004499405980022412029c001123d00ee0008906807300044c340378002250201ac001128900be000892a802324fc000c011000200d401786f502cd00be01a802f006e004423d818300021bb49ff8d49196650e4327918500e604441368b39049d00de00896e3000100d60088183000200e401a803b00a61034327864716d601cc0f98011007207dc65d8037164e03f467682ab148e1b544bc80bf1b1e14b403b4053806a) (ReplayFast.packedGroup 6 0x24aae92f7012238420ffc0830de2420c0a995c108da45641d187b72ab6002c009955d1139074e04186f1081a420c0a98bef03a6569c8ad816b25ce480444e41d38106570423690ed0de2593c2d595b129a653ea0d5c1a70be5064e2c88e3f1ada387c6d38557256d05ce2c881d11dfe3d94115902e82e3005c2a1941280ab015402b820882c3542c6df415783ea0a940f88181291d04e613f86eb2bd609fa093c3ed07d60bdc10295430bfe2fc4a118bea824b5cf48494109a466491a082c6eb04de4f9a081c81b0c1a002432a40bb85c60f7205ac0bb0b965134010899b1a1e02d207ac34b019a0c4c01040e7826211ca06ec0dd1835030e6f880299ac237ec6cd84ef1b8a030c6fb8027005235fc09281690bba58142cc8dfd001237e2014cd9b005237ac6fd84ef1b8a15640618df701ce147c83e80091bea37f424f96052602465c7b4880d102a088c11390650fd6219c10d911108ce37cc6f690bf0b620644914878081cf366c01380291bd637ec6e285591bf2166423f92ff0d56203428e822329da41940eb8867279244446f98ded05020b5c2808d130b5a07fc9638dda818700a46f580c3005237ac07384fb1182376c07a8d7f1ac237ec6cd8225060103d6ae680e781ea00a46f5803101ce088c8338c2281cf366c6b080291bd6039c6fd40f59ac200a46f58dfb1b365a5c073c3010187091c6f74029805237ea052c23501a500a61708d611bd600a46e28559014a37f40048df9066637c2052c0a51b8a37ac6b08d09009a15640c984ed2212200c37d810919ce1e643ce8171020a41943ae8127270a4c7439b806f0aee1b4491790e311e6457c2d995550a0e0ee416840a59bd64f7c6cd4099a70a4ce43b0408d80de08c2036c0f507fd017e29486d7083a017c411883d2b16534202fc7210e6a48140a49574807700ec4da83b707620eec4d689af002e26da02ec01d0dc64f3a02cc01d0dc622dc041402f854e2b7c206805f054e0a8c04c82ab29060a7400e867b00b200bcab6845d22520c5c55284a5020a1fcc86e808d024d00bea41865d0cd600bc23081072252222c0ab8887062e2a942528c9705121fc43f987f700b601743be87df21ba1c74143843f024e026c84580a50ab60d64036922080b326749288058805f00bc9288ab481330aac00e86e324d2267c562845d08c21a643358ac280bf0a9c151805e811b0d549d292ac80bf0adc155840d003a1b8c02f88b7259a54949d28ade80bf1034567401d8bce1a3400e8ca50dc60aac02f86cd0c163df40618df501a60e744c9405f8d1a007465280990fcd007604a85df0bca1b8c0d588811336019c049801d08ba017c046807b168201bc1d980e70e321ef415982fd02062ca417f8b4708465ada081c1d300bd039e04a920500f5023604a82ab003a117402f81bf0bce17942ef81ab0dc602cc440899b0126019c36180c30dbe0b1c3c590e3020603240688d07034e04e432384b502a2054cac8826b00f2039c0464103812a0aac02f81bf0bca177c0d5899b1102019c04986df058e1e4c38f8083200e1b043cb405f8bca177c0d5801d012a22044cd809300ce15c4155867b29060a4c03286dd00be040c16380c90f2601bc85e410388c2462471191b70f261e2c27187bf21c6040c06891ef0fa2425a081d1890f261c7c3cb405f8bbe17944cd809300ca1b7400e845d012a220403385e703560aac03d95251682229c8bf8d3f06a60bf4ad08161255a4a1c594401d812a177c2f288811336024c03381ab003a0a4c0328885077900762ef85e51336024c04a810300f606ac5a083b3042605c44408067010611dc00e805f0705040e10985df0bca266c04985e7055605cc8c487930e7a0d7c1008127227a02cc081959100f10d7e10985df0bca266c04991890f261cf40d580c306be0a74abd8b1686bf46240b983278f261c7ca574213812a177c2f2899b012606ac15580c9136227448dd876513b626fc0e9d0070105030e04a85e715660aac4d0817302ce1a342ef85e50dc619ec1908adf03a6024c10991bb2312020c22e84610f261e2c3c88add0f7e438c40e81d90d9a030c2b8888115a6532c455806722fe138c3e890fa83b3182c5db81d883a7177c2f2899b03a6531a190c879010502560fa809480c32be4030431d8bee1f52188d2a50e350b362e482cc85f7005c36342e9800a060a15cc4cb05710b8e0f08a5a859b157c4ad416f82de4f8a165c6cb00f50ae626b8406856f0d8c00b82128567019c8e18b40811707c404542a98b7e58d2142c3b9076a00da131c2cd026206020dcc1b903050976b41819684630eec10fd2091e5107f603d83bb16950776b7780f6838f41241e541c3871a0ed4550839108550586305962503ba10940ad956d08b221c20a1c313050a3c4c010410d8b7a19d408540ef8afa081a075cb3100e5035e41c82052c6e0edc5f98b4b01ae276a072d26b064220c452740d9a5b202c629c80b1068a0ffc0b083430a7e14e452b8617038502c629f95cf03e256a41ff81ad01ca02c4ae09431038e054c1598408816307c4ad483ff01620bb406c40b1816207c4ad483ff1bea573c29f80e5191606b429c80eb03fa07c43cf85a90b4e0fd4121867714b652a2075c1f12b521bfc1ff40e5ab9e07c4ad483ff035a14fc00b800520120e64202840301de03ac07280210566)) (q (ReplayFast.packedGroup 6 0x14dc29e85810042311c0f08295047e18e400d837f070a0d847ba8029074a30b40b1826b02b209d2014c5810dd6020c84a837f06c207142e18021052a08fc29b853d188e07847ba83850c9e18e400d964728f259940148033096e09d406690ee8067006c9538043051500a684993d4804300a4002401b81061bc443c92070036160484a8009004214dc454836103de071412d86cd0b8a07d401982dd0196090c156403381061bc400d80210b02425429b88a906c207142e183a313e259940fa85c503de0d4c30d80091a8e481c43c864f2b82420c1bd815302aa09ac8568275254e088c20f903b00ce01f418a806f279a2bdc59f402183ea008402880210de2020c00d8d470b024bdc06184a904f9008637880830036425401995c100420bec5f780c306f609fc702931f1b4d00ce378801b212a569c0198047085d00ce04186f10036425406593092b4e351c2c08879085e030c617827d04fe185c01985f30d9a10e4147865a80a31bc4041801b212a351c2c08c77001e5574a5486cf08fa518c1ff40478b02123c0d680fb06f9008623881ad0449006e0fa80ef008e008400d806d000a1bc410b80510d76143430b8c7902d64dd2028c0830de2420c0a995c108da006c0368217008e008498495a7000a21e463180510cf24dd40d287ae81df006c21780ef00360084ad380830a1a185c07d816b14f65662077c01b085e001407780f104fa00a207dc617064a09f454340ef8042169c00d95a701061bc463180510816104c1bf8491017b3134aae4051810606b405e87b6808f008428f801b00da020c9038879008e07d45c38b29037e0144a5a878f2b461d6c51481cb0356030a023c01b14fe084c0414021810600149038021008e03241d689d0808f008404181f50de216ac2b8964f0036001443c85910596115c03380c3271209f413f878b0446438c11d822f20764efc3148e1914be17cc9b68494804303ec002802903ea006c3788083240e16ac2b8964f20ee001416581d300ce3f440d392c08037020c37880210016004c07790770b5615f444e91df2aa6006c13981a08037020c002861b01de1bc400d84232a7231e401080130b5615f444e9207083e40ec00a800b20c6133488d964f031e0e04257857f008e523c0d881a10446097c8ef81ff268a297c0e941ff96fa392c6e085351b5d06c69bc8da51c6a14d46dc41a1810603bc00d802100261bc42d5857d113a0054211800b20c6133488d818f23be54e463c9207083e00140d0825f1b1e36446c18d5712ca36120d0c083240e57fc5be8a5f268a545a023c01b0106008400980ef0de216ac2be889d002a108c0059063099a446c0c78381095e41dc8ef9553240e107c2bf953918f2593c0ad815d008e069ca6982211df609c437885ab0ae2593c25e8083000a481c559825f04023f44033418f810654e4378837b275a50a48f040ef8042004c005801b01061bc431b955d06fe3d6c44e40218036108c04180ef0042050432780cb0c6e090c1ed903b0446481c0fa81bf0a7a14dc036800510f21bc41df8c630cba07847ba81f10aa23d6c64a838108ba04541f0818f082228a20c7c59123ba1b5497f82c70f1a2064343884b0ad2203440987cd100e369404f825e822b164426d8dfb09d615a497f880d10261f344038da5013e35fa077c01b004207d4041920710f20efc15640218de2593c64a802101de020c90380d32bfe28a4084cb9d1aed03be01086f10b5615f42bf964f192a006cb4d859104462374a9a823b045e40ec5148dbf1b624db44e380dd8b22356c6d88daf1b32427c2ac804d101a35dc6cf81b11b29012611d903b04460f9c84d874d0dfa164497f936d009212fc6d885331f690086378964f192a41dc00d969b1c323c1452f80ef23be554c5be80210093088c30d8591047640ec97f84c117290086378808300365a6cb278c9501de07d483b8f0523be554c70c8a5f09de54e4211806d000a481c43c859104ea034c81d82ad0502516c08a83db0042545c02482d701ba49c46d840dd831e0f8420881a12e9e1b5406e875281df020c7828a5f20ee006c211861b001e008c17880ef2aa62df40fa86f10b56266c2d6857d20ee54e4084822317290426041920710f209d454c8083079e17340a983d908da4782077c6470659006e00d800b01dd006e00d806d000a04240ff83052aba4dd2084d03f23be4cfa077c01b00da1bc407795391f1e384a077c08300da35b400d95c108da1bc40ff85a70012259c97b8e312ab9024600495ec8037020c87692071452006c0ff81d280db01b4514840d00da03bc87680050de20cdc19580910b5640fc1ba8e170afe15f4084820681df28a420e8a5280db1034876821b17de01b407790932c8a402413e848681df1034077821b01062fbc03690ed2b8211b49038879295259d4919827d0ba220fc121406d810643b4ae0837f044a32b4919827d00d9089684996452db9086e20680ef0036020c0ff90ed0427481c0e9cb7f165226fc07d8b7301c64e2c15784928037020c378908302a243b490388790b2254e483b85ab267e1c8c2bf857d11ba0aecaff82ad1a3a0dd400d8dbf207636c46728ec481df020c20695c108da43b400286f1066e0cac0e980912a72593c2d58e1710ca31e4ad880ee8123020c002832b081a570423686f103fe0c1497386b90b4e) (q (ReplayFast.packedGroup 6 0x54007802310da07dc6ee808300160054011886d20ee40ec375926f067e1034007818105d607dc2d683810f8a54e40028017064633cc1f4814d091600fc0728dbf0036138c013c04901b9008e011842d001640ec0118015000a005c1918591069e31740428c0f04fe088c05b4023804603c4005801520ee009c1a7812d0046002c0138015069e002c18980f12256424c041838105d60bb400a9539001e005c0c080b5195e231402a83f905b658d2013c0230106002c17582ed002a41dc007833f030200a401388fb2bd25154171960a804f002c04182ed00460cfc0078181005209fc9318381002a54e400b8055004e0de461484d10172055a014d26301e2020c1c080152a7241dc1348a57246e009e2278cd907dd008e13e80c2802b07d400580830046030c0db80152b8211b42a1827d03e256c429f827f0972054c1538223049e42640b281a7001e06fc00585430a3e064c272962b0daa34aa011c00b0106030c18481b7002a570423686f10a8609f40f895b10b4e4bdc13f8223048a0c8c2c8837b151613c411781a2802b002c29c80c30612150c13f82a7010606dc13e800f002e06040f88023002a06f4309835d1dde40ec2078551004e0d9414184831072303c0b94027801614e429f82a7001e020c1c082e309050056061800b0a8609fc1538023001e06040b6823b0186002c29c853f0a8609fc153802303e2169c2d4827d001e020c81d8c210532009c0098015023a078469d82c4804f002c2a1827f044606dc13e800f0b2246b4b118eef090656c441c840f181e15440e84023801e002c2a1827d0a3e001400b80f1181e049a007c0c303ea009c011800f047a00660059539278600a41a7400f8066009c041800b2a720a9409c858300460bb408f80170b22003c07380431b7e356c00c8db08087009c041800b2a720a9409c802304fe224c19f82eb133616b413a9207000a005c1298363007f164475a8edb1d5e3c1c16985012df228f2019c00b002e020c9038469000900a609c827519e2070465f40278016150cb71402383ea002c01380230a861ffa013c08300160e1423a837f002e009c37594eb275a004c79940278106002c1a8838526de0fec013928d025d009e041800b070a0d449b780272a72008c23a837f240e005c9b996170de609f409c88fb041603d2013d6ed0015008e041800b197a005c1ff80230696036404240238016020c1ff822902e232f4058936e803736fc4e3903b0b22356c6df8db126da331c2ee400b8046002c00d80290866088c2c88d6d1b4e38fc013936d1ba100a6005801b2425008e01481f10016006c21980230016006cad48ba68047008c005801b0b1500a600588088047002c47a801b03ea09fc9ed8ba6801707d40054019938e1772007c02301ce40ea005c00f0f8e002c00d8019061a0012010cdaf1af2392a00cc0190446006c007824d0afe15f43758c69040e00bc00586bd0b0604140028455075223746df89c71ab610342c8823b207636c49b685dd0f9e508c6ca81a900c1006600586bd001e1bac010802900320a0414d848b0036001418685910066356c6df8db10ab24444832880d2cfe4afc6d540338b061af442180c28033002c00d800507520c6c01484550daa0b0c3c6881900421af404182ad00660e1400c937b10ce213c6a084bc803300a4007800b0036001418683a908aa0ab404180210daa0b0c3c6881900660e041c2811f0f161df436186eb03324eb400980192dca356ca7a8dbf1b6209d4929903b130232a4a3b826a8067047c005801b07521b5418685830d7a003c37580830b22117409b813508ea40ec93381991ab636fc6d8866110961772014c00b003600141d4831b0afa15fc35e86c3001e020c155801d1a5e0a741e8805d29061034069845d03320b0489484bd0f162c640fd923c8043160c2be857f0d7a003c005808302a2056c0ae848900420aac826829d07a2017413a8ebb271e55149da4021801615f4041801b00420ab408d8d4d2dad00860ae815b0106044c09796f2801f169c00d8029006600fc00785370a7a00fc62381e1052a06bc041400f801200cc005800f0a6e00a473880210a7a006c623829503c20674005801b010658fc1bf83852616332416687e28067002c0148537001e39c400d955d033a0242014c00f00160ff431b8c8903f200cc00d864f07fe0014186853d028e14dc0f08637028240ec01480e91eea088c2a88114806714f4375803303e24bd464a40338a6e14f464481e10c6e07e432783fd00663dd40f88044806718dc37582910105003e37580830b86071400780330c6e0a42019c00f0dd6170c0e280830066010c1ff40338dd6170c0e280830066010e31c829080671bac0f88102801f1bac2e1853d0a6e020caae800f017500a612188bd0635008629e853700161bac3db8305002a182c36681e118ee56b418285371ce20c44451400b8dd6160484a85370a7a008462381e1005202f4019802100521bac84a864f0c7214dc2c0800b08a25502005c6eb0106425429b853d0b02311c0f082950c9e08fc004837b0dd6006cb29955d001648541e98981107238ca019c02100521bac04190950a6e14f42c08c4703c20a54327823f0c72001400d8f8709b20e9415c937f185a0d4c1bd815d02aa058c0438f7504d609d41fb819d01ad00a63758083212a) (ReplayFast.packedGroup 6 0x18744004033808a018401996cb0642043c57196bd02ce2b6c0be8415058d00ce02281670642019c0198ad90dbe551c56884791831019e56986d502ce05f404983272a8d01864fe8061012614b4560406180c2024c0b3817d057e069436f861f05d1018615f81270212019c0b38045064200cc82e806080cf059c0be957f0dbe5194918905f14d234ac0d69576808b059c06080170182019c022817f012606948258f29012a475a060c1ed1566039c04980c1034a01140d889a1055623b40c78ad28363024c02291c108c22b9402c8adc81cf039c57140c1812601140f681b080b7442c00482dc804b158c2b290f90fe6206486e87f10fbe1ef49e38c9d0cc252fc8d080250182016c8838cc10b62209483587cd0e921be49a783c9060634fa0d8d1bb156506be300852b186d063e56591911f8d052e00e88b6808b01140d28e2d008a06940618a0102960ba40eb800705c206bc1918d6905ca0be40c7414b808a052c0d281ed14da01bcb53920515461c7c13888210f522b8a0d7cac5008a2804296814b034a06ac55980170dbe05f4abb905f1a5606b6034857109b906ae16480c2834b07cc047c167034a2b8c04a808f156506960b383bb15be069456d81a9a06a27f20d2c3b315a60ee4b5e8ac0811f020c0d58321034a26845728add17a2023c0d441ab877206acb65843a835706ac041954d08422b8c8e38ada83570ee456041a987660ee44d08ac115ba2b4c91c96bd01c62b6a0d2cd4708da5584aa841a382c6184c13441a1acca003a0ccc1eb001d065eb32801682b714bc0ad4193876601ea0bad385053e05d20c7ce01134647341b9418da4ae0ba207fc11702360ee41d580fe830741d400b411596fa1a0c70a40fb971203ec2978114814302840498b5120da2f620bac1d7002d05ce0bc9170802b00540494171a322005a0b5c1172a9e46d409941659c460f0c3c540fd87720ed407e415b81aa045a0acd257002d055e6d585991b5900160028484829b00140ee4139800a06e2097c00504b900060028000825b00142144127800a120208ec0050c99024e002809280cb0014032411b800a10c208bc00514a10456002830e8227001469140eb800a03aa087c0051749042e00284aa821300141f94105800a0f12081c0050e1103ee0028a2e81eb00141e340ef800a0eba074c0052e5d039e002839681cb001451040dd800a0cc206cc005065d035e00295fa819b0014b1d40cb800a0bca05ec00511c902ee00295e08173001414940b7800a09b205ac00527c902c6002952c813b00140cb4091800a0632045c0052261021e0028546810b00142a64075800a1522039c005164501b60028a7880c3001456b405d800a2d1202ac00517c901460028074809300140394047800a2d82022c00515cd010e0028b5c808300145ac403f800a2a6a01cc005007100ce0028ae8804f00146094023800a307200dc00513cd00660028b62802f00140c1401595d60282009c5710d29003e002843c80170e1c96a40058106002c00b8005001e0054a9c80130dca21e48d782a70186006400e810f053a55b402e9351081a05d4419845d003644a41aa810908d1006e041800b002a54e40098019003a55b422e86e500ba003c061810f02ea46bc0fa829d106610349a882a710f2001400b92ad0212287441881168033030c00981f5054e09fa009c1f50186020c005801500361bc42d5857d002e00641a8889d0696004c02040198016006c00c827d048a09fc11186f1010600542d5857d0afe54e400782ed05d6042c10680230c22526c81d80150b2200cc1f380270e961d3c3b7875d007e35ec9b68d90807f164401f909f1c9a332c6f3403f9bb2332c6e14033802a00146bb8daf1b5636b46cc8d9719961dd423f4027802a0fc2011c01b26c60066378800b002a16ac2249139003235c200dc023001e0604041800b00360e141bf8483089600541a5809d06a20d9c00b842d07f6022c0b640238106002c00d838506fe0054007801729d6120c0c0844b17b60d2a00dc08300160bac011800f0036120c1bd80270f6a056c645801520ee00cc20696628067020c00582eb0046003c00d848306f6009c3da815b1a6e005483b932b04ce085c19f8202804f003c041800b002a006c013936b006608ec111802309060dec17582ed04fa40ec01f84470086069c10481e3146e3e8c00d845d0016003c002801705ee081403391291fa215ec5e94043804609f40058015000a0c8c2c888fb195e303c05b403f81060054a9c907708b60d5c2e6815b04d606ec1714033801e020c00580150036009c9b5848306f60bb4a9c96510485009e0138029845e030a013c00f0016020c00d848306f6117417582ed002a54e446182ad04921fa410a91c507b6266c895813903b5008e007800b01060bac00a81f7004621b46ee80150106002c00d837b001e53ac2bf82ed05d60964011886d20ee49bc81d833f081a0c64a9c8005002e0c8c9b5810501ca36fc4e380268047020c00594eb0036003c17581f70bc233c49b5401b8106002c17580152a7241dc00780170702006c01186eb29d607dc2f08f5b19e216fc7b8848a8047006c99580c28037030c00d8023001e0604005808305da005483b800f002e09f4635835d29920bbc0f183a08047002c04182ed001e005c18c818106b9006e041800b05d6)))) (q (q (ReplayFast.packedGroup 6 0x57640284041804a00d40f6804106421084213840d008e0d2c17e8093037e006408780490fb6292a024c2c70f1e1d6ca73852b12f2570c7044047808e020a020c42700fe109c01a832103da00640878421081a0104023817d23922eea023c4790709010621381ed00320c84041817d02261e4c3c480dd20ea0d4c6a38bf6806b07b4012842708420c840eb840d05c20cfc92b803501864cb483094012076088c02080dd007700ec0df80190126235402385ff00ed011e01d81bf003223541d985ff179d01060df801902261e4440e87930f7e0abc0038a53022e295452081950aea5be4290816b08de029c8bf90fd0e8e3c7a01dc11714820ecc0534035884e5b8c06140258686495c1a2851f084e108419081ed0032043c0498179230e02843c78793106e1e24041837f070a11b423c835302ca2fdc30a958117d1006650b804700220064058807b004a024c5a8845f0cc200ec01a83bb02fe0c8c025403b808e01ec01b80110032009404983bb02fe2d4493d87f10fbe1ef420694bf078200ec5a383cd006a0bf41858d3f168100ee023807b002200640128093077605fc5a8927b0fe21f7c8d08353297e1ef41f18d3f00d62d02012c093008e01ec00880e3142e0eec59b803b169211d482d8035004a02a438c8b410f7a01b48bf403b80322d44023807b00761fdc38e80258022011c012803480770eec8f289b0806b1064594402581c6004482d804700f60eec0b3804f1681006603d803700322cdc00e86e3116e2d2200cc2ab008e038c02e82a7086a54944d88093020e1b749568f308023011c034807b01c600441559483008e00644d88461094a0a743f887df004a024c5a086dd1a210096035854f161100660088037008e006401282310081009600e86e30049006601b8011008e052400e86e30032009645b8b368033010436e91d480232d4406c8b4900f6004402380b101c60124a4180d91366129c3fb871d003200d41a980251a2226ba01ac661178605149024025a906129c8259075132d006602380b101c60124a4180d91366129c3f887df23420b5403d87f321ba00dc30d8093117622bc0128e648023011c05880e30092520c06c89b3094e1fc43ef82f7007600641dd80350306004200cc0e305ee012401d80470162520c06c89b3094e1fc43ef801903060102024c047009201a603d805d8776024a024c05d023e036402380b101c6285c024803500220e2425187f10fbe2cdc034806d86a6512c003406ba0ea0ba2034c6610646467c09d804a809301245a8404f80e24812024ca170092011c79487f7103a013c02e8323023e087c035800719d235a2024c05d0646047c06c80470162285c0248019008203340bf80e480bb03dc07180eb023e03640238a1700ba03341c48f290a5a1fd43fb82310f5a1c7440e806b067a025cb6894f280bb03dc07180eb023e036402380b1142e128c3fa87f70f5a1c7440e805d00822d6c008852d009e025c118833d00d64d5202ec04702f6038c07580f7023e017407180eb1ad1017602380b109461fdc38e87f50f5a285c0a6804900321984845809b00ba01a40a2806f00d62f0c03683530b1a0e9c17e833b0672149c9aa414d808e02c450b807b0a5a38ec2b9857509461fdc40e889f0fea1eb4118833d028a01ac5e191e90f624bea07bc0e301d6047c06c80470162285c07b8177171258e459680e58cc2012a027c5250aca167a025c0071ad20c1c674804b009e2f0a06cc07b01c6011c07282f702e20362072c04705d202c459b8d1123222d02023c0e300ca00da021c34302b100de071819316be00dc50b8043029a039481a804702ce2d520c9c043029a038c50b86dd02f651bca0b87f50fee20dc40e8b4f0a56073c3164047806e421c5a1404381c6011c021814d009205fc258414d8126038c0fe40eb829a0a1407540e581c6484c0728139810a5c2a071c0e3166e469c0c940e3942e024c0d2852d01c6065c71540e38272005c07181a503260b840d480b5018506a6a43930a8273002459b846d034a04e40c982e10126108c03d83b918fa377c5bc93cc834b038c594413981c6039404280c31b5609fc1118b790325043600b800502723cbc08687fa8327038c59480930326065e1dc807a8327001c50b418f8aea415a071c0e30125060e8d083530305063600b81d704ed038e03d818d169e2cdc0c98d472d7a063c36886ed084e22b4a9789b1168e2d240aa80e3034a065c01988af22e605ba0cbc1970a820bac27e4197827e135c200826f038e065a0d2c5cf05ce00cc2f085e9027d063650b81932d7a06320c9ca170326109c03d8b41210e2d3a0c9cb41032601ec5a08b37142e001c170818f03520bf40d2851f06a106a636883470a3e09e40ef41a58aea34fc86b9056831f0c845a8418da06a2d1a0b3c30b031905964c789df0192024c81a89d682130424996415b8c36056a093c6d91c7d042619084328123495c04840fd81fa008c1db803881cf05d47ca40c1848622f4019408f84765d32033c2af1056211c0b2938880bf1ce414f8032808b0254190805e806700cc022808f0125017e2f882de8067019c0198ab3012a2b8c0b38ac100be024a033c167008a00cc559809515c6457456d81a9012500ce04981a500660b8400389fc80670114190808300662b944d0838508da2b7413c861480c3) (q (ReplayFast.packedGroup 6 0x45c0468132801b00cc0628df5000635fa004c00b0a8214ec004801f001a0aac0828131026e209c152829b0066000c02d9161004e1acc01792e1005659940f5922306de068c10c8fba805700ac082402f8016007cb8a800c804f000c8b080330caa22c47868c730c0e37d44528f4703b2324a006c01f001a000c14f800d084e007c0018223005e31ac31b841f046a098c21280090a82002c00b804303ae009c35e81e50b0e22040f3808f19e603cc6428fa513ca0fa421a836f0c4e4052013c00b191258fc041400d8012458402d801f0a82002c0068017053e1bbc23d88b1007a2134911400d80160d24013800922c2007c29d832303da00fc458860b2ad60c4c371800d09ae012413281a301e25d7c0c0816c809307b402d964b16de07ac0ae816309160f4c1118fa5070a0dbcb69400d801200fc45886e32ad607b401391610a7615040058d272c9607ac006816307a63e944f2862706de3fb201fc00b0692009c004916100b614eca50968320f243bc041403da14a020a013c05b0012150400580950dda033c250801708020d24b4182bc803f020c004801f007a0a7c00b8c21054a0a9c8b080c10a7615040058349070a0dfc01384a10c160c4c0a18181251a015c0068c4f2b3100f600f800b081a109c14f8019070a11748948064804f43a4a50813f04220d6a00fc009003d005609780168017030c164800b00320b8400a8007022e1b7c1a082e924ae147c8cd8791103a25442d140158592002c1a08345002e495c00a827f04ea009c01f803c804f192c00584f9041e311c7978026807f0c8405c403d855a346405c4015807a005c27c8015011609440f54015807e002c1a0834504de0a9c00b925705320a9405c87dd002a011e0df804180321b54163879308ba0abcb18808308da0104023807d01a201e41c582b0808f1e4c39e81291505010604989d10766032201fc00b06820d1400b9257247609f4b128153007d00f601e800b068a0d0400b815524ae09fc01fd52f017100f600583450682005c0f1816302aa495c27c822f017254bc043927d11c100ae0f182610255002e004800a803f5a5c019400b810a002c27c803d0186192c01f801f00ea040c0968c670532307c01584f900ea002c0748041033a456c0b181988083002c3ee402b801611141e68cdf08da067200fc01f010a030c31c864b001613e4096802a803f0214061864b003e13e4007807518ce43fc13a403f810a030c01e800b01d2594c19082a7053a00cc01f81a1013a233a01fc321109e00fc849819c807f0c8410c819c807b007c00596531b4e362c720822b031900ae9af836c803f002c27c80090079002e05a814100163a440748141007e594c05a80c10532334400584f9018e38e2005c03f0446594c81d80e9016a0504060829919a20104279909b0ea2201c3a587cd053e07ec28f8047001635fc04f8f9f09e6426c3a987150e964194015936d21ee4ac495990ab0cfa1a0415a857722de4a04090812300de1e143c1877f029e1da440e880501b620bc94a85f904d2092c578400b808e337c01f82232ca640ec07480b50282030414c8cd1008213cc84d874b20d601247288e531cbe007c2ac85b10d0606447308e5906f64a940058e5a809313cc84d8751100e1d2c3e6809f1d11011eb298d91016a0504b2980e9007e088c81d80c10532334402084f321361d44403874b0f9a027c71b4041828213e46ac80c71b4900fe27c8075016a594c0a080c109a6142c01f828d1912021201fc50d111e07a201ec2c9010a02ec23d400d801a005a008c09d08f203d2001d14b0202000c18f833f028e13248a5801101a6494c1c0818528f230fa008d14b00060cfc0a384c9063e00c41c0947904c6323a001c0d3018642cc001840d017e04140f6802504fe09d408e863b002204ac01c81e706390046008838d05821e3c39780db26b900e62c4812a8007034c01c82e10062051c83e886724a6132405680ab21220614150816d002e0224309803d29ea03fc001403d84fe00f413a40398066047c8a58039018602d401f8093151613c420680bf05420aac08280111712075c8cd878f0eee011c11681fb01f201046ec40479516011c6b786831ae5011e0208dd70d06374a020c04d221a33a42ac8e0a807f381cad58329277242d434181691ba900e69b280c2804f517c440401b807e0a7c0208a53007e088c19180230642005c00c810f02f2030c163878f0f261e2c3c6875b0e3e1df440c802701aa03ec01c916500aa5b8c83082992cca006c81d8073034e198c8b791e303924db41ef8684804f0c8c0208a530032008c061827d048a00fc0bc8321021e005c0eb8223010a34ac7248dab034e17cc0bc82c70f1e1cbcb9180df004e05e469583b928e2114c61d8505229e1d640da4041807e088c191808502b639246d581ab002e075ca82403f9012030a01bc1ed13e5008e0118323010a056c20e970a80471ab401b8017004603541918138804703f4011803f007201bc0bf809b0e3a1fdc151810a806f03f401b802303da4e9400c4037806e07b40bc8018806f0354529804103da00da020c0fd0dbe0b1c9d293250f1e2f843ad92272cc900d67268d91045636b2012c4270842103401281ed006a0d2c17e8041008e01fc0f683210032043c0b940478642006408781730032028c0bc87db058e) (ReplayFast.packedGroup 6 0x1b7c31c851f002e024c1c29257175604dc04e803f0026168a00dc0170012236c7578f071b2602645488e548023002c18484f1267a003c0eb8011044608ec84d874b0ea641943d08a130045004605e80b50612002c00782c9002e00cc25e8011002b521c99d94468023005c54a400d801e075c013800d044608ec11e903b07ce426c3a59065002200f4111800f03ae006c0c48127188209bc82490f71b620002008c00d054e0a6411e823b054a088c013800f03ae0b24008801504de000400f904902c2356a00fc2e10062495c3e081bf00022e243ee8041000d0056006823b047a40ec11183e721361d4c38a8021001a009c152800f0002495c17082c9000e0244470923b17de00ea008d03b04460f9c84d8751100e003c0eb801b04de0004015802d20925432006c00f004e0044a438809001a0b2400c801f0126466c3c688190f261e2400b838506fe11741a98015026a04dc23a8cfd006a0aa48494015802a2e2404986df055a447c21b91bb006e54bc3e081510b9e08742454037938646845c7401f801e0044a438027207e003667e909310ce003401a4015803a5262008c027001e0b2401b81891012005400c809323361e4c3df87890066005c1c29257007e004409b801e802b00cc190801d05561b8c0178d2f1f7e213430480152522000201fc2ad223e2e24049837f24ae0d4c21b917f137a46845ba4037801e2024018802711fa1bb4164801717561f74a97803519fa0dec0a984fb0c6a04341ca403185c2495c000809d000d009e00781d7059210340188223054a08ec11e8299054e40ec1f3909b0e96419401b803f290e00f400d87c1004d00fe0eb803f216a0ca49c28dd4807f075c01ed1cd004500de11d903b044608f41f3909b0ea61c5400782c905c200dca43802104de1f040008015000d00860008093001e521c17082c9003208ec81d8007007a06842c6839f034e0dec0108faa807b56b42f940378476088c11e82c9081a003c01b826f03ae495c7788457013a1f0401e8393012500f670c8047022900de81d822307ce426c3a5875720ca0064932878f106e1d6c00d8b890036024c11181d724ae3bc401b80910a56280c0d785091c2d00de04980191312283408d80cb0cc62f040ba8d688063000c0188035805e00ca018c647021100be00b84bc805b057c709832b066e385a015c0171c9a39246c88de7259e38fa014c47f1bb100862cc8d730cce4acc6eb401f802e07546c34017802e17040148020802f005c0148033003e0b24b4b82a12ba1005e01480170b82008600f8c61003a47da00bc02d0052007c0058017005609d412b825504a6008401880af036602046718d3504824c4c63a4021805a00a413a8253003e002c010802d005209d41298033003e002c115802e8057007c016802900662e6c015800b006a08ac010c021000100d6005802f973a0002016c0290066007c16c9696804f024c0e18064803f007c11a80c319fa030c1648017003e02bc1ea8235000609541299665005a0a6c095827f04724b1c09281e709a6311ca50834d004d00b6052801e804f3efc3768001013a483a00fc01f0186009c18483510186007c11b8cfd01860b2400b81d7003e0c24013823704a600046dd8d5b1b7e36c402693850ec21c543d09109005a3b1401791a32bfd00be19a8e08804f007c05982330185007e00f82c9004e08bc019801703ae00d49fc91090f3241949c28d7b04563762013c027003d00ae164822f0055009e1178027006500ae0029041098e3dda013cd810456383200fd697003d008e6b18e0b270a371a00fc03309e2586c3a5875320ca1e8499b8e871fc205d47cc400d8c5e00746a04009845604f2000c001054200ac000800d004e008c0048a530836007a004c6ef04e2183415080090cb2103400f4023804602540004023804609ec061402b804e00ac00082a11321009e0158027023e49ac0158027005e298c02981170002221401b402f814e00ac0008a4f022e110c23288848057000401182a10089008e14f8000801b00040118095005e006c5128989053e0b2417a84630019008e0178001004e00f40158022807b035c5158b891312017c6a5402b804e045c01e8a630dba00aa01ec02f0002009c08b86d100562644061827304e200cc50580e1052e05bc7e98a0f0e561df4546402b807a035c000802b22a900f600080d7005e009c02980630266017c14b8110805f0a84000c02f007a1bb4220898f004e0064017803d014e28cc52a811702f2461c00b86ed0002109cab0811908ba010c01f8179022e01244a880668093045ca588a428087045c1d9803f14810006013802f1466295400b80190002351c01fd07506a61854526403d814e00f4017803f010655340128016807f294c00c81172bde28a201ec083131e294c00c8117233657bc01781790dbe00fc514803d14825af45259693239100f63c8881d022e1b7c1d98575031e306401e846d149900fe0138a54807b1e3440c878b055e19840309432805f045c0178a4f0776029a017d6132a2230d40178a2908320192017c117003205e48c38167005e018ca588a44805f029c4768a40804f0c8401380b705460aac90b8059131500ae0378442804f0a9c15182ab0066006408b8321033e461c3c9873d018609fc013898f0dc6052c76a8a4c804f0c84032401f8886))) (q (ReplayFast.packedGroup 4 0xc8c0018223239a08ec11e800f2076075c00484f1002a426a004c00d000608ec81d800f054e0a9411e83230446473400583e721361d44403800903c6079400088e1048a0044003802b2076088c84d874f0eba1d2c3b790650016005c00981750602007400d837b1b9500767ca8fb519963b4a00dc5990052321c6e94013a076088c00b8ad526da16640098eab1996398a009c0170b32039c7424011867e009408e82cf26850026001823b2076088c11e800b07ce426c3a59065001e075c00080059b6236fc9c28d5a800700144048033001a0b2400781d700060c2431c864b0a8214ec0048cfd002215bc0f181e51e5e04ac0c5820f0559004667e80050006005c404800d0c72193c0d08caf04d603b49114003800a202400680030c8e0d42001c033000600ba002c8090002003417682eb001600cc0cd82c9001e075c008802f003a19042fa8c7b000a36c46df8d5b173a1564062910c8023005c67e9351199218340c380388007000c1a84009802e002446d8eaf1e0e364c11380991ca90036061800f03ae00340058309267a13c400880130446426c8e680158e96419401140138592003400880850c3602f405a83090016003c0eb80330036005400781d7001a002c18480850c360044019801b05920064049919b0f2220743c987bf0f12) (q (ReplayFast.packedGroup 2 0x20c0618003001203bc0eb800d0646088c8e6823b047a001427880152c350016001823b207608f400480ef03ae00041378223001a002c1f3909b0e9641940029049000e00941a74007801a000c00480ef04de00040eb800b047640ec111823d07ce426c3a59065000a412492b8323239a02e40034009801a) (ReplayFast.packedGroup 1 0x186001400082c90032147c932878f0eb6000c0e640058006368c04981570007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35761 : (runProg 6 (evenMask 217) (s35761,get4 s35761 0) p35761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h12 h28 h38 h42 h68 h76 h84 h86 h88 h94 h104 h106
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35761 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3769,(R (R Z7752 u104 104) u118 118),(R u1 Z4 1)⟩,⟨Z1247,(R Z5231 u84 84),Z1247,Z1247⟩,⟨Z2235,(R (R Z5850 u42 42) u106 106),Z2235,Z2235⟩,⟨(R u63 Z3025 63),(R (R (R Z6841 u4 4) u68 68) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4342 u42 42) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1447,Z5471,Z1447,Z1447⟩,⟨(R Z2396 u106 106),(R (R Z6028 u4 4) u68 68),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3188,(R (R Z6945 u70 70) u85 85),Z3188,Z3188⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u28 28),Z4730,(R (R u12 (R Z591 u4 4) 12) u28 28),(R (R u12 (R Z591 u4 4) 12) u28 28)⟩,⟨Z1774,(R (R Z5632 u42 42) u106 106),Z1774,Z1774⟩,⟨(R u49 Z2597 49),(R Z6472 u28 28),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3323,Z7166,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z768 15),Z4898,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R Z5769 u42 42) u106 106),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2840 127),(R (R Z6738 u4 4) u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3593,(R (R Z7336 u28 28) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R Z7827 u104 104),(R u65 Z34 65)⟩,⟨Z1287,(R Z5266 u84 84),Z1287,Z1287⟩,⟨Z2273,Z5871,Z2273,Z2273⟩,⟨Z3079,(R (R (R Z6861 u4 4) u68 68) u118 118),Z3079,Z3079⟩⟩,⟨⟨Z406,Z4454,Z406,Z406⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5515,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2468,(R Z6104 u82 82),Z2468,Z2468⟩,⟨(R u63 Z3235 63),(R (R (R Z7020 u70 70) u104 104) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z676,(R (R Z4806 u42 42) u106 106),Z676,Z676⟩,⟨Z1817,Z5699,Z1817,Z1817⟩,⟨Z2652,Z6566,Z2652,Z2652⟩,⟨Z3399,(R (R Z7199 u82 82) u85 85),Z3399,Z3399⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z5108 u42 42) u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2025 u104 104),(R (R (R Z5789 u38 38) u42 42) u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2883 u24 24),(R (R (R Z6756 u4 4) u68 68) u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3639,(R (R Z7429 u28 28) u85 85),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 Z1333 94),(R (R (R Z5285 u42 42) u84 84) u106 106),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2321,(R (R (R Z5970 u4 4) u68 68) u85 85),Z2321,Z2321⟩,⟨Z3110,(R (R Z6877 u4 4) u68 68),Z3110,Z3110⟩⟩,⟨⟨(R u12 Z460 12),Z4538,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R Z5544 u42 42) u106 106),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u49 Z2518 49),(R Z6200 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),(R Z7053 u85 85),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4855,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1847,(R (R Z5725 u42 42) u106 106),Z1847,Z1847⟩,⟨Z2687,Z6663,Z2687,Z2687⟩,⟨Z3460,(R (R Z7234 u28 28) u82 82),Z3460,Z3460⟩⟩,⟨⟨(R Z966 u84 84),Z5152,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2083,(R Z5808 u38 38),Z2083,Z2083⟩,⟨(R u113 Z2947 113),(R (R Z6778 u4 4) u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3689,(R (R Z7576 u28 28) u118 118),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z4123 u84 84),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1387,(R Z5308 u84 84),Z1387,Z1387⟩,⟨Z2352,(R (R Z6007 u4 4) u68 68),Z2352,Z2352⟩,⟨(R u63 Z3127 63),(R Z6897 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z4654 u42 42) u106 106),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1712,(R (R Z5569 u42 42) u106 106),Z1712,Z1712⟩,⟨Z2541,Z6290,Z2541,Z2541⟩,⟨(R u63 Z3274 63),Z7104,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4876 u42 42) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1900,Z5750,Z1900,Z1900⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R (R (R Z6719 u4 4) u28 28) u68 68) u70 70),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3524,(R (R (R Z7276 u82 82) u104 104) u118 118),Z3524,Z3524⟩⟩,⟨⟨(R Z1154 u24 24),(R (R Z5177 u42 42) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2189,Z5833,Z2189,Z2189⟩,⟨Z2995,(R (R (R Z6811 u4 4) u68 68) u104 104),Z2995,Z2995⟩,⟨Z3735,(R (R Z7650 u28 28) u118 118),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,Z7767,(R u1 Z18 1)⟩,⟨Z1262,(R (R (R Z5240 u42 42) u84 84) u106 106),Z1262,Z1262⟩,⟨Z2240,Z5854,Z2240,Z2240⟩,⟨(R u127 Z3049 127),(R (R Z6845 u4 4) u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4378,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1471 u30 30),(R (R Z5489 u42 42) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2400 u106 106),(R (R Z6036 u70 70) u82 82),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R Z3201 u30 30),(R (R Z6976 u28 28) u70 70),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z632 15),Z4758,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1789,(R (R Z5656 u42 42) u106 106),Z1789,Z1789⟩,⟨(R u49 Z2610 49),(R Z6480 u28 28),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3327,(R (R Z7173 u82 82) u85 85),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z794 79),(R Z5063 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1978,(R (R Z5773 u42 42) u106 106),Z1978,Z1978⟩,⟨(R u127 Z2849 127),(R (R Z6742 u4 4) u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3613,(R Z7379 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,(R (R Z7832 u104 104) u118 118),(R u1 Z42 1)⟩,⟨Z1298,(R (R (R Z5270 u42 42) u84 84) u106 106),Z1298,Z1298⟩,⟨(R Z2289 u106 106),Z5915,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3094 u28 28),(R (R (R Z6865 u4 4) u68 68) u104 104),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u1 Z426 1),Z4470,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1545 94),(R Z5523 u38 38),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2478,Z6130,Z2478,Z2478⟩,⟨(R u63 Z3241 63),(R (R Z7034 u70 70) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4819 u42 42) u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1821,(R (R Z5710 u42 42) u106 106),Z1821,Z1821⟩,⟨Z2664,Z6583,Z2664,Z2664⟩,⟨Z3420,(R Z7218 u82 82),Z3420,Z3420⟩⟩,⟨⟨Z922,Z5128,Z922,Z922⟩,⟨Z2035,(R (R (R Z5796 u38 38) u42 42) u106 106),Z2035,Z2035⟩,⟨(R u88 Z2903 88),(R (R (R Z6760 u4 4) u68 68) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3645,(R (R Z7461 u85 85) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z194,Z3880,Z194,Z194⟩,⟨Z1356,(R Z5291 u84 84),Z1356,Z1356⟩,⟨Z2329,(R (R (R Z5982 u4 4) u28 28) u68 68),Z2329,Z2329⟩,⟨Z3114,(R (R (R Z6881 u4 4) u68 68) u118 118),Z3114,Z3114⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4561 u42 42) u106 106),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5550,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2525 113),(R Z6215 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3260 127),(R Z7066 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4860,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5733 u42 42) u106 106),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R Z2696 u84 84),Z6678,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3467,(R (R Z7250 u82 82) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R (R (R Z991 u4 4) u24 24) u28 28),(R (R (R Z5158 u38 38) u42 42) u106 106),(R (R (R Z991 u4 4) u24 24) u28 28),(R (R (R Z991 u4 4) u24 24) u28 28)⟩,⟨(R Z2107 u42 42),(R Z5812 u38 38),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2956 113),(R (R (R Z6784 u4 4) u68 68) u85 85),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3694,(R Z7605 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z300,Z4149,Z300,Z300⟩,⟨Z1392,Z5423,Z1392,Z1392⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6013 u4 4) u68 68),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3152 127),(R (R Z6907 u70 70) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4660 u42 42) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5585,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2545 49),(R Z6330 u85 85),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3294 127),(R Z7115 u28 28),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4881,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1907,(R Z5755 u38 38),Z1907,Z1907⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R (R (R Z6724 u4 4) u68 68) u70 70) u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3540,(R (R Z7285 u82 82) u118 118),Z3540,Z3540⟩⟩,⟨⟨Z1174,Z5191,Z1174,Z1174⟩,⟨Z2197,(R (R Z5838 u42 42) u106 106),Z2197,Z2197⟩,⟨Z3006,(R (R Z6817 u4 4) u68 68),Z3006,Z3006⟩,⟨Z3746,(R (R Z7667 u28 28) u104 104),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,(R Z7778 u104 104),(R u65 Z22 65)⟩,⟨Z1271,(R Z5258 u84 84),Z1271,Z1271⟩,⟨Z2250,Z5859,Z2250,Z2250⟩,⟨(R u127 Z3057 127),(R (R Z6850 u4 4) u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z368,(R (R Z4395 u42 42) u106 106),Z368,Z368⟩,⟨Z1492,(R (R Z5493 u42 42) u106 106),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6056 u28 28) u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3215,(R (R Z6981 u28 28) u70 70),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z647 79),(R Z4773 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1799,Z5668,Z1799,Z1799⟩,⟨(R u113 Z2624 113),Z6536,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3375,(R Z7182 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5069 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1998,Z5781,Z1998,Z1998⟩,⟨Z2859,(R (R (R Z6746 u4 4) u68 68) u118 118),Z2859,Z2859⟩,⟨Z3617,(R (R Z7411 u28 28) u85 85),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3855,(R Z7846 u118 118),(R u65 Z70 65)⟩,⟨Z1317,(R (R Z5277 u38 38) u84 84),Z1317,Z1317⟩,⟨(R Z2293 u76 76),(R (R (R Z5956 u4 4) u68 68) u70 70),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3099,(R (R Z6869 u4 4) u68 68),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z441 65),Z4510,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5534,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2501 u104 104),Z6152,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3248 127),(R (R Z7041 u28 28) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4831 u42 42) u106 106),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1829,Z5714,Z1829,Z1829⟩,⟨Z2668,Z6619,Z2668,Z2668⟩,⟨Z3436,(R Z7224 u82 82),Z3436,Z3436⟩⟩,⟨⟨Z937,(R (R Z5141 u42 42) u106 106),Z937,Z937⟩,⟨Z2039,(R (R (R Z5800 u38 38) u42 42) u106 106),Z2039,Z2039⟩,⟨(R u49 Z2920 49),(R (R (R Z6764 u4 4) u68 68) u85 85),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3661,(R (R Z7473 u85 85) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3886,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1366 u28 28),(R (R (R Z5295 u42 42) u84 84) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2340,(R (R Z5995 u4 4) u68 68),Z2340,Z2340⟩,⟨Z3118,(R Z6885 u70 70),Z3118,Z3118⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z4594 u38 38) u42 42) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5558 u38 38),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),(R Z6232 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),(R (R Z7075 u85 85) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4865,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z5737 u42 42) u106 106),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2700,Z6686,Z2700,Z2700⟩,⟨Z3493,(R (R Z7258 u82 82) u104 104),Z3493,Z3493⟩⟩,⟨⟨Z1038,(R (R Z5165 u42 42) u106 106),Z1038,Z1038⟩,⟨Z2122,(R (R Z5818 u42 42) u106 106),Z2122,Z2122⟩,⟨Z2966,(R (R (R Z6788 u4 4) u68 68) u85 85),Z2966,Z2966⟩,⟨Z3703,(R Z7617 u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4182,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1427,Z5444,Z1427,Z1427⟩,⟨Z2378,(R (R Z6019 u4 4) u68 68),Z2378,Z2378⟩,⟨(R u127 Z3163 127),(R Z6919 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4670 u42 42) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1757,Z5598,Z1757,Z1757⟩,⟨(R u49 Z2549 49),Z6430,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3298 127),Z7144,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4885 u42 42) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1918,(R Z5760 u38 38),Z1918,Z1918⟩,⟨Z2806,(R (R (R Z6728 u4 4) u68 68) u70 70),Z2806,Z2806⟩,⟨Z3559,(R Z7291 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z5215 u42 42) u84 84) u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2214,(R (R Z5842 u42 42) u106 106),Z2214,Z2214⟩,⟨(R Z3014 u106 106),(R (R (R (R Z6822 u4 4) u28 28) u68 68) u104 104),(R Z3014 u106 106),(R Z3014 u106 106)⟩,⟨Z3758,(R (R (R Z7671 u28 28) u104 104) u118 118),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R Z7819 u104 104),(R u65 Z28 65)⟩,⟨Z1282,(R Z5262 u84 84),Z1282,Z1282⟩,⟨(R u12 Z2260 12),Z5864,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3068,(R (R (R Z6854 u4 4) u68 68) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R Z377 u24 24),Z4426,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5504,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6080 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3224 u118 118),(R (R Z7016 u70 70) u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4777 u42 42) u84 84) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1812,(R (R Z5689 u42 42) u106 106),Z1812,Z1812⟩,⟨(R u113 Z2635 113),Z6551,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3392,(R Z7187 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5092,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2003,Z5785,Z2003,Z2003⟩,⟨Z2871,(R (R (R Z6751 u4 4) u68 68) u82 82),Z2871,Z2871⟩,⟨Z3632,(R (R Z7424 u28 28) u85 85),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1324,(R (R Z5281 u38 38) u84 84),Z1324,Z1324⟩,⟨Z2303,(R (R (R Z5962 u4 4) u68 68) u82 82),Z2303,Z2303⟩,⟨Z3106,(R (R Z6873 u4 4) u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z450 65),Z4522,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5539,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2505 u104 104),(R Z6172 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3252 127),(R (R Z7046 u82 82) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4850 u38 38),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1840 u4 4),(R Z5719 u38 38),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨Z2679,(R Z6640 u104 104),Z2679,Z2679⟩,⟨Z3452,(R (R Z7230 u28 28) u82 82),Z3452,Z3452⟩⟩,⟨⟨Z961,Z5147,Z961,Z961⟩,⟨Z2049,(R Z5804 u38 38),Z2049,Z2049⟩,⟨(R u49 Z2932 49),(R (R Z6773 u4 4) u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3668,(R Z7569 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z4006,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1375,(R Z5299 u84 84),Z1375,Z1375⟩,⟨Z2345,(R (R Z6000 u4 4) u68 68),Z2345,Z2345⟩,⟨Z3122,(R Z6892 u70 70),Z3122,Z3122⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4606 u38 38),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5565,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2536 113),(R Z6248 u28 28),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),Z7097,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4869 u38 38) u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1894 u38 38),Z5744,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2707 49),(R (R (R (R Z6714 u4 4) u68 68) u70 70) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3500,(R (R Z7272 u82 82) u104 104),Z3500,Z3500⟩⟩,⟨⟨Z1141,(R (R Z5173 u42 42) u106 106),Z1141,Z1141⟩,⟨(R Z2131 u106 106),(R (R Z5822 u42 42) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2987,(R (R (R Z6792 u4 4) u68 68) u85 85),Z2987,Z2987⟩,⟨Z3719,(R (R Z7645 u28 28) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u79 Z328 79),(R (R Z4218 u38 38) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1443 u76 76),Z5461,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2389,(R (R (R Z6024 u4 4) u68 68) u118 118),Z2389,Z2389⟩,⟨Z3175,(R (R Z6933 u70 70) u85 85),Z3175,Z3175⟩⟩,⟨⟨(R u12 (R Z587 u4 4) 12),Z4690,(R u12 (R Z587 u4 4) 12),(R u12 (R Z587 u4 4) 12)⟩,⟨(R Z1762 u106 106),Z5613,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2570 113),Z6448,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3317,(R (R Z7156 u104 104) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4890,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1923,Z5765,Z1923,Z1923⟩,⟨(R u63 Z2824 63),(R (R Z6732 u4 4) u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3572,(R Z7325 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5226 u38 38) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2223,(R (R Z5846 u42 42) u106 106),Z2223,Z2223⟩,⟨Z3018,(R (R (R Z6826 u4 4) u28 28) u68 68),Z3018,Z3018⟩,⟨Z3762,(R Z7682 u28 28),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3771,(R Z7753 u104 104),(R u1 Z8 1)⟩,⟨Z1248,(R Z5232 u84 84),Z1248,Z1248⟩,⟨Z2236,(R (R Z5851 u42 42) u106 106),Z2236,Z2236⟩,⟨(R u63 Z3037 63),(R (R Z6842 u4 4) u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4343 u42 42) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1464,(R (R (R Z5474 u38 38) u42 42) u106 106),Z1464,Z1464⟩,⟨(R Z2397 u106 106),(R Z6031 u70 70),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3194,(R (R Z6964 u70 70) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z618,(R Z4751 u84 84),Z618,Z618⟩,⟨Z1785,(R (R Z5634 u42 42) u106 106),Z1785,Z1785⟩,⟨(R u49 Z2598 49),(R Z6474 u28 28),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3324,(R Z7170 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z786 79),Z4899,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1975 u70 70) u118 118),(R (R Z5770 u42 42) u106 106),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u127 Z2841 127),(R (R Z6739 u4 4) u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3594,Z7376,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z35,Z3832,(R (R Z7828 u104 104) u118 118),Z35⟩,⟨Z1288,(R Z5267 u84 84),Z1288,Z1288⟩,⟨Z2274,Z5872,Z2274,Z2274⟩,⟨Z3082,(R (R Z6862 u4 4) u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z408 1),Z4458,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5517,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2475,Z6106,Z2475,Z2475⟩,⟨(R u63 Z3237 63),(R (R Z7021 u70 70) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z682,Z4815,Z682,Z682⟩,⟨Z1818,Z5705,Z1818,Z1818⟩,⟨Z2659,Z6568,Z2659,Z2659⟩,⟨Z3412,(R (R Z7201 u82 82) u85 85),Z3412,Z3412⟩⟩,⟨⟨Z888,Z5112,Z888,Z888⟩,⟨(R Z2027 u104 104),(R Z5791 u38 38),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2884 u24 24),(R (R (R (R Z6757 u4 4) u68 68) u82 82) u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3641,(R (R Z7430 u28 28) u85 85),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1338 u82 82),(R Z5287 u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2326,(R (R (R Z5972 u4 4) u68 68) u85 85),Z2326,Z2326⟩,⟨Z3111,(R (R Z6878 u4 4) u68 68),Z3111,Z3111⟩⟩,⟨⟨(R u12 Z470 12),Z4542,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),Z5546,(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R u49 Z2519 49),(R Z6203 u82 82),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3257 127),Z7055,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4856,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1852,Z5728,Z1852,Z1852⟩,⟨Z2690,(R Z6668 u118 118),Z2690,Z2690⟩,⟨Z3463,(R (R Z7235 u28 28) u82 82),Z3463,Z3463⟩⟩,⟨⟨(R Z967 u84 84),Z5153,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2095,(R Z5809 u38 38),Z2095,Z2095⟩,⟨(R u113 Z2952 113),(R (R (R Z6780 u4 4) u68 68) u85 85),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3690,Z7596,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z4134,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1388,(R Z5309 u84 84),Z1388,Z1388⟩,⟨Z2358,(R (R Z6009 u4 4) u68 68),Z2358,Z2358⟩,⟨(R u63 Z3128 63),(R Z6898 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z4657 u42 42) u106 106),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5570 u42 42) u106 106),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2542 49),Z6292,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3291 127),(R Z7105 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4878,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1901,Z5751,Z1901,Z1901⟩,⟨Z2755,(R (R (R Z6721 u4 4) u68 68) u70 70),Z2755,Z2755⟩,⟨Z3525,(R (R Z7277 u82 82) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u88 Z1161 88),Z5184,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2191,Z5834,Z2191,Z2191⟩,⟨Z2998,(R (R Z6813 u4 4) u68 68),Z2998,Z2998⟩,⟨Z3739,(R Z7657 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R Z7768 u118 118),(R u65 Z19 65)⟩,⟨Z1264,(R Z5243 u84 84),Z1264,Z1264⟩,⟨Z2241,Z5855,Z2241,Z2241⟩,⟨(R u127 Z3050 127),(R (R (R Z6846 u4 4) u68 68) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z349,Z4379,Z349,Z349⟩,⟨(R u94 Z1479 94),(R (R Z5490 u42 42) u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2401,(R Z6038 u70 70),Z2401,Z2401⟩,⟨Z3209,(R (R Z6977 u28 28) u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4761 u42 42) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1796,Z5664,Z1796,Z1796⟩,⟨(R u113 Z2621 113),(R Z6483 u28 28),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3342,(R Z7175 u82 82),Z3342,Z3342⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5064 u38 38) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1981,Z5775,Z1981,Z1981⟩,⟨(R u127 Z2850 127),(R (R Z6743 u4 4) u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3614,(R (R Z7381 u104 104) u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3848,Z7843,(R u1 Z43 1)⟩,⟨Z1308,(R Z5273 u84 84),Z1308,Z1308⟩,⟨(R (R Z2290 u76 76) u106 106),Z5931,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3095 u28 28),(R (R (R Z6866 u4 4) u68 68) u104 104),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4486 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z5525 u42 42) u106 106),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2479,(R Z6144 u104 104),Z2479,Z2479⟩,⟨(R u63 Z3242 63),(R Z7035 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u94 Z703 94),Z4821,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1823,Z5711,Z1823,Z1823⟩,⟨Z2665,Z6600,Z2665,Z2665⟩,⟨Z3432,(R (R Z7220 u82 82) u104 104),Z3432,Z3432⟩⟩,⟨⟨Z924,(R (R Z5131 u42 42) u106 106),Z924,Z924⟩,⟨Z2036,(R (R (R Z5797 u38 38) u42 42) u106 106),Z2036,Z2036⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R (R Z6761 u4 4) u68 68) u82 82),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3647,(R (R Z7469 u85 85) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3881,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1361,(R (R (R Z5292 u42 42) u84 84) u106 106),Z1361,Z1361⟩,⟨Z2330,(R (R (R Z5984 u4 4) u28 28) u68 68),Z2330,Z2330⟩,⟨Z3115,(R (R Z6882 u4 4) u68 68),Z3115,Z3115⟩⟩,⟨⟨Z491,(R (R Z4563 u42 42) u106 106),Z491,Z491⟩,⟨(R u94 Z1645 94),(R (R (R Z5552 u38 38) u42 42) u106 106),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2526 113),(R Z6216 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),Z7067,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4861 u42 42) u106 106),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z5734 u42 42) u106 106),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R Z2697 u84 84),Z6679,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3488,(R Z7254 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z995 u4 4) u24 24) u28 28),(R Z5160 u38 38),(R (R (R Z995 u4 4) u24 24) u28 28),(R (R (R Z995 u4 4) u24 24) u28 28)⟩,⟨(R Z2108 u42 42),(R Z5813 u38 38),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2958 113),(R (R (R Z6785 u4 4) u68 68) u85 85),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3696,(R Z7612 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4151,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1393,(R (R Z5424 u42 42) u106 106),Z1393,Z1393⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6015 u4 4) u68 68),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3153 127),(R (R (R Z6910 u70 70) u82 82) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4661 u42 42) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1750,Z5587,Z1750,Z1750⟩,⟨(R u49 Z2546 49),Z6410,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3295 127),(R (R Z7116 u28 28) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4882,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1911,(R Z5756 u38 38),Z1911,Z1911⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R (R Z6725 u4 4) u68 68) u70 70),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3542,(R Z7286 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R Z1181 u85 85),(R Z5208 u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2203,(R (R Z5839 u42 42) u106 106),Z2203,Z2203⟩,⟨Z3009,(R (R (R Z6819 u4 4) u28 28) u68 68),Z3009,Z3009⟩,⟨Z3747,(R (R Z7668 u28 28) u104 104),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3814,(R Z7797 u104 104),(R u65 Z24 65)⟩,⟨Z1273,(R (R Z5259 u38 38) u84 84),Z1273,Z1273⟩,⟨(R u12 Z2251 12),Z5860,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u127 Z3061 127),(R (R Z6851 u4 4) u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4398,(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨(R Z1499 u85 85),Z5495,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6062 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3216 94),(R (R Z6994 u70 70) u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4774 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1800,Z5671,Z1800,Z1800⟩,⟨(R u113 Z2632 113),(R Z6544 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3376,(R Z7184 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5070 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1999,Z5782,Z1999,Z1999⟩,⟨Z2860,(R (R Z6747 u4 4) u68 68),Z2860,Z2860⟩,⟨Z3618,(R (R Z7416 u85 85) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u82 82),Z3858,(R Z7849 u118 118),(R (R (R Z87 u68 68) u70 70) u82 82)⟩,⟨Z1318,(R (R (R (R Z5278 u38 38) u42 42) u84 84) u106 106),Z1318,Z1318⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z5958 u4 4) u68 68),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3100,(R (R Z6870 u4 4) u68 68),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z446 65),Z4514,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5535 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2502 u104 104),Z6159,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3249 127),(R Z7043 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z710,Z4834,Z710,Z710⟩,⟨Z1830,Z5715,Z1830,Z1830⟩,⟨Z2670,(R Z6629 u104 104),Z2670,Z2670⟩,⟨Z3437,(R (R Z7225 u82 82) u118 118),Z3437,Z3437⟩⟩,⟨⟨Z940,Z5143,Z940,Z940⟩,⟨Z2040,(R (R (R Z5801 u38 38) u42 42) u106 106),Z2040,Z2040⟩,⟨(R u49 Z2921 49),(R (R (R Z6767 u4 4) u28 28) u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3663,(R Z7479 u85 85),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3923,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1369,(R (R (R Z5296 u42 42) u84 84) u106 106),Z1369,Z1369⟩,⟨Z2342,(R (R Z5996 u4 4) u68 68),Z2342,Z2342⟩,⟨Z3119,(R (R Z6886 u70 70) u85 85),Z3119,Z3119⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z4595 u38 38) u42 42) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5559 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),(R Z6234 u85 85),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),(R Z7079 u85 85),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4866,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,Z5738,Z1871,Z1871⟩,⟨(R u49 Z2701 49),Z6688,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3495,(R Z7262 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R Z1046 u22 22),Z5168,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2125,(R (R Z5819 u42 42) u106 106),Z2125,Z2125⟩,⟨Z2972,(R (R (R Z6789 u4 4) u68 68) u85 85),Z2972,Z2972⟩,⟨Z3704,Z7626,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4186,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1433,(R (R Z5447 u42 42) u106 106),Z1433,Z1433⟩,⟨Z2382,(R (R Z6020 u4 4) u68 68),Z2382,Z2382⟩,⟨(R u127 Z3164 127),(R (R Z6925 u70 70) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4678,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1759 u106 106),(R Z5608 u38 38),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2550 49),Z6431,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3299 127),(R Z7145 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4886 u42 42) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1919,(R (R Z5761 u42 42) u106 106),Z1919,Z1919⟩,⟨(R u63 Z2808 63),(R (R (R (R Z6729 u4 4) u68 68) u70 70) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3560,(R (R Z7292 u82 82) u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R Z5221 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2217,(R (R Z5843 u42 42) u106 106),Z2217,Z2217⟩,⟨(R Z3015 u106 106),(R (R (R Z6823 u4 4) u28 28) u68 68),(R Z3015 u106 106),(R Z3015 u106 106)⟩,⟨Z3759,(R (R Z7672 u28 28) u104 104),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,(R Z7820 u104 104),(R u65 Z29 65)⟩,⟨Z1283,(R Z5263 u84 84),Z1283,Z1283⟩,⟨(R u12 Z2261 12),Z5867,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3071,(R (R Z6855 u4 4) u68 68),Z3071,Z3071⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),Z4438,(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5506,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6082 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3232 63),(R (R Z7017 u70 70) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4778 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1813,(R (R Z5690 u42 42) u106 106),Z1813,Z1813⟩,⟨(R u113 Z2636 113),Z6552,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3394,(R (R Z7189 u82 82) u85 85),Z3394,Z3394⟩⟩,⟨⟨Z878,(R (R Z5095 u42 42) u106 106),Z878,Z878⟩,⟨Z2015,Z5786,Z2015,Z2015⟩,⟨Z2873,(R (R (R (R Z6752 u4 4) u28 28) u68 68) u82 82),Z2873,Z2873⟩,⟨Z3633,(R (R Z7426 u28 28) u85 85),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3863,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R u94 Z1326 94),(R (R Z5282 u38 38) u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2304,(R (R (R Z5963 u4 4) u68 68) u82 82),Z2304,Z2304⟩,⟨Z3107,(R (R Z6874 u4 4) u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4525 u42 42) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5541,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2510 49),(R Z6184 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),(R Z7048 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4851,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1843 u4 4),(R Z5721 u38 38),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2681,(R Z6643 u104 104),Z2681,Z2681⟩,⟨Z3455,(R (R (R Z7231 u28 28) u82 82) u104 104),Z3455,Z3455⟩⟩,⟨⟨Z963,(R Z5148 u38 38),Z963,Z963⟩,⟨Z2050,(R Z5805 u38 38),Z2050,Z2050⟩,⟨(R u113 Z2940 113),(R (R Z6774 u4 4) u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3670,(R (R Z7571 u28 28) u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z249,(R (R Z4022 u42 42) u106 106),Z249,Z249⟩,⟨Z1376,(R Z5302 u84 84),Z1376,Z1376⟩,⟨Z2347,(R (R (R Z6002 u4 4) u68 68) u104 104),Z2347,Z2347⟩,⟨Z3123,(R Z6893 u70 70),Z3123,Z3123⟩⟩,⟨⟨Z512,(R Z4610 u38 38),Z512,Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5566 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),Z6256,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3271 63),Z7098,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4871 u38 38),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1896 u38 38),Z5746,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2719 49),(R (R (R Z6715 u4 4) u68 68) u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3510,(R (R Z7273 u82 82) u104 104),Z3510,Z3510⟩⟩,⟨⟨Z1142,(R (R Z5174 u42 42) u106 106),Z1142,Z1142⟩,⟨(R Z2133 u106 106),Z5824,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2989 u42 42),(R (R (R Z6806 u4 4) u28 28) u68 68),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3722,(R Z7646 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u79 Z331 79),(R (R (R Z4226 u42 42) u84 84) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5464 u38 38),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2390,(R (R Z6025 u4 4) u68 68),Z2390,Z2390⟩,⟨Z3177,(R (R (R Z6934 u28 28) u70 70) u85 85),Z3177,Z3177⟩⟩,⟨⟨(R (R u12 Z588 12) u28 28),Z4714,(R (R u12 Z588 12) u28 28),(R (R u12 Z588 12) u28 28)⟩,⟨(R Z1763 u106 106),(R (R (R Z5618 u38 38) u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2575 113),(R Z6454 u28 28),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3318,(R Z7157 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4891,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1955,Z5766,Z1955,Z1955⟩,⟨(R u63 Z2826 63),(R (R (R Z6733 u4 4) u68 68) u85 85),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3575,Z7328,Z3575,Z3575⟩⟩,⟨⟨Z1235,(R Z5227 u84 84),Z1235,Z1235⟩,⟨Z2224,(R (R Z5847 u42 42) u106 106),Z2224,Z2224⟩,⟨(R u63 Z3019 63),(R (R (R (R Z6827 u4 4) u28 28) u68 68) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3763,(R (R Z7683 u28 28) u118 118),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3773,Z7760,(R u1 Z12 1)⟩,⟨Z1259,(R Z5234 u84 84),Z1259,Z1259⟩,⟨Z2237,(R (R Z5852 u42 42) u106 106),Z2237,Z2237⟩,⟨Z3042,(R (R Z6843 u4 4) u68 68),Z3042,Z3042⟩⟩,⟨⟨(R u79 Z343 79),Z4370,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1469 u30 30),(R (R Z5481 u42 42) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2398,(R Z6032 u70 70),Z2398,Z2398⟩,⟨(R Z3199 u30 30),(R Z6968 u70 70),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z621 15),Z4754,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1786,(R (R Z5635 u42 42) u106 106),Z1786,Z1786⟩,⟨(R u49 Z2607 49),(R Z6475 u28 28),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3325,Z7171,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z788 79),Z4900,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R Z5771 u42 42) u106 106),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2846 127),(R (R Z6740 u4 4) u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3595,(R Z7377 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3842,(R (R Z7830 u104 104) u118 118),(R u1 Z40 1)⟩,⟨Z1296,(R (R Z5268 u38 38) u84 84),Z1296,Z1296⟩,⟨Z2276,(R (R Z5875 u4 4) u68 68),Z2276,Z2276⟩,⟨Z3085,(R (R (R Z6863 u4 4) u68 68) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z414 1),Z4462,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5521,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨Z2476,Z6120,Z2476,Z2476⟩,⟨(R u63 Z3238 63),(R Z7027 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z689,Z4816,Z689,Z689⟩,⟨Z1819,(R Z5708 u38 38),Z1819,Z1819⟩,⟨Z2660,(R Z6576 u104 104),Z2660,Z2660⟩,⟨Z3417,(R (R Z7215 u28 28) u82 82),Z3417,Z3417⟩⟩,⟨⟨(R Z889 u22 22),Z5117,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2028 u104 104),(R Z5792 u38 38),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2885 u24 24),(R (R (R Z6758 u4 4) u68 68) u82 82),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3642,(R (R Z7431 u28 28) u85 85),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1341,(R Z5288 u84 84),Z1341,Z1341⟩,⟨Z2327,(R (R Z5978 u4 4) u68 68),Z2327,Z2327⟩,⟨Z3112,(R (R (R Z6879 u4 4) u68 68) u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u12 Z471 12),Z4546,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R Z1629 u28 28) u30 30),Z5547,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u49 Z2520 49),(R (R Z6207 u82 82) u104 104),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3258 127),Z7058,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4858,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1858,Z5729,Z1858,Z1858⟩,⟨Z2694,Z6674,Z2694,Z2694⟩,⟨Z3464,(R (R (R Z7236 u28 28) u82 82) u118 118),Z3464,Z3464⟩⟩,⟨⟨Z969,Z5154,Z969,Z969⟩,⟨Z2096,(R Z5810 u38 38),Z2096,Z2096⟩,⟨(R u113 Z2953 113),(R (R (R (R Z6781 u4 4) u28 28) u68 68) u85 85),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3691,(R Z7598 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z4138,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1389,(R Z5311 u84 84),Z1389,Z1389⟩,⟨Z2364,(R (R Z6011 u4 4) u68 68),Z2364,Z2364⟩,⟨(R u63 Z3140 63),(R (R Z6901 u70 70) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4658 u42 42) u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1735 u38 38),(R (R Z5571 u42 42) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2543 49),(R (R Z6302 u28 28) u85 85),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3292 127),(R Z7109 u28 28),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4879,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1905,(R Z5753 u38 38),Z1905,Z1905⟩,⟨Z2764,(R (R (R Z6722 u4 4) u68 68) u70 70),Z2764,Z2764⟩,⟨Z3536,(R Z7283 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u88 Z1162 88),Z5187,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2192,Z5835,Z2192,Z2192⟩,⟨Z3002,(R (R Z6815 u4 4) u68 68),Z3002,Z3002⟩,⟨Z3742,(R Z7664 u28 28),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,(R Z7769 u104 104),(R u65 Z20 65)⟩,⟨Z1265,(R Z5248 u84 84),Z1265,Z1265⟩,⟨Z2242,Z5857,Z2242,Z2242⟩,⟨(R u127 Z3051 127),(R (R Z6847 u4 4) u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z353,(R Z4386 u38 38),Z353,Z353⟩,⟨(R u94 Z1480 94),(R (R Z5491 u42 42) u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6040 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3210 94),(R (R Z6979 u28 28) u70 70),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z645 79),Z4764,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1797,(R (R Z5665 u42 42) u106 106),Z1797,Z1797⟩,⟨(R u113 Z2622 113),(R (R Z6486 u28 28) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3345,(R (R Z7176 u28 28) u82 82),Z3345,Z3345⟩⟩,⟨⟨Z811,(R Z5065 u84 84),Z811,Z811⟩,⟨Z1983,Z5777,Z1983,Z1983⟩,⟨(R u127 Z2852 127),(R (R Z6744 u4 4) u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3615,Z7387,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3849,(R Z7844 u118 118),(R u1 Z44 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5274 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R (R Z5954 u4 4) u68 68) u70 70),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z3096 u28 28),(R (R (R (R Z6867 u4 4) u68 68) u104 104) u118 118),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u65 Z437 65),Z4490,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1549 94),Z5532,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2492,Z6150,Z2492,Z2492⟩,⟨(R u63 Z3245 63),(R Z7037 u82 82),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z704,Z4822,Z704,Z704⟩,⟨Z1824,Z5712,Z1824,Z1824⟩,⟨Z2666,Z6608,Z2666,Z2666⟩,⟨Z3433,(R Z7221 u82 82),Z3433,Z3433⟩⟩,⟨⟨Z934,Z5138,Z934,Z934⟩,⟨Z2037,(R (R (R Z5798 u38 38) u42 42) u106 106),Z2037,Z2037⟩,⟨Z2912,(R (R (R (R Z6762 u4 4) u68 68) u82 82) u118 118),Z2912,Z2912⟩,⟨Z3654,(R (R Z7470 u85 85) u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3882,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1362 u28 28),(R (R (R Z5293 u42 42) u84 84) u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2338,(R (R Z5991 u4 4) u68 68),Z2338,Z2338⟩,⟨Z3116,(R (R (R Z6883 u4 4) u68 68) u118 118),Z3116,Z3116⟩⟩,⟨⟨Z502,Z4574,Z502,Z502⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5554 u38 38),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2527 113),(R Z6219 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),(R Z7069 u85 85),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4863,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1868 u68 68),(R (R Z5735 u42 42) u106 106),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R Z2698 u84 84),(R Z6682 u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3489,(R (R Z7255 u82 82) u118 118),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z996 u4 4) u24 24) u28 28),(R Z5161 u38 38),(R (R (R Z996 u4 4) u24 24) u28 28),(R (R (R Z996 u4 4) u24 24) u28 28)⟩,⟨Z2109,(R Z5815 u38 38),Z2109,Z2109⟩,⟨Z2961,(R (R (R (R Z6786 u4 4) u68 68) u85 85) u104 104),Z2961,Z2961⟩,⟨Z3697,(R Z7615 u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u15 Z305 15),(R (R Z4162 u42 42) u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1421,Z5427,Z1421,Z1421⟩,⟨Z2376,(R (R Z6016 u4 4) u68 68),Z2376,Z2376⟩,⟨(R u127 Z3154 127),(R (R Z6912 u70 70) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4662 u42 42) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1751,Z5588,Z1751,Z1751⟩,⟨(R u49 Z2547 49),Z6416,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3296 127),Z7134,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4883 u42 42) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1912,(R Z5757 u38 38),Z1912,Z1912⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z6726 u4 4) u68 68) u70 70),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3543,(R Z7287 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z5211 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2205,(R (R Z5840 u42 42) u106 106),Z2205,Z2205⟩,⟨(R Z3012 u106 106),(R (R (R Z6820 u4 4) u28 28) u68 68),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3749,(R (R Z7669 u28 28) u104 104),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R Z7799 u104 104),(R u65 Z25 65)⟩,⟨Z1274,(R Z5260 u84 84),Z1274,Z1274⟩,⟨(R u12 Z2252 12),Z5862,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u127 Z3062 127),(R (R Z6852 u4 4) u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z375 u4 4),Z4406,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u94 Z1527 94),Z5497,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6068 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3219 94),(R Z7006 u70 70),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4775 u38 38) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1808,(R (R (R Z5673 u38 38) u42 42) u106 106),Z1808,Z1808⟩,⟨(R u113 Z2633 113),Z6546,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3378,(R Z7185 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5071 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2001,Z5783,Z2001,Z2001⟩,⟨Z2862,(R (R (R Z6748 u4 4) u68 68) u82 82),Z2862,Z2862⟩,⟨Z3619,(R Z7420 u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3859,(R Z7852 u118 118),Z88⟩,⟨(R u94 Z1320 94),(R (R Z5279 u38 38) u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2295,(R (R Z5959 u4 4) u68 68),Z2295,Z2295⟩,⟨Z3101,(R (R Z6871 u4 4) u68 68),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z447 65),Z4515,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5537,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2503,Z6168,Z2503,Z2503⟩,⟨(R u127 Z3250 127),(R Z7044 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4842 u42 42) u106 106),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1832,Z5716,Z1832,Z1832⟩,⟨Z2671,(R Z6632 u104 104),Z2671,Z2671⟩,⟨Z3439,(R (R Z7228 u28 28) u82 82),Z3439,Z3439⟩⟩,⟨⟨Z943,Z5144,Z943,Z943⟩,⟨Z2047,(R Z5802 u38 38),Z2047,Z2047⟩,⟨(R u49 Z2927 49),(R (R Z6769 u4 4) u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3665,(R Z7487 u85 85),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z3947 u42 42) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1370,(R (R (R Z5297 u42 42) u84 84) u106 106),Z1370,Z1370⟩,⟨Z2343,(R (R Z5998 u4 4) u68 68),Z2343,Z2343⟩,⟨Z3120,(R Z6888 u70 70),Z3120,Z3120⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z4596 u38 38) u42 42) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5562,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2533 113),Z6242,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3268 63),(R Z7081 u85 85),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4867,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1892 u38 38),Z5739,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2705 49),(R Z6703 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3496,(R Z7264 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R Z1048 u22 22),Z5169,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2128,(R (R Z5820 u42 42) u106 106),Z2128,Z2128⟩,⟨Z2978,(R (R (R Z6790 u4 4) u68 68) u85 85),Z2978,Z2978⟩,⟨Z3706,Z7631,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u15 Z317 15),(R Z4211 u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5454,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2383,(R (R (R Z6022 u4 4) u68 68) u118 118),Z2383,Z2383⟩,⟨(R u127 Z3165 127),(R Z6927 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u12 Z569 12),Z4682,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R Z1760 u106 106),(R (R Z5610 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2551 49),Z6432,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3300 127),(R Z7152 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4887 u42 42) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1920,Z5763,Z1920,Z1920⟩,⟨(R u63 Z2814 63),(R (R (R Z6730 u4 4) u68 68) u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3561,(R Z7294 u85 85),Z3561,Z3561⟩⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R Z5224 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2218,(R (R Z5844 u42 42) u106 106),Z2218,Z2218⟩,⟨(R Z3016 u106 106),(R (R (R Z6824 u4 4) u28 28) u68 68),(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z3760,(R Z7678 u28 28),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3829,(R Z7822 u104 104),(R u65 Z30 65)⟩,⟨Z1285,(R Z5264 u84 84),Z1285,Z1285⟩,⟨(R u12 Z2262 12),Z5869,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3073,(R (R (R Z6856 u4 4) u68 68) u104 104),Z3073,Z3073⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),(R (R Z4442 u42 42) u106 106),(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5513,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2454,(R Z6084 u70 70),Z2454,Z2454⟩,⟨(R u63 Z3233 63),(R (R Z7018 u70 70) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z669,(R Z4780 u84 84),Z669,Z669⟩,⟨Z1814,(R (R Z5692 u42 42) u106 106),Z1814,Z1814⟩,⟨Z2645,Z6559,Z2645,Z2645⟩,⟨Z3395,(R (R (R Z7190 u28 28) u82 82) u85 85),Z3395,Z3395⟩⟩,⟨⟨(R Z885 u22 22),Z5104,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2016,Z5787,Z2016,Z2016⟩,⟨(R Z2881 u24 24),(R (R (R Z6754 u4 4) u68 68) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3635,(R (R (R Z7427 u28 28) u85 85) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 Z1327 94),(R (R Z5283 u38 38) u84 84),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2318,(R (R (R Z5964 u4 4) u68 68) u82 82),Z2318,Z2318⟩,⟨Z3108,(R (R Z6875 u4 4) u68 68),Z3108,Z3108⟩⟩,⟨⟨Z455,(R (R Z4526 u42 42) u106 106),Z455,Z455⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5542 u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2511 49),(R Z6194 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),(R Z7050 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4852 u42 42) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1844 u4 4),(R Z5722 u38 38),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2684,Z6655,Z2684,Z2684⟩,⟨Z3456,(R (R Z7232 u28 28) u82 82),Z3456,Z3456⟩⟩,⟨⟨(R Z964 u84 84),Z5149,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2051 u38 38),(R Z5806 u38 38),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u113 Z2943 113),(R (R Z6775 u4 4) u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3680,(R Z7574 u28 28),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z258,Z4042,Z258,Z258⟩,⟨Z1381,(R Z5303 u84 84),Z1381,Z1381⟩,⟨Z2348,(R (R (R Z6003 u4 4) u68 68) u104 104),Z2348,Z2348⟩,⟨Z3124,(R (R Z6894 u70 70) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z4622 u42 42) u106 106),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5567 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),Z6270,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3272 63),(R Z7100 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4872 u38 38),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1897,Z5747,Z1897,Z1897⟩,⟨(R u113 Z2738 113),(R (R (R (R Z6716 u4 4) u68 68) u70 70) u85 85),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3517,(R (R Z7274 u82 82) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R Z1151 u24 24),(R (R Z5175 u42 42) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2134 u106 106),Z5828,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2990 u42 42),(R (R Z6808 u4 4) u68 68),(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3729,(R Z7647 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z4251 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5465,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2394,(R (R Z6026 u4 4) u68 68),Z2394,Z2394⟩,⟨Z3182,(R (R Z6941 u70 70) u85 85),Z3182,Z3182⟩⟩,⟨⟨(R (R u12 (R Z589 u4 4) 12) u28 28),Z4722,(R (R u12 (R Z589 u4 4) 12) u28 28),(R (R u12 (R Z589 u4 4) 12) u28 28)⟩,⟨Z1765,(R Z5621 u38 38),Z1765,Z1765⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6460 u28 28),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3320,Z7160,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z766 15),Z4892,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5767,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z2834 127),(R (R Z6735 u4 4) u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3589,(R Z7330 u118 118),Z3589,Z3589⟩⟩,⟨⟨Z1236,(R (R (R Z5228 u42 42) u84 84) u106 106),Z1236,Z1236⟩,⟨Z2229,(R (R Z5848 u42 42) u106 106),Z2229,Z2229⟩,⟨(R u63 Z3023 63),(R (R (R Z6828 u4 4) u28 28) u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3764,(R Z7684 u28 28),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3774,(R Z7766 u118 118),(R u1 Z16 1)⟩,⟨Z1261,(R Z5236 u84 84),Z1261,Z1261⟩,⟨Z2238,Z5853,Z2238,Z2238⟩,⟨(R u127 Z3045 127),(R (R Z6844 u4 4) u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4377,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1470 u30 30),(R (R Z5488 u42 42) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2399 u106 106),(R (R Z6035 u70 70) u82 82),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R Z3200 u30 30),(R (R Z6972 u28 28) u70 70),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z622 15),Z4757,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1788,Z5653,Z1788,Z1788⟩,⟨(R u49 Z2609 49),(R Z6476 u28 28),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3326,(R Z7172 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z793 79),Z4901,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1977,(R (R Z5772 u42 42) u106 106),Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R (R (R Z6741 u4 4) u68 68) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3596,(R Z7378 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3845,(R Z7831 u104 104),(R u1 Z41 1)⟩,⟨Z1297,(R Z5269 u84 84),Z1297,Z1297⟩,⟨Z2285,Z5883,Z2285,Z2285⟩,⟨(R Z3093 u28 28),(R (R (R Z6864 u4 4) u68 68) u104 104),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u1 Z415 1),Z4466,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5522,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨Z2477,(R Z6124 u28 28),Z2477,Z2477⟩,⟨(R u63 Z3239 63),(R Z7028 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4818,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1820,Z5709,Z1820,Z1820⟩,⟨Z2663,Z6579,Z2663,Z2663⟩,⟨Z3418,(R Z7217 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z917,(R (R Z5120 u42 42) u106 106),Z917,Z917⟩,⟨Z2029,(R Z5793 u38 38),Z2029,Z2029⟩,⟨(R u88 Z2892 88),(R (R (R Z6759 u4 4) u68 68) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3644,(R (R Z7433 u28 28) u85 85),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3879,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1355,(R Z5289 u84 84),Z1355,Z1355⟩,⟨Z2328,(R (R Z5980 u4 4) u68 68),Z2328,Z2328⟩,⟨Z3113,(R (R Z6880 u4 4) u68 68),Z3113,Z3113⟩⟩,⟨⟨(R u12 Z473 12),Z4550,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5548,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2524 49),(R Z6214 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),Z7064,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4859 u38 38),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1865 u104 104),(R (R Z5732 u42 42) u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2695 u84 84),Z6676,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3465,(R (R Z7237 u28 28) u82 82),Z3465,Z3465⟩⟩,⟨⟨Z974,Z5155,Z974,Z974⟩,⟨(R Z2104 u42 42),(R Z5811 u38 38),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2955 113),(R (R (R Z6783 u4 4) u68 68) u85 85),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3692,Z7604,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),Z4146,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1390,(R Z5312 u84 84),Z1390,Z1390⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6012 u4 4) u68 68),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3151 127),(R (R (R Z6905 u28 28) u70 70) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4659 u42 42) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1736 u42 42),Z5581,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2544 49),(R Z6310 u85 85),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3293 127),(R (R Z7111 u28 28) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4880,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1906,(R (R (R Z5754 u38 38) u42 42) u106 106),Z1906,Z1906⟩,⟨(R Z2775 u22 22),(R (R (R Z6723 u4 4) u68 68) u70 70),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3539,(R Z7284 u82 82),Z3539,Z3539⟩⟩,⟨⟨(R u88 Z1165 88),Z5190,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2193,Z5836,Z2193,Z2193⟩,⟨Z3004,(R (R (R Z6816 u4 4) u68 68) u118 118),Z3004,Z3004⟩,⟨Z3745,(R (R Z7665 u28 28) u118 118),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,(R Z7776 u104 104),(R u65 Z21 65)⟩,⟨Z1268,(R Z5254 u84 84),Z1268,Z1268⟩,⟨(R u12 Z2249 12),Z5858,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u127 Z3056 127),(R (R (R Z6849 u4 4) u68 68) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z357,Z4390,Z357,Z357⟩,⟨(R u94 Z1483 94),(R (R Z5492 u42 42) u106 106),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6052 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3213 94),(R (R (R Z6980 u28 28) u70 70) u118 118),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4772 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1798,Z5666,Z1798,Z1798⟩,⟨(R u113 Z2623 113),Z6535,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3372,(R (R Z7181 u82 82) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5066 u42 42) u84 84) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1993,Z5779,Z1993,Z1993⟩,⟨Z2855,(R (R Z6745 u4 4) u68 68),Z2855,Z2855⟩,⟨Z3616,(R Z7397 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,Z7845,(R u1 Z45 1)⟩,⟨(R u94 Z1315 94),(R Z5276 u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R (R Z5955 u4 4) u68 68) u70 70),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3097 u28 28),(R (R (R Z6868 u4 4) u68 68) u104 104),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u65 Z440 65),Z4506,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5533 u38 38),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2493,Z6151,Z2493,Z2493⟩,⟨(R u63 Z3247 63),(R (R Z7038 u82 82) u85 85),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u94 Z707 94),Z4823,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1826,Z5713,Z1826,Z1826⟩,⟨Z2667,Z6612,Z2667,Z2667⟩,⟨Z3434,(R Z7222 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z936,Z5140,Z936,Z936⟩,⟨Z2038,(R (R (R Z5799 u38 38) u42 42) u106 106),Z2038,Z2038⟩,⟨(R u49 Z2914 49),(R (R (R Z6763 u4 4) u68 68) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3656,(R (R Z7471 u85 85) u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3885,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1364 u28 28),(R (R (R Z5294 u42 42) u84 84) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2339,(R (R Z5992 u4 4) u68 68),Z2339,Z2339⟩,⟨Z3117,(R (R Z6884 u70 70) u82 82),Z3117,Z3117⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4593 u38 38) u42 42) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u88 Z1649 88),(R Z5555 u38 38),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2529 113),(R (R Z6227 u82 82) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),(R (R Z7070 u28 28) u85 85),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4864,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5736 u42 42) u106 106),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R Z2699 u84 84),(R Z6684 u118 118),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3491,(R Z7256 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z1037,(R Z5164 u38 38),Z1037,Z1037⟩,⟨Z2121,(R (R Z5817 u42 42) u106 106),Z2121,Z2121⟩,⟨Z2965,(R (R (R Z6787 u4 4) u68 68) u85 85),Z2965,Z2965⟩,⟨Z3701,(R (R Z7616 u104 104) u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4166,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1424,(R (R Z5436 u42 42) u106 106),Z1424,Z1424⟩,⟨Z2377,(R (R Z6018 u4 4) u68 68),Z2377,Z2377⟩,⟨(R u127 Z3162 127),(R (R Z6914 u70 70) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4663 u42 42) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1754,(R (R Z5591 u42 42) u106 106),Z1754,Z1754⟩,⟨(R u49 Z2548 49),Z6428,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3297 127),Z7136,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z4884 u42 42) u106 106),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1913,(R Z5758 u38 38),Z1913,Z1913⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R (R Z6727 u4 4) u68 68) u70 70),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3553,(R (R Z7290 u82 82) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z5214 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2212,(R (R Z5841 u42 42) u106 106),Z2212,Z2212⟩,⟨Z3013,(R (R (R Z6821 u4 4) u28 28) u68 68),Z3013,Z3013⟩,⟨Z3756,(R (R Z7670 u28 28) u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,Z7809,(R u65 Z26 65)⟩,⟨Z1277,(R (R (R Z5261 u42 42) u84 84) u106 106),Z1277,Z1277⟩,⟨Z2259,Z5863,Z2259,Z2259⟩,⟨(R u127 Z3063 127),(R (R Z6853 u4 4) u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),Z4422,(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5503,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6076 u70 70) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3222 94),(R Z7013 u70 70),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4776 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1809,(R (R Z5680 u42 42) u106 106),Z1809,Z1809⟩,⟨(R u113 Z2634 113),Z6548,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3380,(R (R Z7186 u82 82) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5091,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2002,Z5784,Z2002,Z2002⟩,⟨Z2870,(R (R (R (R Z6749 u4 4) u68 68) u82 82) u85 85),Z2870,Z2870⟩,⟨Z3620,(R Z7422 u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3860,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 Z1321 94),(R (R Z5280 u38 38) u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2300,(R (R Z5960 u4 4) u68 68),Z2300,Z2300⟩,⟨Z3105,(R (R (R Z6872 u4 4) u68 68) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z449 65),(R Z4518 u38 38),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5538,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2504 u104 104),(R Z6170 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3251 127),(R Z7045 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4849,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1835,(R (R (R Z5718 u38 38) u42 42) u106 106),Z1835,Z1835⟩,⟨Z2678,(R Z6636 u104 104),Z2678,Z2678⟩,⟨Z3451,(R (R Z7229 u28 28) u82 82),Z3451,Z3451⟩⟩,⟨⟨Z960,Z5145,Z960,Z960⟩,⟨Z2048,(R Z5803 u38 38),Z2048,Z2048⟩,⟨(R u49 Z2929 49),(R (R (R Z6772 u4 4) u68 68) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3666,(R Z7568 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3978,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1371,(R Z5298 u84 84),Z1371,Z1371⟩,⟨Z2344,(R (R Z5999 u4 4) u68 68),Z2344,Z2344⟩,⟨Z3121,(R (R Z6889 u28 28) u70 70),Z3121,Z3121⟩⟩,⟨⟨(R Z510 u106 106),(R Z4602 u38 38),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5563,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),(R Z6246 u28 28),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),(R Z7095 u28 28),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4868 u38 38),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1893 u38 38),Z5743,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2706 49),(R (R (R Z6713 u4 4) u68 68) u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3498,(R Z7269 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z1129,(R (R Z5172 u42 42) u106 106),Z1129,Z1129⟩,⟨(R Z2130 u106 106),(R (R Z5821 u42 42) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2986 u42 42),(R (R (R (R Z6791 u4 4) u68 68) u85 85) u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3716,(R Z7632 u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z4214 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1442 u84 84),(R (R Z5457 u42 42) u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2388,(R (R (R Z6023 u4 4) u68 68) u118 118),Z2388,Z2388⟩,⟨(R u127 Z3166 127),(R Z6931 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u28 28),Z4686,(R (R u12 (R Z586 u4 4) 12) u28 28),(R (R u12 (R Z586 u4 4) 12) u28 28)⟩,⟨Z1761,Z5611,Z1761,Z1761⟩,⟨(R u113 Z2569 113),Z6439,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3316,(R Z7154 u104 104),Z3316,Z3316⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z4888 u42 42) u106 106),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1922,Z5764,Z1922,Z1922⟩,⟨(R u63 Z2815 63),(R (R (R Z6731 u4 4) u68 68) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3566,(R Z7306 u85 85),Z3566,Z3566⟩⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R Z5225 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2219,(R (R Z5845 u42 42) u106 106),Z2219,Z2219⟩,⟨(R Z3017 u106 106),(R (R (R Z6825 u4 4) u28 28) u68 68),(R Z3017 u106 106),(R Z3017 u106 106)⟩,⟨Z3761,(R (R Z7680 u28 28) u118 118),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R Z7824 u104 104),(R u65 Z31 65)⟩,⟨Z1286,(R Z5265 u84 84),Z1286,Z1286⟩,⟨(R Z2263 u42 42),Z5870,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3074,(R (R Z6858 u4 4) u68 68),Z3074,Z3074⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),Z4446,(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R Z5514 u42 42) u106 106),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2465,(R Z6100 u70 70),Z2465,Z2465⟩,⟨(R u63 Z3234 63),(R (R Z7019 u70 70) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z671,(R Z4783 u84 84),Z671,Z671⟩,⟨Z1815,Z5698,Z1815,Z1815⟩,⟨Z2647,(R Z6562 u118 118),Z2647,Z2647⟩,⟨Z3397,(R (R (R Z7195 u82 82) u85 85) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R Z886 u22 22),Z5105,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z2024 u104 104),Z5788,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2882 u24 24),(R (R (R Z6755 u4 4) u68 68) u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3637,(R (R Z7428 u28 28) u85 85),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1330,(R (R Z5284 u38 38) u84 84),Z1330,Z1330⟩,⟨Z2319,(R (R Z5968 u4 4) u68 68),Z2319,Z2319⟩,⟨Z3109,(R (R (R Z6876 u4 4) u68 68) u118 118),Z3109,Z3109⟩⟩,⟨⟨Z459,Z4530,Z459,Z459⟩,⟨Z1606,Z5543,Z1606,Z1606⟩,⟨(R u49 Z2514 49),(R Z6199 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3255 127),(R (R Z7051 u82 82) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4854,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1846,(R Z5724 u38 38),Z1846,Z1846⟩,⟨Z2685,Z6660,Z2685,Z2685⟩,⟨Z3458,(R (R Z7233 u28 28) u82 82),Z3458,Z3458⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z5150 u42 42) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2052 u38 38),(R Z5807 u38 38),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u113 Z2946 113),(R (R (R Z6777 u4 4) u68 68) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3686,(R Z7575 u28 28),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4046,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1382,(R Z5307 u84 84),Z1382,Z1382⟩,⟨Z2351,(R (R (R Z6004 u4 4) u68 68) u104 104),Z2351,Z2351⟩,⟨(R u63 Z3125 63),(R Z6895 u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z4650 u42 42) u106 106),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5568 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6286 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3273 63),Z7102,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4873 u38 38),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1899,Z5748,Z1899,Z1899⟩,⟨(R u113 Z2743 113),(R (R (R Z6718 u4 4) u68 68) u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3522,(R (R Z7275 u82 82) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R Z1153 u24 24),(R (R Z5176 u42 42) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2135,Z5832,Z2135,Z2135⟩,⟨Z2992,(R (R Z6809 u4 4) u68 68),Z2992,Z2992⟩,⟨Z3733,(R Z7648 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u79 Z335 79),(R (R Z4341 u42 42) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5466 u42 42) u106 106),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R Z2395 u106 106),(R (R Z6027 u4 4) u68 68),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3183,(R (R Z6943 u70 70) u85 85),Z3183,Z3183⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u28 28),Z4726,(R (R u12 (R Z590 u4 4) 12) u28 28),(R (R u12 (R Z590 u4 4) 12) u28 28)⟩,⟨Z1770,Z5628,Z1770,Z1770⟩,⟨Z2594,(R (R Z6468 u28 28) u104 104),Z2594,Z2594⟩,⟨Z3321,Z7163,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z767 15),Z4894,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R Z5768 u42 42) u106 106),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2837 127),(R (R (R Z6736 u4 4) u28 28) u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3591,Z7331,Z3591,Z3591⟩⟩,⟨⟨Z1242,(R Z5229 u84 84),Z1242,Z1242⟩,⟨Z2230,(R (R Z5849 u42 42) u106 106),Z2230,Z2230⟩,⟨(R u63 Z3024 63),(R (R Z6839 u4 4) u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3765,(R (R Z7687 u28 28) u118 118),Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35761 ok35761)
