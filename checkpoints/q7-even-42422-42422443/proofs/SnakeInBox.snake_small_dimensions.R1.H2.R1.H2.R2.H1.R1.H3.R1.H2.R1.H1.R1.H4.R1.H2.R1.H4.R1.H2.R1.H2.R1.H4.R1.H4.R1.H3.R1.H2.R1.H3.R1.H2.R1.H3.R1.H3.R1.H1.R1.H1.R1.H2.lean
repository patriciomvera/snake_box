import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s20978 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1135014320695902262) (lf 90119) (lf 90119)) (node (lf 417827) (lf 1116992771199516724) (lf 417827) (lf 417827)) (node (lf 63228026200147) (lf 7231862344203410636812) (lf 63228026200147) (lf 63228026200147)) (node (lf 3408145) (lf 882806689014251576) (lf 3408145) (lf 3408145))) (node (node (lf 79790579942186610048679940) (lf 783705505637187600) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745452199) (lf 860285395295158292) (lf 11745452199) (lf 11745452199)) (node (lf 1827035) (lf 7453223277486374420500) (lf 1827035) (lf 1827035)) (node (lf 3506497) (lf 111057923014730) (lf 3506497) (lf 3506497))) (node (node (lf 88520417976457) (lf 1116978477548240924) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524816023605) (lf 1098993770618060882) (lf 66524816023605) (lf 66524816023605)) (node (lf 137454725709994) (lf 81371109064724) (lf 137454725709994) (lf 137454725709994)) (lf 3375485)) (node (node (lf 12550643867) (lf 1117005965339246632) (lf 12550643867) (lf 12550643867)) (node (lf 125907840311429) (lf 7231925392399170682888) (lf 125907840311429) (lf 125907840311429)) (node (lf 136905641107641) (lf 9002812839971183280166) (lf 136905641107641) (lf 136905641107641)) (lf 102265520603176))) (node (node (node (lf 1335443) (lf 105564055797824) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 119853210615860) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 972870987395973132) (lf 1761367) (lf 1761367)) (node (lf 3391773) (lf 101162318364728) (lf 3391773) (lf 3391773))) (node (node (lf 11476770955) (lf 100059182333976) (lf 11476770955) (lf 11476770955)) (node (lf 92487031319405306755432466) (lf 882810541331480612) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1876163) (lf 9002776801278559600660) (lf 1876163) (lf 1876163)) (lf 3408207)) (node (node (lf 12013707411) (lf 864776895999770652) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909034) (lf 7453115184498247565320) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16846332147) (lf 972870989006585892) (lf 16846332147) (lf 16846332147)) (lf 107212047712272)) (node (node (lf 10537361557) (lf 102258474123308) (lf 10537361557) (lf 10537361557)) (node (lf 7047012421) (lf 9002839845076273135624) (lf 7047012421) (lf 7047012421)) (node (lf 16846250171) (lf 91266713714726) (lf 16846250171) (lf 16846250171)) (lf 95662008287276))) (node (node (node (lf 11074084997) (lf 1135026963804553306) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174565) (lf 1135019264605585484) (lf 31338833174565) (lf 31338833174565)) (node (lf 16644776150) (lf 990899679556829196) (lf 16644776150) (lf 16644776150)) (node (lf 3211559) (lf 120960776175684) (lf 3211559) (lf 3211559))) (node (node (lf 81000834017446539126980612) (lf 136347495268376) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987297813) (lf 120959098241066) (lf 64324987297813) (lf 64324987297813)) (node (lf 7047258149) (lf 990893083023835156) (lf 7047258149) (lf 7047258149)) (lf 3539291)) (node (node (lf 83418980840616371454885892) (lf 136347495268392) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16980123805) (lf 990873291008933896) (lf 16980123805) (lf 16980123805)) (node (lf 112434528969722038816768052) (lf 828752498637864996) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 13086556184)) (node (node (lf 221207) (lf 981890277923356716) (lf 221207) (lf 221207)) (node (lf 8634004080183119200394) (lf 909801898767892488) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1056879) (lf 945849387216158762) (lf 1056879) (lf 1056879)) (lf 136352529055788))) (node (node (node (lf 10134560903) (lf 702640712344371216) (lf 10134560903) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 860268902083624972) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9224371956933029675162) (lf 120960775716876) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277107) (lf 1098997069622706246) (lf 3277107) (lf 3277107))) (node (node (lf 5301985295) (lf 105558753935384) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 891820491177246788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6912794663) (lf 9002902902068126203924) (lf 6912794663) (lf 6912794663)) (lf 3244397)) (node (node (lf 963870385950048390) (lf 100061195714600) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11806492703664705568800) (lf 6789149491433807593480) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712130743) (lf 909817291662245924) (lf 16712130743) (lf 16712130743)) (lf 107212853116956)) (node (node (lf 2214830097) (lf 927837185984856110) (lf 2214830097) (lf 2214830097)) (node (lf 14832738445) (lf 6124985642184786214924) (lf 14832738445) (lf 14832738445)) (node (lf 3187075) (lf 9002902918560800620594) (lf 3187075) (lf 3187075)) (lf 107214597963828)))) (node (node (node (node (lf 1106053) (lf 102265520816186) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 927847081589604404) (lf 1466531) (lf 1466531)) (node (lf 102158438002440724053245970) (lf 990882087370522636) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 3178773) (lf 9002902921859335503928) (lf 3178773) (lf 3178773))) (node (node (lf 9195012228) (lf 7527136352371890192400) (lf 9195012228) (lf 9195012228)) (node (lf 1581231) (lf 1004413777510744084) (lf 1581231) (lf 1581231)) (node (lf 193520556818464) (lf 738671709997269012) (lf 193520556818464) (lf 193520556818464)) (node (lf 3227973) (lf 120960372801618) (lf 3227973) (lf 3227973))) (node (node (lf 10805715085) (lf 864776894657429532) (lf 10805715085) (lf 10805715085)) (node (lf 35737953443865) (lf 14765514856) (lf 35737953443865) (lf 35737953443865)) (node (lf 68726792233005) (lf 6567788577942053109796) (lf 68726792233005) (lf 68726792233005)) (lf 3506557)) (node (node (lf 14698373275) (lf 1117012562409111592) (lf 14698373275) (lf 14698373275)) (node (lf 125357547602052) (lf 972875385174114312) (lf 125357547602052) (lf 125357547602052)) (node (lf 136905708208312) (lf 7748515307749944885286) (lf 136905708208312) (lf 136905708208312)) (lf 112163272884264))) (node (node (node (lf 872488965) (lf 1135014321366990912) (lf 872488965) (lf 872488965)) (node (lf 30239724199943) (lf 7527136373262611120182) (lf 30239724199943) (lf 30239724199943)) (node (lf 135804250415315) (lf 801717706465624076) (lf 135804250415315) (lf 135804250415315)) (node (lf 3522845) (lf 7748524331441874059332) (lf 3522845) (lf 3522845))) (node (node (lf 11476885643) (lf 5637472280) (lf 11476885643) (lf 11476885643)) (node (lf 1089971177395601554) (lf 90167202013220) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1892547) (lf 7453286327881157722132) (lf 1892547) (lf 1892547)) (lf 3162451)) (node (node (lf 12013756563) (lf 9298077833243826683932) (lf 12013756563) (lf 12013756563)) (node (lf 12550824091) (lf 630578721870413832) (lf 12550824091) (lf 12550824091)) (node (lf 16577880243) (lf 7231925407792333471780) (lf 16577880243) (lf 16577880243)) (lf 89619861766160)) (node (node (lf 10805813397) (lf 6442876972) (lf 10805813397) (lf 10805813397)) (node (lf 180326886834184) (lf 990899679288393736) (lf 180326886834184) (lf 180326886834184)) (node (lf 68727732084845) (lf 7231952432688632627242) (lf 68727732084845) (lf 68727732084845)) (lf 100066497314860))) (node (node (node (lf 13221601413) (lf 79167521751056) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999399) (lf 860268901815189512) (lf 57728185999399) (lf 57728185999399)) (node (lf 50033349713947) (lf 972886380558991372) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162411) (lf 120959433277508) (lf 3162411) (lf 3162411))) (node (node (lf 112710479093893) (lf 105557411659800) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424633258023) (lf 1004410480989077554) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852564549) (lf 7305793440084505690132) (lf 7852564549) (lf 7852564549)) (lf 3440993)) (node (node (lf 10000416900) (lf 1116988373152940072) (lf 10000416900) (lf 10000416900)) (node (lf 138551351525532) (lf 6125057697579801018376) (lf 138551351525532) (lf 138551351525532)) (node (lf 1135043461982863588) (lf 990899681167441956) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 13086654488)) (node (node (lf 86441664369572614215221262) (lf 112155823800364) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59928551710789) (lf 945830695518486536) (lf 59928551710789) (lf 59928551710789)) (node (lf 115457138689183988937637950) (lf 1098971775352274986) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 819750800632234030))) (node (node (node (lf 13355835527) (lf 819734300642836496) (lf 13355835527) (lf 13355835527)) (node (lf 1053937981793255562) (lf 860285394758287372) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121510733389981) (lf 120955675148300) (lf 121510733389981) (lf 121510733389981)) (node (lf 3408183) (lf 1098987168515031110) (lf 3408183) (lf 3408183))) (node (node (lf 13892968591) (lf 112156629106712) (lf 13892968591) (lf 13892968591)) (node (lf 35737953558581) (lf 122610043617348) (lf 35737953558581) (lf 35737953558581)) (node (lf 135255433986214) (lf 909808495837659156) (lf 135255433986214) (lf 135255433986214)) (lf 3178869)) (node (node (lf 10330428900450345598996) (lf 1135007169977434152) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1597507) (lf 972868788104249352) (lf 1597507) (lf 1597507)) (node (lf 9150697582724241866934) (lf 945846088681275428) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 878307490923020316)) (node (node (lf 4362346521) (lf 819750795330633774) (lf 4362346521) (lf 4362346521)) (node (lf 12322920488879339945998) (lf 7231790286609372577804) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 3252619) (lf 9002920932959310135346) (lf 3252619) (lf 3252619)) (lf 5637570595)))) (node (node (node (node (lf 1597573) (lf 918841539252813888) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044227608610) (lf 1116998268757737524) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1089990970954113218) (lf 6272640659568023879692) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 3375385) (lf 9002920936257845018680) (lf 3375385) (lf 3375385))) (node (node (lf 2885787659) (lf 85764591550488) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 122605479460884) (lf 1466419) (lf 1466419)) (node (lf 876645) (lf 7748380189865518874644) (lf 876645) (lf 876645)) (node (lf 3162439) (lf 14765719656) (lf 3162439) (lf 3162439))) (node (node (lf 1319057) (lf 1116978477548273692) (lf 1319057) (lf 1319057)) (node (lf 136902151184567) (lf 134155384815724) (lf 136902151184567) (lf 136902151184567)) (node (lf 110016824868412175078228012) (lf 990883188492779556) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3506559)) (node (node (lf 18143888187405) (lf 95661001654316) (lf 18143888187405) (lf 18143888187405)) (node (lf 6912925767) (lf 7231952413996934955016) (lf 6912925767) (lf 6912925767)) (node (lf 8255135803) (lf 891803992664358950) (lf 8255135803) (lf 8255135803)) (lf 13086916648))) (node (node (node (lf 1409392645) (lf 113260637192270) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 9150503894947532996662) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 135804116164807) (lf 7453313345080875483148) (lf 135804116164807) (lf 135804116164807)) (node (lf 3522847) (lf 891820485607211076) (lf 3522847) (lf 3522847))) (node (node (lf 1155085) (lf 136347495235608) (lf 1155085) (lf 1155085)) (node (lf 31339638579221) (lf 882810541465698342) (lf 31339638579221) (lf 31339638579221)) (node (lf 1925283) (lf 801722104512135188) (lf 1925283) (lf 1925283)) (lf 3342675)) (node (node (lf 29139004465171) (lf 100059182366760) (lf 29139004465171) (lf 29139004465171)) (node (lf 16845856923) (lf 6272559592575707807752) (lf 16845856923) (lf 16845856923)) (node (lf 68727329415221) (lf 801730900605157412) (lf 68727329415221) (lf 68727329415221)) (lf 864780748316999696)) (node (node (lf 10537312397) (lf 918834384642424876) (lf 10537312397) (lf 10537312397)) (node (lf 50033081278475) (lf 7453376393276635529224) (lf 50033081278475) (lf 50033081278475)) (node (lf 1711438235534524524) (lf 828755797172748330) (lf 1711438235534524524) (lf 1711438235534524524)) (lf 113260637044780))) (node (node (node (lf 7231862348606289805445) (lf 918813493921251344) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 882810539452432392) (lf 57727112224777) (lf 57727112224777)) (node (lf 138003542139091) (lf 9002902897670079692812) (lf 138003542139091) (lf 138003542139091)) (node (lf 3391789) (lf 1098986069003436100) (lf 3391789) (lf 3391789))) (node (node (lf 918820095555379338) (lf 136347495333912) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135802102669491) (lf 105015306682418) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443547813) (lf 882786897804951572) (lf 16443547813) (lf 16443547813)) (lf 3539297)) (node (node (lf 3691192343) (lf 113254932578344) (lf 3691192343) (lf 3691192343)) (node (lf 516155) (lf 7231862342004387381256) (lf 516155) (lf 516155)) (node (lf 138555110105316) (lf 7453376408669798318116) (lf 138555110105316) (lf 138555110105316)) (lf 113260637044760)) (node (node (lf 1269911) (lf 1117004865827602476) (lf 1269911) (lf 1269911)) (node (lf 13758980293) (lf 118756383490056) (lf 13758980293) (lf 13758980293)) (node (lf 137455464071358) (lf 972885283597484082) (lf 137455464071358) (lf 137455464071358)) (lf 95668451049518))) (node (node (node (lf 1122313) (lf 79171279978512) (lf 1122313) (lf 1122313)) (node (lf 59926403964965) (lf 909832137485139980) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510666272924) (lf 1098955282677825548) (lf 121510666272924) (lf 121510666272924)) (node (lf 3359035) (lf 9002956974950468698186) (lf 3359035) (lf 3359035))) (node (node (lf 10035172900632860393480) (lf 6443139096) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558569) (lf 1098986074036666436) (lf 35737953558569) (lf 35737953558569)) (node (lf 13282196222757368004648) (lf 9002956945263654748180) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3252619)) (node (node (lf 1269787) (lf 105558753935400) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 9002758780282980319240) (lf 680003) (lf 680003)) (node (lf 66528306077753) (lf 118758262538276) (lf 66528306077753) (lf 66528306077753)) (lf 89620667432988)) (node (node (lf 6510092321) (lf 927837186387722286) (lf 6510092321) (lf 6510092321)) (node (lf 13893165199) (lf 990873291277369356) (lf 13893165199) (lf 13893165199)) (node (lf 3318163) (lf 120958225285170) (lf 3318163) (lf 3318163)) (lf 13087014964)))) (node (node (node (node (lf 1597575) (lf 963875884313002048) (lf 1597575) (lf 1597575)) (node (lf 11074289796) (lf 1117004865827602484) (lf 11074289796) (lf 11074289796)) (node (lf 46734814781461) (lf 9002758782482003574796) (lf 46734814781461) (lf 46734814781461)) (node (lf 3490073) (lf 118759604715576) (lf 3490073) (lf 3490073))) (node (node (lf 5033385995) (lf 85768349646872) (lf 5033385995) (lf 5033385995)) (node (lf 32439284424723) (lf 1098983322371915796) (lf 32439284424723) (lf 32439284424723)) (node (lf 106994141370981130044981282) (lf 6567806583544469602324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260747) (lf 134154915053676) (lf 3260747) (lf 3260747))) (node (node (lf 5570207763) (lf 85768349843484) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261814) (lf 6272523563778688778248) (lf 136352328261814) (lf 136352328261814)) (node (lf 7852679251) (lf 6567806592340562624548) (lf 7852679251) (lf 7852679251)) (lf 10939531331)) (node (node (lf 1279039888305635340) (lf 927837185984806956) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1035945575865442498) (lf 972878683709046792) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16980598971) (lf 9002920926362240368678) (lf 16980598971) (lf 16980598971)) (lf 13087014952))) (node (node (node (lf 4630683653) (lf 981902379597906006) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652258) (lf 9298077853035035983936) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16644776150) (lf 828739304498331660) (lf 16644776150) (lf 16644776150)) (node (lf 3260709) (lf 909834883848290372) (lf 3260709) (lf 3260709))) (node (node (lf 42333143965709) (lf 105557411594264) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412501) (lf 1098983323579875366) (lf 64324987412501) (lf 64324987412501)) (node (lf 1876069) (lf 7305739396888977145876) (lf 1876069) (lf 1876069)) (lf 3473751)) (node (node (lf 46732801155093) (lf 113254932512808) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227823600260169882) (lf 7305577260705321746440) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68727329300533) (lf 7305739405685070168100) (lf 68727329300533) (lf 68727329300533)) (lf 981874338628845584)) (node (node (lf 8117288054694580748428) (lf 918839882200645676) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 99740291233317385788735498) (lf 891787500258377736) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980549853) (lf 882798992701292586) (lf 16980549853) (lf 16980549853)) (lf 119857706909740))) (node (node (node (lf 4764803079) (lf 702640709391581200) (lf 4764803079) (lf 4764803079)) (node (lf 58827831877675) (lf 120959097962504) (lf 58827831877675) (lf 58827831877675)) (node (lf 138003407855771) (lf 9002920912068589207564) (lf 138003407855771) (lf 138003407855771)) (node (lf 3440943) (lf 9002920943954426413126) (lf 3440943) (lf 3440943))) (node (node (lf 3154255887) (lf 1116992771199516696) (lf 3154255887) (lf 3154255887)) (node (lf 135801968418983) (lf 118760075100216) (lf 135801968418983) (lf 135801968418983)) (node (lf 7986815079) (lf 972886381095862292) (lf 7986815079) (lf 7986815079)) (lf 3309923)) (node (node (lf 14429642899) (lf 136347495333928) (lf 14429642899) (lf 14429642899)) (node (lf 1564859) (lf 990882087102087176) (lf 1564859) (lf 1564859)) (node (lf 7986667575) (lf 891802893421166628) (lf 7986667575) (lf 7986667575)) (lf 10939531288)) (node (node (lf 1237135) (lf 136347495694380) (lf 1237135) (lf 1237135)) (node (lf 112713566560397) (lf 74774039298056) (lf 112713566560397) (lf 112713566560397)) (node (lf 8658034785) (lf 7453376416366379712562) (lf 8658034785) (lf 8658034785)) (lf 95668451147822))) (node (node (node (lf 22541666230281) (lf 918813493921415184) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 105012756545548) (lf 1433647) (lf 1433647)) (node (lf 794719) (lf 6567779561946705330196) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 1098997069891141706) (lf 3350935) (lf 3350935))) (node (node (lf 1224996691971768328) (lf 85764860084252) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 66524279136297) (lf 1098987173548294214) (lf 66524279136297) (lf 66524279136297)) (node (lf 7181262891) (lf 1098997066267262996) (lf 7181262891) (lf 7181262891)) (lf 3506553)) (node (node (lf 6107389979) (lf 112155823800360) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 765686710423339016) (lf 1728707) (lf 1728707)) (node (lf 13872528070710125199416) (lf 90167202086948) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 13086588968)) (node (node (lf 1335331) (lf 837769590141796404) (lf 1335331) (lf 1335331)) (node (lf 1679505) (lf 6125057699778824273932) (lf 1679505) (lf 1679505)) (node (lf 3244301) (lf 7305793459875714990136) (lf 3244301) (lf 3244301)) (lf 927841589735833654))))) (node (node (node (node (node (lf 155659) (lf 864793393975787578) (lf 155659) (lf 155659)) (node (lf 1351843) (lf 102260219002932) (lf 1351843) (lf 1351843)) (node (lf 50033483997203) (lf 7305649320498383061004) (lf 50033483997203) (lf 50033483997203)) (node (lf 3440913) (lf 882806689282687032) (lf 3440913) (lf 3440913))) (node (node (lf 79174032212100) (lf 864770297587728400) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452175) (lf 882810540257738772) (lf 11745452175) (lf 11745452175)) (node (lf 1827031) (lf 972867689397911572) (lf 1827031) (lf 1827031)) (node (lf 3522881) (lf 1098989367538286666) (lf 3522881) (lf 3522881))) (node (node (lf 9731940489) (lf 783712100156801052) (lf 9731940489) (lf 9731940489)) (node (lf 31339638497305) (lf 14765719743) (lf 31339638497305) (lf 31339638497305)) (node (lf 68726792478797) (lf 1098959680724336660) (lf 68726792478797) (lf 68726792478797)) (lf 3391869)) (node (node (lf 14698127515) (lf 6443139112) (lf 14698127515) (lf 14698127515)) (node (lf 125358017388738) (lf 7305712368694143107080) (lf 125358017388738) (lf 125358017388738)) (node (lf 136905708437720) (lf 972878685722312742) (lf 136905708437720) (lf 136905708437720)) (lf 105564055535656))) (node (node (node (lf 1597587) (lf 107215269396544) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 136347495694388) (lf 30239724216359) (lf 30239724216359)) (node (lf 12618104422856248672278) (lf 765688909446594572) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3440925) (lf 1098979471933636664) (lf 3440925) (lf 3440925))) (node (node (lf 13624254603) (lf 105557411561496) (lf 13624254603) (lf 13624254603)) (node (lf 102816619585683) (lf 120959098191908) (lf 102816619585683) (lf 102816619585683)) (node (lf 1876131) (lf 6789203541226405904404) (lf 1876131) (lf 1876131)) (lf 3440975)) (node (node (lf 14161191059) (lf 864776896805077020) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909018) (lf 972854494452875272) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443662547) (lf 765702103586127908) (lf 16443662547) (lf 16443662547)) (lf 89619861700624)) (node (node (lf 10537361549) (lf 105557411659820) (lf 10537361549) (lf 10537361549)) (node (lf 4765294601) (lf 7453367386077380771848) (lf 4765294601) (lf 4765294601)) (node (lf 16846119099) (lf 1098969576328986662) (lf 16846119099) (lf 16846119099)) (lf 10939170860))) (node (node (node (lf 13221568645) (lf 136350381572192) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 105012756471820) (lf 22542605918217) (lf 22542605918217)) (node (lf 2031833) (lf 882782499758440460) (lf 2031833) (lf 2031833)) (node (lf 3260711) (lf 118760409989188) (lf 3260711) (lf 3260711))) (node (node (lf 81000834017453136196747268) (lf 918829986595848216) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1499191) (lf 105014769811498) (lf 1499191) (lf 1499191)) (node (lf 7852630117) (lf 828743702276407316) (lf 7852630117) (lf 7852630117)) (lf 3318163)) (node (node (lf 85771907383428) (lf 138546786959400) (lf 85771907383428) (lf 85771907383428)) (node (lf 12886425756) (lf 666607518621007880) (lf 12886425756) (lf 12886425756)) (node (lf 112434676543674628493180980) (lf 9002839860469435924516) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 13086588952)) (node (node (lf 221199) (lf 105559559241772) (lf 221199) (lf 221199)) (node (lf 8634058123378647646346) (lf 9002920909869565952008) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1007735) (lf 118758665191466) (lf 1007735) (lf 1007735)) (lf 138549404860460))) (node (node (node (lf 11208302727) (lf 702640713149677584) (lf 11208302727) (lf 11208302727)) (node (lf 129205167055019) (lf 860277698176778252) (lf 129205167055019) (lf 129205167055019)) (node (lf 9224371956933029609626) (lf 118756651892748) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309875) (lf 120959567462470) (lf 3309875) (lf 3309875))) (node (node (lf 11745239183) (lf 105559559241752) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651826838) (lf 909834889686761540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577781959) (lf 972888580119150612) (lf 16577781959) (lf 16577781959)) (lf 3342701)) (node (node (lf 13745439023113) (lf 963870381587218472) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441222253865320480) (lf 7231871349203642138632) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16577880247) (lf 909817291930681380) (lf 16577880247) (lf 16577880247)) (lf 878301993364799516)) (node (node (lf 4362346525) (lf 95663149187118) (lf 4362346525) (lf 4362346525)) (node (lf 121509793800333) (lf 6272559594774731063308) (lf 121509793800333) (lf 121509793800333)) (node (lf 3195139) (lf 7748542335944778924082) (lf 3195139) (lf 3195139)) (lf 102265520603188)))) (node (node (node (node (lf 1138821) (lf 102265520914490) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 105558753935412) (lf 1351717) (lf 1351717)) (node (lf 102158438020455122562727954) (lf 738667311682322444) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 3277077) (lf 972888582535069752) (lf 3277077) (lf 3277077))) (node (node (lf 9664798854) (lf 864770299735310352) (lf 9664798854) (lf 9664798854)) (node (lf 1433745) (lf 945860935041040404) (lf 1433745) (lf 1433745)) (node (lf 1585337444088922144) (lf 9002749779680795328532) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3260741) (lf 1098999269451268178) (lf 3260741) (lf 3260741))) (node (node (lf 1187981) (lf 918820090991181852) (lf 1187981) (lf 1187981)) (node (lf 66524816023593) (lf 134155184103540) (lf 66524816023593) (lf 66524816023593)) (node (lf 13429788191944845590572) (lf 6789149506826970382372) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3539325)) (node (node (lf 8043618171440365453450) (lf 136347495694376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1026932878448541828) (lf 990889783683596296) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136905573990584) (lf 882796793409601574) (lf 136905573990584) (lf 136905573990584)) (lf 113260637044776))) (node (node (node (lf 1409359877) (lf 112155823800355) (lf 1409359877) (lf 1409359877)) (node (lf 56628540203047) (lf 864791190456238134) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311441748119) (lf 9002812825677532119052) (lf 119311441748119) (lf 119311441748119)) (node (lf 3359007) (lf 972886384317087812) (lf 3359007) (lf 3359007))) (node (node (lf 13624369291) (lf 117653515862040) (lf 13624369291) (lf 13624369291)) (node (lf 1089973376418857106) (lf 860280998456541222) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1892515) (lf 7748434233061047418900) (lf 1892515) (lf 1892515)) (lf 3227987)) (node (node (lf 14161240211) (lf 85768350105628) (lf 14161240211) (lf 14161240211)) (node (lf 16845856947) (lf 9002641686692668473352) (lf 16845856947) (lf 16845856947)) (node (lf 16846315731) (lf 7305712384087305895972) (lf 16846315731) (lf 16846315731)) (lf 107212047810576)) (node (node (lf 10805813389) (lf 136347495333932) (lf 10805813389) (lf 10805813389)) (node (lf 50033081294923) (lf 882780300735184904) (lf 50033081294923) (lf 50033081294923)) (node (lf 1711438235534573684) (lf 7305739408983605051434) (lf 1711438235534573684) (lf 1711438235534573684)) (lf 102265520603180))) (node (node (node (lf 11074183301) (lf 79167790186512) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 860280996443275272) (lf 57727112241161) (lf 57727112241161)) (node (lf 12765696389844703002650) (lf 990900779068473356) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3309867) (lf 1098999268511744068) (lf 3309867) (lf 3309867))) (node (node (lf 702640716170477700) (lf 112155286732824) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 93696104730989123407855638) (lf 891817741525762098) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852564517) (lf 7453367392674450538516) (lf 7852564517) (lf 7852564517)) (lf 3473761)) (node (node (lf 85771907383428) (lf 100059182432296) (lf 85771907383428) (lf 85771907383428)) (node (lf 16913006748) (lf 6272631650169745866760) (lf 16913006748) (lf 16913006748)) (node (lf 138555110105330) (lf 882795693897973796) (lf 138555110105330) (lf 138555110105330)) (lf 107214597963800)) (node (node (lf 1319067) (lf 963882476215304236) (lf 1319067) (lf 1319067)) (node (lf 42336231399437) (lf 9002956938666584981512) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056439) (lf 972878686527619122) (lf 2056439) (lf 2056439)) (lf 837765199141748782))) (node (node (node (lf 11208417415) (lf 864770297587630096) (lf 11208417415) (lf 11208417415)) (node (lf 1053944578863022218) (lf 860288693293219852) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 139103053766813) (lf 120955675181068) (lf 139103053766813) (lf 139103053766813)) (node (lf 3424567) (lf 1098987168515063878) (lf 3424567) (lf 3424567))) (node (node (lf 7600842263877932630150) (lf 1117004865827602456) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772813353) (lf 120959433957444) (lf 31339772813353) (lf 31339772813353)) (node (lf 8121032807) (lf 9002920916466635718676) (lf 8121032807) (lf 8121032807)) (lf 3277173)) (node (node (lf 10330428896601853558792) (lf 1116994970222805032) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 565315) (lf 990883186613731336) (lf 565315) (lf 565315)) (node (lf 2039929) (lf 9002956954059747770404) (lf 2039929) (lf 2039929)) (lf 107212853379100)) (node (node (lf 6509830169) (lf 837765193840148526) (lf 6509830169) (lf 6509830169)) (node (lf 12322920488879339913230) (lf 7305577262904345001996) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 3260675) (lf 945853785262669874) (lf 3260675) (lf 3260675)) (lf 117660831105076)))) (node (node (node (node (lf 1138823) (lf 927847087293972544) (lf 1138823) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 1135012667535654964) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1089988771729391762) (lf 6789149493632830849036) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3408153) (lf 972892980581646392) (lf 3408153) (lf 3408153))) (node (node (lf 5033271307) (lf 85764859985944) (lf 5033271307) (lf 5033271307)) (node (lf 32439284441139) (lf 81371108728852) (lf 32439284441139) (lf 32439284441139)) (node (lf 876647) (lf 747678908983590932) (lf 876647) (lf 876647)) (node (lf 3424585) (lf 14765719660) (lf 3424585) (lf 3424585))) (node (node (lf 1204243) (lf 1134992876326191132) (lf 1204243) (lf 1204243)) (node (lf 12886417590) (lf 5460866824533992112136) (lf 12886417590) (lf 12886417590)) (node (lf 13429788191944442740780) (lf 747687705076613156) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 3539327)) (node (node (lf 10477894764999764770828) (lf 819750793317302316) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5839052807) (lf 7305739390291907379208) (lf 5839052807) (lf 5839052807)) (node (lf 16980599027) (lf 891803992932794406) (lf 16980599027) (lf 16980599027)) (lf 117660831105064))) (node (node (node (lf 2483134469) (lf 113262784675918) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360903) (lf 918839882737614912) (lf 100617059360903) (lf 100617059360903)) (node (lf 9076798002144061571222) (lf 972878683977482252) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178789) (lf 9002902928456405270596) (lf 3178789) (lf 3178789))) (node (node (lf 24740152582155) (lf 138546786926616) (lf 24740152582155) (lf 24740152582155)) (node (lf 64325255864371) (lf 118760074952742) (lf 64325255864371) (lf 64325255864371)) (node (lf 1990851) (lf 801722104780570644) (lf 1990851) (lf 1990851)) (lf 3424597)) (node (node (lf 29139004497941) (lf 102258474057768) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816351084699) (lf 6567707497755597504520) (lf 102816351084699) (lf 102816351084699)) (node (lf 68727597867093) (lf 801730900873592868) (lf 68727597867093) (lf 68727597867093)) (lf 878307490117713936)) (node (node (lf 121506572181645) (lf 100061195714604) (lf 121506572181645) (lf 121506572181645)) (node (lf 99739700883462732043010058) (lf 972886380290555912) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 139105067245789) (lf 9002839863767970807850) (lf 139105067245789) (lf 139105067245789)) (lf 113262784528428))) (node (node (node (lf 1105927) (lf 79170474541072) (lf 1105927) (lf 1105927)) (node (lf 57728185999369) (lf 891817738707189768) (lf 57728185999369) (lf 57728185999369)) (node (lf 138003542139083) (lf 972888579582279692) (lf 138003542139083) (lf 138003542139083)) (node (lf 3457325) (lf 7748542346939895201862) (lf 3457325) (lf 3457325))) (node (node (lf 918820095354028164) (lf 864791188308672536) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101717107859607) (lf 105015306715186) (lf 101717107859607) (lf 101717107859607)) (node (lf 15369543845) (lf 882786898073387028) (lf 15369543845) (lf 15369543845)) (lf 3162467)) (node (node (lf 5838675991) (lf 5637570600) (lf 5838675991) (lf 5838675991)) (node (lf 516151) (lf 7305649318299359805448) (lf 516151) (lf 516151)) (node (lf 2023543) (lf 972886382169604132) (lf 2023543) (lf 2023543)) (lf 113262784528408)) (node (node (lf 1269903) (lf 113256140750892) (lf 1269903) (lf 1269903)) (node (lf 14832738507) (lf 1098997065461956616) (lf 14832738507) (lf 14832738507)) (node (lf 8658067577) (lf 990899682106966066) (lf 8658067577) (lf 8658067577)) (lf 107214061338670))) (node (node (node (lf 13745036271623) (lf 1116971880478474256) (lf 13745036271623) (lf 13745036271623)) (node (lf 59926403964941) (lf 945860934504169484) (lf 59926403964941) (lf 59926403964941)) (node (lf 138553297944732) (lf 1098955282677858316) (lf 138553297944732) (lf 138553297944732)) (node (lf 3391803) (lf 120960776224842) (lf 3391803) (lf 3391803))) (node (node (lf 1224988445433233416) (lf 136347495596056) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35737953558553) (lf 945864786217418822) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925227) (lf 120960775782420) (lf 1925227) (lf 1925227)) (lf 3375481)) (node (node (lf 3959660571) (lf 105559559241768) (lf 3959660571) (lf 3959660571)) (node (lf 1614019) (lf 6789167505832317108232) (lf 1614019) (lf 1614019)) (node (lf 13872528070710259515448) (lf 120957285761060) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1134996726765027356)) (node (node (lf 10805813393) (lf 95663954755630) (lf 10805813393) (lf 10805813393)) (node (lf 999912930287337614) (lf 666609717644263436) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 3326211) (lf 1098999267303784498) (lf 3326211) (lf 3326211)) (lf 138551552344116)))) (node (node (node (node (lf 1204363) (lf 963877535526600768) (lf 1204363) (lf 1204363)) (node (lf 15302172834) (lf 113256140750900) (lf 15302172834) (lf 15302172834)) (node (lf 64327135158293) (lf 6789167508031340363788) (lf 64327135158293) (lf 64327135158293)) (node (lf 3522841) (lf 1098997068683182136) (lf 3522841) (lf 3522841))) (node (node (lf 5033517067) (lf 2953117720) (lf 5033517067) (lf 5033517067)) (node (lf 63225878470707) (lf 860278799299035172) (lf 63225878470707) (lf 63225878470707)) (node (lf 1892581) (lf 6789167512429386874900) (lf 1892581) (lf 1892581)) (node (lf 3293515) (lf 14764834920) (lf 3293515) (lf 3293515))) (node (node (lf 5570453523) (lf 1116978477548339228) (lf 5570453523) (lf 5570453523)) (node (lf 16644571321) (lf 6789032397843495747592) (lf 16644571321) (lf 16644571321)) (node (lf 7852679219) (lf 6789167521225479897124) (lf 7852679219) (lf 7852679219)) (lf 107212047581200)) (node (node (lf 1279038238836817932) (lf 95663149137964) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 963883583311200390) (lf 990893082218528776) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846315739) (lf 9002956955159259398182) (lf 16846315739) (lf 16846315739)) (lf 138549404860456))) (node (node (node (lf 4630814725) (lf 117658683703382) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 105559559405632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1777878) (lf 9002839847275296391180) (lf 1777878) (lf 1777878)) (node (lf 3309861) (lf 9002920942854914785348) (lf 3309861) (lf 3309861))) (node (node (lf 42334217707533) (lf 112155286667288) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638464533) (lf 860285396771553322) (lf 31339638464533) (lf 31339638464533)) (node (lf 7315726437) (lf 7453313349478921994260) (lf 7315726437) (lf 7315726437)) (lf 3359067)) (node (node (lf 29139004465157) (lf 5637505064) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953542813) (lf 7453151213295266594824) (lf 12953542813) (lf 12953542813)) (node (lf 68727329169461) (lf 972878685588095012) (lf 68727329169461) (lf 68727329169461)) (lf 89619862126608)) (node (node (lf 270363) (lf 927847081589604396) (lf 270363) (lf 270363)) (node (lf 120410416455883) (lf 9002902895471056437256) (lf 120410416455883) (lf 120410416455883)) (node (lf 139105000128732) (lf 891806191687614506) (lf 139105000128732) (lf 139105000128732)) (lf 10939531308))) (node (node (node (lf 2617368583) (lf 702640709660016656) (lf 2617368583) (lf 2617368583)) (node (lf 32438747488267) (lf 105012488110088) (lf 32438747488267) (lf 32438747488267)) (node (lf 138003407790235) (lf 990907376138338316) (lf 138003407790235) (lf 138003407790235)) (node (lf 3457327) (lf 972892981521170502) (lf 3457327) (lf 3457327))) (node (node (lf 5301739535) (lf 918836583665713176) (lf 5301739535) (lf 5301739535)) (node (lf 135801968418967) (lf 122610043519032) (lf 135801968418967) (lf 135801968418967)) (node (lf 7047274567) (lf 990900779605344276) (lf 7047274567) (lf 7047274567)) (lf 3342691)) (node (node (lf 12282159239) (lf 138546787024936) (lf 12282159239) (lf 12282159239)) (node (lf 1564855) (lf 738665112659066888) (lf 1564855) (lf 1564855)) (node (lf 16712130803) (lf 9002902910864219226148) (lf 16712130803) (lf 16712130803)) (lf 13087014936)) (node (node (lf 1826967) (lf 138546787385388) (lf 1826967) (lf 1826967)) (node (lf 121509793849485) (lf 1098953083654569992) (lf 121509793849485) (lf 121509793849485)) (node (lf 8658034753) (lf 7748524321546269409330) (lf 8658034753) (lf 8658034753)) (lf 107214061436974))) (node (node (node (lf 1677860873) (lf 79170474704912) (lf 1677860873) (lf 1677860873)) (node (lf 11142112669538808283150) (lf 1098983321835044876) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 778331) (lf 6789140490831622602772) (lf 778331) (lf 778331)) (node (lf 3408193) (lf 120959835897930) (lf 3408193) (lf 3408193))) (node (node (lf 79724190736521) (lf 85765396955164) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279136281) (lf 111063493083210) (lf 66524279136281) (lf 66524279136281)) (node (lf 16846250187) (lf 120956212019220) (lf 16846250187) (lf 16846250187)) (lf 3539321)) (node (node (lf 85232590957988797898440714) (lf 112156629106728) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1613893) (lf 765686710691774472) (lf 1613893) (lf 1613893)) (node (lf 136905775554777) (lf 1098968476817358884) (lf 136905775554777) (lf 136905775554777)) (lf 95668450738216)) (node (node (lf 303139) (lf 864791188308672564) (lf 303139) (lf 303139)) (node (lf 13826097296) (lf 6272631652368769122316) (lf 13826097296) (lf 13826097296)) (node (lf 3293453) (lf 7453367412465659838520) (lf 3293453) (lf 3293453)) (lf 107214598209590))))) (node (node (node (node (node (lf 286739) (lf 878307492936286266) (lf 286739) (lf 286739)) (node (lf 1368227) (lf 1116994970222805044) (lf 1368227) (lf 1368227)) (node (lf 102158438020456222141603906) (lf 7453223273088327909388) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 3457297) (lf 972886383511781432) (lf 3457297) (lf 3457297))) (node (node (lf 79174032212100) (lf 79171280076816) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745419407) (lf 891817739512496148) (lf 11745419407) (lf 11745419407)) (node (lf 1827023) (lf 990882087907393556) (lf 1827023) (lf 1827023)) (node (lf 3547567) (lf 1098989367538319434) (lf 3547567) (lf 3547567))) (node (node (lf 9731940489) (lf 85765396987932) (lf 9731940489) (lf 9731940489)) (node (lf 66524279119913) (lf 14967079128) (lf 66524279119913) (lf 66524279119913)) (node (lf 68726792478765) (lf 1098959680724369428) (lf 68726792478765) (lf 68726792478765)) (lf 3416479)) (node (node (lf 12550627475) (lf 136347495596072) (lf 12550627475) (lf 12550627475)) (node (lf 112163408068740) (lf 7453286321284087955464) (lf 112163408068740) (lf 112163408068740)) (node (lf 136905708437688) (lf 828753597881057318) (lf 136905708437688) (lf 136905708437688)) (lf 107215269134376))) (node (node (node (lf 7158066364012550996100) (lf 1116999922857476160) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239321546759) (lf 1135043453861691444) (lf 30239321546759) (lf 30239321546759)) (node (lf 12618104422856248573974) (lf 9002776796880513089548) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3473693) (lf 1098979471933669432) (lf 3473693) (lf 3473693))) (node (node (lf 11476787339) (lf 112155286634520) (lf 11476787339) (lf 11476787339)) (node (lf 837769598262853778) (lf 105014367158308) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1925351) (lf 7231925398996240449556) (lf 1925351) (lf 1925351)) (lf 3457359)) (node (node (lf 12013723795) (lf 918820091528314908) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957843482) (lf 990868892962357256) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16443662515) (lf 9002776810074652622884) (lf 16443662515) (lf 16443662515)) (lf 783715955024183312)) (node (node (lf 14832345243) (lf 112155286732844) (lf 14832345243) (lf 14832345243)) (node (lf 7047012361) (lf 7748515291257270468616) (lf 7047012361) (lf 7047012361)) (node (lf 9298289549712696230074) (lf 1098969576329019430) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 4496719916))) (node (node (node (lf 10000375941) (lf 138549404860512) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 107764958093380) (lf 57727112241189) (lf 57727112241189)) (node (lf 1794139) (lf 882782500026875916) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 118760410021956) (lf 3309863) (lf 3309863))) (node (node (lf 112710479093899) (lf 95663149137944) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772796967) (lf 1098983323848310826) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315693637) (lf 828743702544842772) (lf 7315693637) (lf 7315693637)) (lf 3375457)) (node (node (lf 85771907383428) (lf 95661001654312) (lf 85771907383428) (lf 85771907383428)) (node (lf 16913006778) (lf 666607518889443336) (lf 16913006778) (lf 16913006778)) (node (lf 139104933028083) (lf 7305793448880598712356) (lf 139104933028083) (lf 139104933028083)) (lf 95668450738200)) (node (node (lf 188431) (lf 1116998268757737516) (lf 188431) (lf 188431)) (node (lf 8634058124478159274122) (lf 972892977360420872) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1007727) (lf 93465736970282) (lf 1007727) (lf 1007727)) (lf 95668450787374))) (node (node (node (lf 13355786375) (lf 79167790317584) (lf 13355786375) (lf 13355786375)) (node (lf 837765199679471754) (lf 860278797688422412) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9224371956382669815962) (lf 118756651925516) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326259) (lf 1098999268645961798) (lf 3326259) (lf 3326259))) (node (node (lf 11745222795) (lf 1116998268757737496) (lf 11745222795) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 945863686705791044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577781927) (lf 990902978628632596) (lf 16577781927) (lf 16577781927)) (lf 3285391)) (node (node (lf 31337759285257) (lf 100062001020968) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581241) (lf 7305658325498614562824) (lf 1581241) (lf 1581241)) (node (lf 16577781943) (lf 9002920925262728740900) (lf 16577781943) (lf 16577781943)) (lf 837759151358033948)) (node (node (lf 6509830173) (lf 95663954493486) (lf 6509830173) (lf 6509830173)) (node (lf 990904631520952460) (lf 6567707499954620760076) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3219847) (lf 972888582132416562) (lf 3219847) (lf 3219847)) (lf 107215269134388)))) (node (node (node (node (lf 1204357) (lf 1135009371618508858) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 963875879145439284) (lf 29140078370853) (lf 29140078370853)) (node (lf 102158438020456222074355730) (lf 738667311950757900) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 3293461) (lf 990902981044551736) (lf 3293461) (lf 3293461))) (node (node (lf 9664798852) (lf 918813494458548240) (lf 9664798852) (lf 9664798852)) (node (lf 1581201) (lf 120959098060820) (lf 1581201) (lf 1581201)) (node (lf 1585337444088922144) (lf 6789149498030877360148) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3293509) (lf 115455969525842) (lf 3293509) (lf 3293509))) (node (node (lf 10805715081) (lf 85767544471580) (lf 10805715081) (lf 10805715081)) (node (lf 66524816023577) (lf 134153237332072) (lf 66524816023577) (lf 66524816023577)) (node (lf 13429720636300764741676) (lf 7305658340891777351716) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3359103)) (node (node (lf 1286173) (lf 138546787385384) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 801715507442368520) (lf 1630279) (lf 1630279)) (node (lf 8389615707) (lf 9002893904764476096550) (lf 8389615707) (lf 8389615707)) (lf 113262784528424))) (node (node (node (lf 2483101701) (lf 113262784577614) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952419553314) (lf 9150449851752004452406) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 135804250415303) (lf 7231952416195958210572) (lf 135804250415303) (lf 135804250415303)) (node (lf 3408159) (lf 990900782826569796) (lf 3408159) (lf 3408159))) (node (node (lf 13624500363) (lf 119852807553048) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 860285396503117862) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990891) (lf 972875385979420692) (lf 1990891) (lf 1990891)) (lf 3277139)) (node (node (lf 14161436819) (lf 95660598984744) (lf 14161436819) (lf 14161436819)) (node (lf 12550758555) (lf 6051198663690790535176) (lf 12550758555) (lf 12550758555)) (node (lf 16846315699) (lf 7453286336677250744356) (lf 16846315699) (lf 16846315699)) (lf 878301992559493136)) (node (node (lf 121506840682637) (lf 837769590141796396) (lf 121506840682637) (lf 121506840682637)) (node (lf 58829174317131) (lf 882780301003620360) (lf 58829174317131) (lf 58829174317131)) (node (lf 1711438235534573676) (lf 972878685990748202) (lf 1711438235534573676) (lf 1711438235534573676)) (lf 105564055535660))) (node (node (node (lf 13221666949) (lf 79168327057424) (lf 13221666949) (lf 13221666949)) (node (lf 31338833158153) (lf 860285394489851912) (lf 31338833158153) (lf 31338833158153)) (node (lf 12765696389844702937114) (lf 891789699013197836) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326251) (lf 107759388131396) (lf 3326251) (lf 3326251))) (node (node (lf 7526974222789667537028) (lf 5637570584) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93696104730989123407757334) (lf 909832140035276850) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6778560549) (lf 972885281584218132) (lf 6778560549) (lf 6778560549)) (lf 3490145)) (node (node (lf 10470203524) (lf 105557411659816) (lf 10470203524) (lf 10470203524)) (node (lf 1564735) (lf 6567779555349635563528) (lf 1564735) (lf 1564735)) (node (lf 136355885498596) (lf 882795694166409252) (lf 136355885498596) (lf 136355885498596)) (lf 105564055535640)) (node (node (lf 1319063) (lf 981896874993221676) (lf 1319063) (lf 1319063)) (node (lf 59928551710733) (lf 120960775684104) (lf 59928551710733) (lf 59928551710733)) (node (lf 2056383) (lf 7305793456577180106802) (lf 2056383) (lf 2056383)) (lf 864786796906020910))) (node (node (node (lf 13355901063) (lf 918813493921382416) (lf 13355901063) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 882810539720867852) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 139103053652125) (lf 1098999264753647628) (lf 139103053652125) (lf 139103053652125)) (node (lf 3473719) (lf 990907380299087946) (lf 3473719) (lf 3473719))) (node (node (lf 1187857) (lf 1135019264605519896) (lf 1187857) (lf 1187857)) (node (lf 31339772813337) (lf 107764958167108) (lf 31339772813337) (lf 31339772813337)) (node (lf 66527500754985) (lf 990907376675209236) (lf 66527500754985) (lf 66527500754985)) (lf 3309941)) (node (node (lf 10330428900450345598984) (lf 918839882200645672) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 581699) (lf 747672311913824264) (lf 581699) (lf 581699)) (node (lf 66528440393833) (lf 120960775913508) (lf 66528440393833) (lf 66528440393833)) (lf 963877533110681628)) (node (node (lf 4362346513) (lf 864786791604420654) (lf 4362346513) (lf 4362346513)) (node (lf 13893198023) (lf 7453151215494289850380) (lf 13893198023) (lf 13893198023)) (node (lf 3285391) (lf 9002956961756329164850) (lf 3285391) (lf 3285391)) (lf 119859854393396)))) (node (node (node (node (lf 1204359) (lf 927848738507571264) (lf 1204359) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 112155823800372) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1089990970752647314) (lf 7305658327697637818380) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 3424537) (lf 120960776077368) (lf 3424537) (lf 3424537))) (node (node (lf 2885804043) (lf 864776894657298456) (lf 2885804043) (lf 2885804043)) (node (lf 32439150206995) (lf 105013293449236) (lf 32439150206995) (lf 32439150206995)) (node (lf 942183) (lf 747678909252026388) (lf 942183) (lf 942183)) (node (lf 3162443) (lf 14496399464) (lf 3162443) (lf 3162443))) (node (node (lf 1812111379) (lf 7527055294175667142684) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 6051162634893771505672) (lf 136352328261814) (lf 136352328261814)) (node (lf 7449731119) (lf 747687705345048612) (lf 7449731119) (lf 7449731119)) (lf 89619861889040)) (node (node (lf 10477894764999764770828) (lf 837765192095219756) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 98531217821735768159698950) (lf 7453313342881852227592) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16980599019) (lf 9002902911963730853926) (lf 16980599019) (lf 16980599019)) (lf 119859854393384))) (node (node (node (lf 4630618117) (lf 1135020366734786638) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 918839883542921280) (lf 127005875364007) (lf 127005875364007)) (node (lf 9076798002144061472918) (lf 990893082486964236) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195173) (lf 972888583340376132) (lf 3195173) (lf 3195173))) (node (node (lf 42333143932939) (lf 3490021400) (lf 42333143932939) (lf 42333143932939)) (node (lf 29140480991253) (lf 105014501376038) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990819) (lf 9002812830075578630164) (lf 1990819) (lf 1990819)) (lf 3359063)) (node (node (lf 46731190542357) (lf 105557411594280) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260109995) (lf 6789068426640514777096) (lf 138001260109995) (lf 138001260109995)) (node (lf 68727597867061) (lf 9002812838871671652388) (lf 68727597867061) (lf 68727597867061)) (lf 927831143100301328)) (node (node (lf 14832345237) (lf 100062001020972) (lf 14832345237) (lf 14832345237)) (node (lf 99740291179273090748661770) (lf 990900778800037896) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980599029) (lf 7305793452179133595690) (lf 16980599029) (lf 16980599029)) (lf 117658683621420))) (node (node (node (lf 1543577607) (lf 79171279847440) (lf 1543577607) (lf 1543577607)) (node (lf 32438747504683) (lf 945860934235734024) (lf 32438747504683) (lf 32438747504683)) (node (lf 138003542139035) (lf 990902978091761676) (lf 138003542139035) (lf 138003542139035)) (node (lf 3359023) (lf 990902981984075846) (lf 3359023) (lf 3359023))) (node (node (lf 918820095555379332) (lf 100061195714584) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 135802102669463) (lf 1098983324385181746) (lf 135802102669463) (lf 135802102669463)) (node (lf 134155788124324) (lf 9002893894868871446548) (lf 134155788124324) (lf 134155788124324)) (lf 3195235)) (node (node (lf 5838921751) (lf 117653515960360) (lf 5838921751) (lf 5838921751)) (node (lf 516143) (lf 7453223270889304653832) (lf 516143) (lf 516143)) (node (lf 8121147479) (lf 990900780679086116) (lf 8121147479) (lf 8121147479)) (lf 117658683621400)) (node (node (lf 1564827) (lf 6443139116) (lf 1564827) (lf 1564827)) (node (lf 13758980237) (lf 120955406712840) (lf 13758980237) (lf 13758980237)) (node (lf 8658067553) (lf 882803390479368242) (lf 8658067553) (lf 8658067553)) (lf 963865988708352046))) (node (node (node (lf 1140924423) (lf 819734300642869264) (lf 1140924423) (lf 1140924423)) (node (lf 59926403915789) (lf 118760074739724) (lf 59926403915789) (lf 59926403915789)) (node (lf 1135028616763637916) (lf 6125057704176870785044) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3473723) (lf 118760812642378) (lf 3473723) (lf 3473723))) (node (node (lf 1224996691971784716) (lf 138546787287064) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524816023607) (lf 122610043633734) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315742795) (lf 118757188763668) (lf 7315742795) (lf 7315742795)) (lf 3424633)) (node (node (lf 6107144219) (lf 1116998268757737512) (lf 6107144219) (lf 6107144219)) (node (lf 1630403) (lf 7231889363602151653384) (lf 1630403) (lf 1630403)) (node (lf 13872496543863466164280) (lf 120957285793828) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 1135014318951071772)) (node (node (lf 12953329821) (lf 1116988373153251374) (lf 12953329821) (lf 12953329821)) (node (lf 1695949) (lf 666609717912698892) (lf 1695949) (lf 1695949)) (node (lf 3350935) (lf 1098976173398753330) (lf 3350935) (lf 3350935)) (lf 864791194952532022)))) (node (node (node (node (lf 1335435) (lf 981890282822516800) (lf 1335435) (lf 1335435)) (node (lf 125355399856260) (lf 1117005965339246644) (lf 125355399856260) (lf 125355399856260)) (node (lf 64327135043605) (lf 7231889365801174908940) (lf 64327135043605) (lf 64327135043605)) (node (lf 3244315) (lf 120958627938360) (lf 3244315) (lf 3244315))) (node (node (lf 9597722763) (lf 95660598951960) (lf 9597722763) (lf 9597722763)) (node (lf 92484965266054652776169490) (lf 1004396186398179364) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1925349) (lf 765693307493105684) (lf 1925349) (lf 1925349)) (node (lf 3342667) (lf 134155183489132) (lf 3342667) (lf 3342667))) (node (node (lf 10134659219) (lf 7527109337371195686940) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 7231754255613330292744) (lf 1531963) (lf 1531963)) (node (lf 7718199347) (lf 7231889378995314442276) (lf 7718199347) (lf 7718199347)) (lf 734172510832263184)) (node (node (lf 1279039888305586188) (lf 95663954444332) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1035941177349128326) (lf 828737105206640648) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846315707) (lf 118758396723238) (lf 16846315707) (lf 16846315707)) (lf 138551552344104))) (node (node (node (lf 9463472261) (lf 117660831187030) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 112156629172300) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16644776150) (lf 7305793435686459179020) (lf 16644776150) (lf 16644776150)) (node (lf 3326245) (lf 990907379896434756) (lf 3326245) (lf 3326245))) (node (node (lf 42334217805837) (lf 5637505048) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864357) (lf 882810541734133802) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852597349) (lf 7748461254658811691028) (lf 7852597349) (lf 7852597349)) (lf 3391835)) (node (node (lf 46732801187861) (lf 119852807585832) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980123835) (lf 7748299118475156291592) (lf 16980123835) (lf 16980123835)) (node (lf 112434676557187077582389332) (lf 990893084097576996) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 107212048171024)) (node (node (lf 270359) (lf 105558753935404) (lf 270359) (lf 270359)) (node (lf 8634058124478226456770) (lf 972888579313844232) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1056891) (lf 891806191956049962) (lf 1056891) (lf 1056891)) (lf 13087014956))) (node (node (node (lf 4765048839) (lf 7084252365015470014480) (lf 4765048839) (lf 4765048839)) (node (lf 58827831894059) (lf 1098983321566609416) (lf 58827831894059) (lf 58827831894059)) (node (lf 9224371956933029675210) (lf 945832894541742092) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3506479) (lf 120960776192070) (lf 3506479) (lf 3506479))) (node (node (lf 3154239499) (lf 102260219002904) (lf 3154239499) (lf 3154239499)) (node (lf 135801968320663) (lf 120959098355768) (lf 135801968320663) (lf 135801968320663)) (node (lf 7047274535) (lf 891794097059708948) (lf 7047274535) (lf 7047274535)) (lf 3211625)) (node (node (lf 14429642887) (lf 864791188308672552) (lf 14429642887) (lf 14429642887)) (node (lf 1564847) (lf 738665112927502344) (lf 1564847) (lf 1564847)) (node (lf 16712130791) (lf 972888581192892452) (lf 16712130791) (lf 16712130791)) (lf 89620666974236)) (node (node (lf 8191210140627507527822) (lf 1135043453861691436) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14832738501) (lf 1098953083654602760) (lf 14832738501) (lf 14832738501)) (node (lf 8657838145) (lf 990900781618610226) (lf 8657838145) (lf 8657838145)) (lf 1116988376039227438))) (node (node (node (lf 2751602697) (lf 79171280011280) (lf 2751602697) (lf 2751602697)) (node (lf 11142328850567594852366) (lf 860278798225293332) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 778327) (lf 7231862348601457147924) (lf 778327) (lf 778327)) (node (lf 3440961) (lf 120959835930698) (lf 3440961) (lf 3440961))) (node (node (lf 9731956877) (lf 819740897712603164) (lf 9731956877) (lf 9731956877)) (node (lf 35737953542185) (lf 1098989372571549770) (lf 35737953542185) (lf 35737953542185)) (node (lf 16846250155) (lf 120956212051988) (lf 16846250155) (lf 16846250155)) (lf 3187075)) (node (node (lf 10537361555) (lf 1117004865827602472) (lf 10537361555) (lf 10537361555)) (node (lf 5704884293) (lf 9002776794681489833992) (lf 5704884293) (lf 5704884293)) (node (lf 136905775554745) (lf 1098968476817391652) (lf 136905775554745) (lf 136905775554745)) (lf 13086654504)) (node (node (lf 319523) (lf 100061195714612) (lf 319523) (lf 319523)) (node (lf 1728595) (lf 6567779557548658819084) (lf 1728595) (lf 1728595)) (node (lf 3326221) (lf 972885284000137272) (lf 3326221) (lf 3326221)) (lf 100066497658934))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 927843788759089210) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 918839882200645684) (lf 1400995) (lf 1400995)) (node (lf 102157552558725185994768402) (lf 972867688861040652) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3490065) (lf 891813888269008952) (lf 3490065) (lf 3490065))) (node (node (lf 79174032212100) (lf 1116971880478572560) (lf 79174032212100) (lf 79174032212100)) (node (lf 855780147877691534) (lf 909832138022010900) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 193522637217886) (lf 738671709728833556) (lf 193522637217886) (lf 193522637217886)) (node (lf 3178821) (lf 118761349513298) (lf 3178821) (lf 3178821))) (node (node (lf 10805715085) (lf 819740897712635932) (lf 10805715085) (lf 10805715085)) (node (lf 66524279119897) (lf 14967046248) (lf 66524279119897) (lf 66524279119897)) (node (lf 68726792429613) (lf 6272640672762163413028) (lf 68726792429613) (lf 68726792429613)) (lf 3441021)) (node (node (lf 14698111123) (lf 138546787287080) (lf 14698111123) (lf 14698111123)) (node (lf 1026932878448541828) (lf 7748434226463977652232) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1121531563521802424) (lf 7305793449980110340134) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 112161125400616))) (node (node (node (lf 1089541) (lf 1135012670153392192) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 837769591886659638) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311441748167) (lf 972875385442549772) (lf 119311441748167) (lf 119311441748167)) (node (lf 3490077) (lf 7453376426261984362564) (lf 3490077) (lf 3490077))) (node (node (lf 13624270987) (lf 113254932480024) (lf 13624270987) (lf 13624270987)) (node (lf 1089973376620322978) (lf 90167201751076) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1990887) (lf 7305712375291212873748) (lf 1990887) (lf 1990887)) (lf 3490127)) (node (node (lf 14161207443) (lf 918820092333621276) (lf 14161207443) (lf 14161207443)) (node (lf 12550824107) (lf 630578721601978376) (lf 12550824107) (lf 12550824107)) (node (lf 16577880275) (lf 6789203550022498926628) (lf 16577880275) (lf 16577880275)) (lf 878297594512916496)) (node (node (lf 88521223348365) (lf 5637570604) (lf 88521223348365) (lf 88521223348365)) (node (lf 7046995977) (lf 972885280778911752) (lf 7046995977) (lf 7046995977)) (node (lf 2072701) (lf 9002812842170206535722) (lf 2072701) (lf 2072701)) (lf 13086654508))) (node (node (node (lf 11074117765) (lf 702640708586242064) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174537) (lf 860264503768612872) (lf 31338833174537) (lf 31338833174537)) (node (lf 67626072694859) (lf 9002893890470824935436) (lf 67626072694859) (lf 67626072694859)) (node (lf 3326247) (lf 120959433244740) (lf 3326247) (lf 3326247))) (node (node (lf 112710479126669) (lf 100059182432280) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424767508519) (lf 882810542271004722) (lf 65424767508519) (lf 65424767508519)) (node (lf 7315693605) (lf 9002839851673342902292) (lf 7315693605) (lf 7315693605)) (lf 3408225)) (node (node (lf 10470203538) (lf 95663149137960) (lf 10470203538) (lf 10470203538)) (node (lf 138551351525532) (lf 9002677715489687502856) (lf 138551351525532) (lf 138551351525532)) (node (lf 139104933028069) (lf 7453367401470543560740) (lf 139104933028069) (lf 139104933028069)) (lf 107214061027352)) (node (node (lf 516111) (lf 1135012667535654956) (lf 516111) (lf 516111)) (node (lf 1679437) (lf 990907375869902856) (lf 1679437) (lf 1679437)) (node (lf 974959) (lf 1098971775352242218) (lf 974959) (lf 974959)) (lf 107214061076526))) (node (node (node (lf 11208351879) (lf 79168327188496) (lf 11208351879) (lf 11208351879)) (node (lf 1053944579064422562) (lf 860280996711710732) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 139103053766861) (lf 1098997065730392076) (lf 139103053766861) (lf 139103053766861)) (node (lf 3359031) (lf 108858899759174) (lf 3359031) (lf 3359031))) (node (node (lf 11745222791) (lf 112155823800344) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 118760410701892) (lf 1515577) (lf 1515577)) (node (lf 15503777959) (lf 909808495569223700) (lf 15503777959) (lf 15503777959)) (lf 3482023)) (node (node (lf 10330320810210796666888) (lf 1116992771199516712) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1581217) (lf 7748380183268449107976) (lf 1581217) (lf 1581217)) (node (lf 16577650871) (lf 990907377748951076) (lf 16577650871) (lf 16577650871)) (lf 864780749122306076)) (node (node (lf 2214797329) (lf 1116988373152989230) (lf 2214797329) (lf 2214797329)) (node (lf 1695823) (lf 6789068428839538032652) (lf 1695823) (lf 1695823)) (node (lf 3227907) (lf 909824988243640370) (lf 3227907) (lf 3227907)) (lf 113260637044788)))) (node (node (node (node (lf 1335429) (lf 918839888039215168) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 105559559241780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 133605361344659) (lf 9002749775282748817420) (lf 133605361344659) (lf 133605361344659)) (node (lf 3326229) (lf 909828287046959160) (lf 3326229) (lf 3326229))) (node (node (lf 1138699) (lf 918813495263854608) (lf 1138699) (lf 1138699)) (node (lf 12886327440) (lf 105013293416468) (lf 12886327440) (lf 12886327440)) (node (lf 1585337444088922144) (lf 7231871355800711905300) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3342661) (lf 1098993765584797778) (lf 3342661) (lf 3342661))) (node (node (lf 1187977) (lf 85768349777948) (lf 1187977) (lf 1187977)) (node (lf 66524279021593) (lf 134153237332076) (lf 66524279021593) (lf 66524279021593)) (node (lf 13429788191944845393964) (lf 972868789983297572) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3383707)) (node (node (lf 15944730714125) (lf 1135043453861691432) (lf 15944730714125) (lf 15944730714125)) (node (lf 5839118407) (lf 9002812823478508863496) (lf 5839118407) (lf 5839118407)) (node (lf 8389615675) (lf 972886382303821862) (lf 8389615675) (lf 8389615675)) (lf 10939433000))) (node (node (node (lf 4630585349) (lf 963883580894396494) (lf 4630585349) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 918834385179476022) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119311441649815) (lf 7305739392490930634764) (lf 119311441649815) (lf 119311441649815)) (node (lf 3490079) (lf 891820485338775620) (lf 3490079) (lf 3490079))) (node (node (lf 7453250302387237781643) (lf 6442778648) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 860288695038050342) (lf 31339638579237) (lf 31339638579237)) (node (lf 1925315) (lf 990889784488902676) (lf 1925315) (lf 1925315)) (lf 3293523)) (node (node (lf 1220629) (lf 3490021416) (lf 1220629) (lf 1220629)) (node (lf 16845856939) (lf 6124985639985762959368) (lf 16845856939) (lf 16845856939)) (node (lf 16309182643) (lf 990889785562644516) (lf 16309182643) (lf 16309182643)) (lf 837759150552727568)) (node (node (lf 14832378013) (lf 864791188308672556) (lf 14832378013) (lf 14832378013)) (node (lf 58829979623499) (lf 9002893888271801679880) (lf 58829979623499) (lf 58829979623499)) (node (lf 1711436586065756268) (lf 828755796904312874) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 107215269134380))) (node (node (node (lf 13221798021) (lf 864770297587499024) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999397) (lf 860288693024784392) (lf 57728185999397) (lf 57728185999397)) (node (lf 121510733439179) (lf 891789699281633292) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375405) (lf 1098986069003403332) (lf 3375405) (lf 3375405))) (node (node (lf 918813498284261508) (lf 6442876952) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101717107957927) (lf 120959098306610) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443547845) (lf 990899680093700116) (lf 16443547845) (lf 16443547845)) (lf 3514795)) (node (node (lf 1237015) (lf 112155286732840) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 6789140484234552836104) (lf 532543) (lf 532543)) (node (lf 138554908754148) (lf 9002893903664964468772) (lf 138554908754148) (lf 138554908754148)) (lf 107215269134360)) (node (node (lf 1319055) (lf 112156629106732) (lf 1319055) (lf 1319055)) (node (lf 59928551661581) (lf 118756383457288) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023615) (lf 7453367409167124955186) (lf 2023615) (lf 2023615)) (lf 878307492130979886))) (node (node (node (lf 13356032135) (lf 79170474672144) (lf 13356032135) (lf 13356032135)) (node (lf 24741897609229) (lf 891817738975625228) (lf 24741897609229) (lf 24741897609229)) (node (lf 138553297944780) (lf 76973062553612) (lf 138553297944780) (lf 138553297944780)) (node (lf 3522871) (lf 945866979402203210) (lf 3522871) (lf 3522871))) (node (node (lf 10035172900632860393480) (lf 113255335444504) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279136309) (lf 107764958199876) (lf 66524279136309) (lf 66524279136309)) (node (lf 8121032745) (lf 945837292588253204) (lf 8121032745) (lf 8121032745)) (lf 3342709)) (node (node (lf 10330428900450345582600) (lf 927847081589604392) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 614467) (lf 747672312182259720) (lf 614467) (lf 614467)) (node (lf 70926621122665) (lf 118758262505508) (lf 70926621122665) (lf 70926621122665)) (lf 981891931620196380)) (node (node (lf 6509830161) (lf 918829987132964910) (lf 6509830161) (lf 6509830161)) (node (lf 13893197967) (lf 972858892767887372) (lf 13893197967) (lf 13893197967)) (node (lf 3293443) (lf 120960776028210) (lf 3293443) (lf 3293443)) (lf 10939531316)))) (node (node (node (node (lf 1335431) (lf 107215269298240) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 112156629106740) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 64327135158341) (lf 747674510937079820) (lf 64327135158341) (lf 64327135158341)) (node (lf 3473689) (lf 118759604682808) (lf 3473689) (lf 3473689))) (node (node (lf 5033287691) (lf 85767544340504) (lf 5033287691) (lf 5033287691)) (node (lf 63225878454323) (lf 81371108990996) (lf 63225878454323) (lf 63225878454323)) (node (lf 942187) (lf 9002758786880050085908) (lf 942187) (lf 942187)) (node (lf 3244363) (lf 134154915053672) (lf 3244363) (lf 3244363))) (node (node (lf 3422724115) (lf 864776894657495068) (lf 3422724115) (lf 3422724115)) (node (lf 136352328261814) (lf 6124949611188743929864) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990771) (lf 9002758795676143108132) (lf 1990771) (lf 1990771)) (lf 10939293740)) (node (node (lf 1279039888305635348) (lf 864786790262095916) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 127008023044231) (lf 7748461248061741924360) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980599003) (lf 909818391173873702) (lf 16980599003) (lf 16980599003)) (lf 10939531304))) (node (node (node (lf 2483200005) (lf 117660831105108) (lf 2483200005) (lf 2483200005)) (node (lf 819750800901554310) (lf 9150503900445091135552) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 9076798001593970114710) (lf 828739304229896204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227941) (lf 990902981849858116) (lf 3227941) (lf 3227941))) (node (node (lf 24740957921293) (lf 100059182366744) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412517) (lf 105014501408806) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929278100447367282850) (lf 7231952420594004721684) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424599)) (node (node (lf 29138736029701) (lf 112155286667304) (lf 29138736029701) (lf 29138736029701)) (node (lf 138001260044443) (lf 7231790284410349322248) (lf 138001260044443) (lf 138001260044443)) (node (lf 66528305913909) (lf 7231952429390097743908) (lf 66528305913909) (lf 66528305913909)) (lf 107212048072720)) (node (node (lf 14832345229) (lf 918836583665713196) (lf 14832345229) (lf 14832345229)) (node (lf 99740291233316286277107722) (lf 891787499989942280) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16980599005) (lf 882798992432857130) (lf 16980599005) (lf 16980599005)) (lf 117660831105068))) (node (node (node (lf 2617319431) (lf 1116971880478343184) (lf 2617319431) (lf 2617319431)) (node (lf 32438613270539) (lf 122610043125768) (lf 32438613270539) (lf 32438613270539)) (node (lf 138003407855819) (lf 909804097522712588) (lf 138003407855819) (lf 138003407855819)) (node (lf 3408175) (lf 909835983359918150) (lf 3408175) (lf 3408175))) (node (node (lf 1171471) (lf 100062001020952) (lf 1171471) (lf 1171471)) (node (lf 100617327796375) (lf 882810542673657912) (lf 100617327796375) (lf 100617327796375)) (node (lf 7449944167) (lf 7453376399873705295892) (lf 7449944167) (lf 7449944167)) (lf 3260771)) (node (node (lf 12282159251) (lf 6442876968) (lf 12282159251) (lf 12282159251)) (node (lf 1581247) (lf 972867688592605192) (lf 1581247) (lf 1581247)) (node (lf 8121147447) (lf 891802893152731172) (lf 8121147447) (lf 8121147447)) (lf 117660831105048)) (node (node (lf 1826971) (lf 117654187327532) (lf 1826971) (lf 1826971)) (node (lf 121509793849541) (lf 1098999264485212168) (lf 121509793849541) (lf 121509793849541)) (node (lf 8658067521) (lf 9002893911361545863218) (lf 8658067521) (lf 8658067521)) (lf 981880387217866798))) (node (node (node (lf 1677795335) (lf 864770297587662864) (lf 1677795335) (lf 1677795335)) (node (lf 1351104630041640972) (lf 120959097995276) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 138553297830044) (lf 6272631656766815633428) (lf 138553297830044) (lf 138553297830044)) (node (lf 3506491) (lf 118760812675146) (lf 3506491) (lf 3506491))) (node (node (lf 1224996691971784712) (lf 119853210615832) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339772715033) (lf 108864469794886) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315742763) (lf 118757188796436) (lf 7315742763) (lf 7315742763)) (lf 3449251)) (node (node (lf 3959644171) (lf 1135012667535654952) (lf 3959644171) (lf 3959644171)) (node (lf 1663171) (lf 7305676339897124077576) (lf 1663171) (lf 1663171)) (node (lf 13872528070710259417144) (lf 1098999266364260388) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 10939105320)) (node (node (lf 105563922071696) (lf 1135002771931168814) (lf 105563922071696) (lf 105563922071696)) (node (lf 1695889) (lf 9002677717688710758412) (lf 1695889) (lf 1695889)) (node (lf 3293449) (lf 1098976173398786098) (lf 3293449) (lf 3293449)) (lf 878307492667850806)))) (node (node (node (node (lf 1597579) (lf 981891934036115520) (lf 1597579) (lf 1597579)) (node (lf 125355399856260) (lf 6443139124) (lf 125355399856260) (lf 125355399856260)) (node (lf 1531287650685304852) (lf 7305676342096147333132) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3375389) (lf 120958627971128) (lf 3375389) (lf 3375389))) (node (node (lf 10403029131) (lf 3489988632) (lf 10403029131) (lf 10403029131)) (node (lf 92487031301390908245950482) (lf 860288694903832612) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1990885) (lf 765693307761541140) (lf 1990885) (lf 1990885)) (node (lf 3359055) (lf 134148204101736) (lf 3359055) (lf 3359055))) (node (node (lf 10403094675) (lf 7527136358968959959068) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 7305541231908302716936) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577896691) (lf 7305676355290286866468) (lf 16577896691) (lf 16577896691)) (lf 89619861667856)) (node (node (lf 86322065875085) (lf 100059182432300) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035945575395639430) (lf 828737105475076104) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250203) (lf 120957419978790) (lf 16846250203) (lf 16846250203)) (lf 95668450738220))) (node (node (node (lf 10000343173) (lf 119857706958938) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 1117004865827668044) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16644776150) (lf 972885281047347212) (lf 16644776150) (lf 16644776150)) (node (lf 3162407) (lf 945863680867319876) (lf 3162407) (lf 3162407))) (node (node (lf 80999653353768227677749252) (lf 6442811416) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64325255864341) (lf 945860936517435434) (lf 64325255864341) (lf 64325255864341)) (node (lf 7047258181) (lf 972878684514353172) (lf 7047258181) (lf 7047258181)) (lf 3490139)) (node (node (lf 83418980840614172431630340) (lf 6442811432) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16980074653) (lf 972858892499451912) (lf 16980074653) (lf 16980074653)) (node (lf 112434676557187077582389300) (lf 828752498369429540) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 1134996725959720976)) (node (node (lf 270351) (lf 963875879145439276) (lf 270351) (lf 270351)) (node (lf 8043708269824413548682) (lf 909801898499457032) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1056887) (lf 9002902914162754109482) (lf 1056887) (lf 1056887)) (lf 136350381572140))) (node (node (node (lf 9597689991) (lf 7526974222785304559632) (lf 9597689991) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 1099000913752653832) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8191345281055680184474) (lf 9002956940865608237068) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3162419) (lf 118760544206918) (lf 3162419) (lf 3162419))) (node (node (lf 3154239495) (lf 918839882200645656) (lf 3154239495) (lf 3154239495)) (node (lf 9076653869361651925158) (lf 105015709335608) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986798663) (lf 891794097328144404) (lf 7986798663) (lf 7986798663)) (lf 3178861)) (node (node (lf 14429905047) (lf 918834384642424872) (lf 14429905047) (lf 14429905047)) (node (lf 1441187619047669792) (lf 9002749773083725561864) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16712130775) (lf 990902979702374436) (lf 16712130775) (lf 16712130775)) (lf 783715955829489692)) (node (node (lf 2214830105) (lf 819750793317351470) (lf 2214830105) (lf 2214830105)) (node (lf 13758931085) (lf 6051198665889813790732) (lf 13758931085) (lf 13758931085)) (node (lf 3162371) (lf 891810589734125618) (lf 3162371) (lf 3162371)) (lf 1135002774548742190))) (node (node (node (lf 2751668233) (lf 1116971880478507024) (lf 2751668233) (lf 2751668233)) (node (lf 11142328850567594819598) (lf 860280997248581652) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 778319) (lf 7305649324896429572116) (lf 778319) (lf 778319)) (node (lf 3473729) (lf 1098999268914397258) (lf 3473729) (lf 3473729))) (node (node (lf 1187983) (lf 918820090991149084) (lf 1187983) (lf 1187983)) (node (lf 35737953542169) (lf 1099000918181838922) (lf 35737953542169) (lf 35737953542169)) (node (lf 15772246187) (lf 1098999265290518548) (lf 15772246187) (lf 15772246187)) (lf 3219847)) (node (node (lf 10537361547) (lf 113256140750888) (lf 10537361547) (lf 10537361547)) (node (lf 97926681115943859833552900) (lf 6789203534629336137736) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136905775325369) (lf 765703203097755686) (lf 136905775325369) (lf 136905775325369)) (lf 107214597963816)) (node (node (lf 352291) (lf 100062001020980) (lf 352291) (lf 352291)) (node (lf 50033618231379) (lf 6789140486433576091660) (lf 50033618231379) (lf 50033618231379)) (node (lf 3375377) (lf 990899682509619256) (lf 3375377) (lf 3375377)) (lf 107214598307894))))))
set_option maxRecDepth 524288 in
private def p20978 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaa21ecc51f096e15742a643858572107408b81408427130410a40fb81f6385a08fc105019903ee07d8b991dbe38641c28e1901f62e6408f8d8300ae13747778d3b04a207ec32484a3093a09c47718dad042609a431982790bc218fc117438581f62e6408f8d8300ae13747778d3b04a207ec77586491c26382c70d84b90946127c75286330bc218fc36982310bda0b0c28d83d90552372a08fc0fb17323bbc69d82510c9212e47788e19023e3a9431b85e90dc217e431985e10d2a384c70584f506de12847708dad01362b642d38e15070a30cc1e683b7018611140c6860a870b01241f1838495b313d428883c7079a3854619810b00922b62770cef1094612741408ee104d1047e251849d04e23b8c08f8dac9de303ec76f8b989ddf03ec5cc84d31dbd3b9e2cc85d08c9300bc01686491bf9384e70980fb1732128424e8ee71bfa0f441e083ed074a3812774cef90c6d3b9e07d83a717313b962cb85ba9c2703ec5cc8e131dbf0e9c6fe4ecf84a23a92709c0fb1732028c6198029015a36b477881ff0036004c7758e1b0972128424d84d31a76386412884f71d4a18cc2f086d31c2a3b3c70983710a32126426d8ee49d9f128424f8ee895b306dc06a40fb81f62b6469d84d31ddd2b6e250849b07392b6607d8eeb04163b8426a45ed86de13d424c43d98a32146c709812d1b9503ee77a8d3b1dd6386c1ec85ed01f637f476f8ef51a763bac70d83d90bda128407d8dfd00860e12345c1fb006609d410b460b87ba11d22f8c4f50a1917b625184a105820adc65f8dcb007e048401240fb81f60f1c7758e1b094212742f686330bc21aa42f8803d007e30cc65f83cb083a382c70a8ecf078517c607d83d90942126c1d08e05010a0e7408283ed18660f2c70545ed81f60f1c77a8d3b007607ec1ec84b9042a085c7738dad04de30cc091c03d1df503ee77a8d3b00760dac0fd83d91dd6386c25c80fb007a00fc6198cbf05823b6434685f10c763b5410a826f1dce36b207dcef51a7600ec0fd83d91dd6386c25c84a309420094091868b0d1a17b42f8860b0c7603ec6d68ee7042a0b0477f40fb80763c040898ad915b609bc61980fb020632fc06582c1083a06340a04f0183f6085c76a8eff856e32fc0908dca82470dac76c837f197e105c0918e129dfb13dc139850c9deb128c020821881f704040d8811d01f6032a1ecc4a3001208641ec8d3b00663bd46194efb820a033a344c6891df31bc437043d987b2018c6c182131bfa01941d08e049deb018402f800915b22b6c77a4101835604040654ef58206032c0d581a303b9084e0fe8eeb1c3612e4251849d09a634ec70c82450426085413882b71dfa36b21ecc0651c0a0e846fe83d90c93134c69d43d9802a014c0328e05074237f470c86330bc21b4c324863f00c6360c0fe84db06da00247758e1b0972128c24f824504620b0c77a8dad09ee09c424c851b1b960ab418e82610122026c6198e0b02060f640674ef5893a128c0328e0509b6018c6c186330bc218fc02981fd048a08bc13c82689dd73bec2688d3b099e37f401d836b03f6386425c84a30942127424d83a1074e3be47028b99197e01941ce83e707da382c1e484f51dea3bac6d68ee7042a0ad477ec26b064e372a773c4a3093609147734eeb89ea026c1388eea9df7133c777ceef1bf93be62678dfd1c2e128c250849b15b22b6c1d083a71c0a2e64032839d007e0fc4012811d021a021277ac6330bc21a542678dfd06d6385c250849b1dea382c1e483a1074e38145cc8065073a0f9c1da809318663bde01e8eda9deb133c6fe8e170942126c1d083a71c0a2e641f6806507393bce2b3815f05c13bc61398e189ddf385c009800b074e2e64776c10f010d3bae1da86950bc21b7c2864ee9889e1052773cd83050208ea772ce0507da0e72771c27104ea36b40508c329dc3007c00583851dbf0f7470a4edd8026002c0434edb820a021276cc4c9007210741bf4ed7883604640a04ed589960b0410b4ed38ace057c2194ed183ca0724245862b0e1e1b12767c445089e384c1b885190232102a766c6391d971b943054ec982a615540b685770a27186436786f8829b165c2304147829a00340a3408d8142032a045c08d0012022a287c3771d91124628984910a1d3b2627f80ad0781383e050811f850209a208ec11f023a07721f9c48507e5191e1048e0e8beb17d43234ec78dfa1a52762c37307151a462f086909d730dcc75c4ec38dfa1922760c37307091b761b2831a8d5b17b435645e58bca1b72330c5ed0cc13afe34b86f10d553af61da869b0c951bfe28886950dfa1b7a320c6ff0c810e1e1b983869d770dcc1ef8eb9899e0e2a1c3c3df070d3ade10182188d3717c434d46538ca61b9c3124eb586e60e22756cead18153ace37e863e9d63080c10f4eaf8246052a756c4d318853aae07c86058d960576373860482b305640ae80249d53056c0ab80249d4f036407b470180de08f20e3c1c70386163c19285ad0aa319c4387870086c70d3c1b1454b8aa2127c2a54a2d9d4e28b418382ef11a528b67538a2d05da2392753c30105d20bfc46c4e0f824214941544dfb9d4e383c1e78dfa9d4f0f341e58e0297670e841d38bb29d4b07ec1094ea3808a052a018c0311d4600a40168bde9d4700c45968033162500c60158031006e2c52750c1f106c1) (ReplayFast.packedGroup 6 0x664380848e8c271b843094f1b8c321a02512ca251e2f28447838a22944b3c5c5128959067626ac502858f14461754146888700fa07bc24786c50d8e1b2c33886d902ba16b407b80f904e6070c1924f1980c2021a78bc91b144a3c5c50885d703c60d8c34085ed091e288a225c1750b1a0ffc2254f17923628944ac8a230baa0794146888700fa123c4d586cb016e057407c4f158d3e17fa789c10f01153c4628a827e9e0b05743124ed5891e3b462d68eab8db21b1a750c64d0c5539260f780bb1c873aac247406180be01840ee4e0f8bde18826e5c1c501ed36b6324819895b3036c07b471380823ada388c5d5091d1c3e596841b16bd1c36096852f05551c16004801502951c0e1ae85d0832b07840ca46fd88f23b4237bc1e515b11bc61bb8dca8917176424546eb88f63c12373c3cd1c911b961aa8e428db709d475046cf89f236b231fc47b0c7d1b0e01b8ed4842707ec1094101807a04021c2c03907091afe1038e0e853b080414e420f83f6083a13ec35504f9097e0ff825e87730dbc1dc468583da3a9a166c353059908c60fe8230845b07f4116422f83fa08ba13fc35504fd09ee1aa827a876b0dbc1da432186a20c8210ac1fb042908460fd8210842f07ec10b42a184020a821b0c34f06c10d7e1a7835e86ff0dac1bf440986e210221cac36d072910161b88404881b0dc4206440786e2101a226c47b08990fa623f83e88c3b1a1430e46838d0a1a0a337c6850cdd186e342861a83931b3c0e446278d9e189a353c6cf0d4d19e636786be8c0f1b3c30346198d9e1862003c679000d18f633c863c8bfb19e42fe46658cf219922f7c6c30bdd17ee36185fa8d5f1b0c35746a58dce1a9232dc6e70cb51ace37b86b28d6f1bdc35b46938dee1a4a36cc7050e051af638286bc8ce71c1433946518e0a1942369c70f0da517ce38785f28d771c3c35d46b58e1e1ad234fc70f0d3d19c638786708ccf1c3c33346d78dca1baa0bdc6f102f51a5e37886968c5f1bf431745df8dfa177a354c6fd0d51172638985c88dab1c442e446d38e1a172224cc6d7093118c636a84988c5f1b4c24c462b8db61262310c6d90931072631781c88c3b18c40e445f38c5607220bdc61d02f5001e2f980068bdf17bc00345eb8bd6001a2f3c5e7000d178e2f180068bbf177c003448d83ca11e424686c70e0a18840b981970e06163c2d586c50e1e19c415c832386a20c8a192c3510649112e23d844a884711f4211442588fa10921f5c47f07d50ece1b783b2876f0dbc1db440b86e2102a243c479090d122623c8488992307c4648438986e60e220a6c48102990e2e1b9838a808f080c0234d838bba360a346c4f90d19182e1bb860a9db30dac76c468b898e1a2a366c3770d990e1e02483868097012c75b4f0f809a3b02143c35d050d086e101821a84cb081c1324269840e09a2133c20704cd1176240845c87070dcc1c143c586ee0f121dfc377077d0ef61bb83bc85bf0d6c16f42e386b60b8a172c35b05c910461bc841086730d6419c423d840a08f211cc205047108fe102823e84d7081c13542a584120a92154c209055108de1028236873f0dd41cf4437890610da21ac483086910ce241843285c30d6c17042ad84120ab2153c209054d0aae10482aa84db081c136439d86ea0e721ccc37507310e6e1ba839a87830ddc1e043c386ee0f0a20ac37908291196240846488c31204230445f8902117a231c48108c531ae1038c6a843b134410e4ed389063b4a1f1c20907c53bce1ad8ef29e1b06d40a34f0b82d2363636486158dee1852316c62d039119ae37b866a991f323c6c644e584321bb2073c4e50b09039607380e500493c2600884a11d61362625480190475324623c85dd0915323e6478c91083a3622647c41b082e323a71ec41b1c7938fe20e841b1c7d3c0678081e50da2065c314c6850c513c1e0f88efe9e0b05e42c883ff0895065605b86490329123e23c848e8713010c1c44f038d921bd637b86f49e0311e40f2848a9dc70f241e78c589d17134c7714e4b99fe392c20c8e8a9b37172c2dd4d8d992e366c20c8d8c9dff11e42ee848b0bf20d8a326c6790c990e2e027838a9df7004400c80829deb00540414ebd89ca174214fc201053d104e1bc84128bef1b0c2fb4e4381b209fa715c499046217d436d4c6b89fe02b4135421f8406134410f426183fe02441304c5598aa390c1d28e2a98ab0e9c1d18e5e97df30cc0b28bee945b315462083c918d528061398091079a3af2468ca2d11a23bd44fd830d14013bd617982fb1421234651688d1118e0bd44644ef18b96162275ec36f09f23af43464e4987963922346c1ff01360982306c6c30d190866361860c808f011c10c4eef86820c6a775c5b90a95183e33c860e9dc7013c7584bc7978e106c5eb45a5894a129c2d24ee1893a127c2d2469589ce1a5276fc13d032d3a8626384f703fe0244345825f1c273b0c3194e0b81aa17426e5c287014e03a41e04dad8136097a32fc6fd0cbd0876101804b04390b2e1a982ca9b070d3c75046558e1e195256cc479091a0654380c6c70dc31c1431040d58b2a164c25b40d181a2002c06a423b840a08ea366c0a307811a5610287008c93070c07a463f82ea1132305c0a3078517e634085ed8d9e1b322f4c0471d6116861ac85a10ba1178624083590b4617421f1c52f025a)) (q (ReplayFast.packedGroup 6 0x6c08f4b01807600e4122821315663ecc580800d002a3b6c1d38a549f6718ec3068219007213741ac835b023210640a0837f031a0f1c7d982ad001a006c08580cc9f6f041452e4fb38a2e14947d94fb59f6200ec01c84dd048a0d641ad835d05820a94153801b0a2e12b4292826d158a3ecc7528271161d3ece1b5803903fa18cc31784f7161d3ec6148835906b63ec476a8af705822a0a7d8cab315ca0dc401c84dd048a07f41ac835b06ba0a9476a82a700362a0c28b84ad006e09b41098abd0c6618bc27b8aee9f4709d47524a539dd2143201cc03914a60d6c1ae8fa28bd3134c2f44fa38472126c11b80091d692c061ac835b15660ab42928b0095c702440498abd1f462b8a7d7c2bd04291a3627c8ea10d193eb60048eb09f17099c7c58264897f3eb426084bf15413eb657684cd1549294e52980389f570d741ab828e9f531b5c2a04fa7831a11da7c2cf8512953e962b880ee9f1f02447c84f37801200540a44f339e6613c257bc35906b62bc45558ac694a73e3c5298aed15ee3cdc1d18a5a94a73e945298f3714a1294e7c783a11e6e294a7d2cf8f074a0e9c5704fa386b20d7427f80ad04d93e867c984089f3f00b415b82129f3b13dc3174f9b80123b127ccc5df0c6608527cbc4a50781277e08b82b513bd3e56319863b0bbe086405a81409f271abc31d4f918bde18ea7c7c35b06ba139c037823e9f1b00dc15d816513bd3e2e2528013047d3e260428f87802603327c1c56b08853dfe1f6850e9ef7113c3054ecd80ca0e7a751c4cf15690db61b684db0c5d2ae60db835906ae2ade2dc8348956b0f741c14ab386b20d6c558c12d0a5e0ab2557c35906ba27e2272c13f09ca1502556c1b106852aae29282a6953702440614a7d8b020c5a532c1b31d4527e6050826493bf04fc7668212843b124c278411387c2034201cc03915362acc1ad835d043a277c1ac89f900722a6c4cf8255155609940508ab704ea299201ccf4b1f022ab47458ab1156a08741ad835715722abc53e8113007210747bd89fb0a360a7c331865f04321ba409f8541061a3dfa7c0c35906b60a9c152849f001a3ac27bdcf7b05722ab2557cab906b20d6c1ab8ed51f062ab41598aaf1f020c5255acab5098212fc54d8e8b15610e26267838882270d641ad8113022e0a94556421d86b60d5c189821d06ae2abc7c2cf8505e20bdc4644f85913e0bcc4a64f8395720d6c1ab8ab51f0203bc18a8571155d3e061ad85cf06ae0c4c2c2421d86b60d5c7bd8aad15662a6c10e8ab905663dfa559cf7b155a0d6c1ab82af056e2abc55c83150b022aca10ecf7b155a0d6c1ab821d14fa0ac47bfc313155d3df6020821e9ef70d641ad82a7054a3b5424f8525001a29f47588ab905822a6a79bc35b06ba018c11b435186a2163c3694a1d943a3a92294c52d0a513aae2c785ac8d73038479b46b58b1a17540f28eaa8d4b036c35c86b50d4a1b141f585c11cf93de60b486150d92123a7bbc1890b46118278bcf1706c13dd62c783229ee715941724f4583de3d1273ec1ef091d39de2ac8155059938de0af8436945b163435146e783d605b2095ca2d0dce38dc1e78e7c824f04ac09381dc9c8b39dc63283cb1c893dc62ec8a2583d628927b7c3590302077279fc07b1e7d0d8e0f883629edb14942a64edf82ea3b7a6d6c1e10c0e189c6d64f6981723da27b5c0db1ed307847b3c711052f181407a4295852e0a542f586ad08153cb60f78f2c9ecb00f40654f579eae061c1524f6380ae08c27b0c07b02d93d5e1f18f57054d3d7e27e826a9ebb04cc7adc1df032d3d660f287109eaf14b42304f558d4a1b2a76ac121054910d60af84349d57123c337ceab0b55172633785c88d47175476a46138a7604f467f41938c26064a212c4250d45221e0b9858f110e0662318c5e50c613d4e2f7864a9ea30bb46104f4f80863b021ddc59707753d3624e84ad0a993d2e268821a9e933adc10d800b093a09a27a3c6051e611af635e86c69e8b036c07a4f438cc217aa7a0c17d02fe009279fc15102d91a8635e86a09e7b0f94267854c9e7717f43714f3987563cde28a83e88a5314a42e84f358a2a09f2799c5e50c693cc606c80f49e5f133c75a4f2184aa0c92212c6b70849390e03d80f6984307bc03d8a25891e36340b64a2380923b0250ec63d0d1d286603d8e42942319542ff45918b220eac2264a0581c20faa4f3c5a308c926ae1c789598ab2055421246bb8d76187a316c6e10c59221e2d6870b8c521c2a077c9591446289450c80ef068228440f883630d02181c1fc8a1d110d246e0bc85910649194e61082751b8503be511891b03ca3bfc508828d110e288c0f28a250ca6256419e8289135628144f380b702e6036412a81990c3e189432a815d04f6090c0774a19944a288c7908a19144a288c48d81e51dfe284419e828d051226ac502888713ce02f40b980d903323c1407a4f2d81ee0574365848e88c7060c2314f2b80fa03da794c4e7073d0eee1dd84629e4f131c13a868b1dd21442792c135032d186e30d86c09e430d047904a1d80fa03dc06d83f514393c8e12a827c9e2f181c3404653944a194c1a08f169e433c1c50843638bba0d8a329c91b144607945128f21110e3bfc508833d051226ac50289e7016e05cc12a81990ca609da790c91b1446079477f828d14213c7e0ae80f69e3b) (q (ReplayFast.packedGroup 6 0x7ec13a82c10d8618cc31c86a90dae0d362048541084215ac21f42c99a02340c6438b4317e61464156868b0c721b5c2a082c90ad6108421c8cf4855b09d415b82bd055a32c466182ab059e0c741938c93193a090c18fc4f71d4a384c13042c98a321a2c31986390d521b5c2028543088a169c2378cfa855b0adc1548cb0853b0ad41548df48537159c71b425d893a126c1f6839d00260f0212dc09309ea0f3437f83b484b300cc0168b1c845b0d6c1ab8312828308b410a408f8c8218d2029ca43012e023c5638a6d150600dc15a811715ce050411280530c6612fc10a405380723acc32f829f092a145c28e823115ca014c02b805d14a22b8401e8103084e104c1cd83f504af006c067422d8cbe18ca112c039048a2bb20a0ca4315ce29b404b8ac700720d6c1ab82c515ae05041128a7d15e108965578abd0a36132c01c81fd06ba2bbc13884f70d861e84319862f044e24b20a0c097158e00e41628ad714da2abc55e811714860ad401b835906ae088c0a08af10996146c10a8aeb0c6618dc0db865f1df20d2415085a704aa09742858aee82830d6c1ab8a7c811f290c04b8039007613340a08a6914c20ad408b822514ce023c53582c5048208543198eb30cbe0a7c24a85170a3a08c4539805300ba29bc53a835906ba109c1cf8413094a006c136408f811e107453b8a75045a29ea047c09714d208945338117056a133401d836b00720d641ad835d13fa280c4f1829b04460854319863d011d089608b82b5044a00e41ac835b06ba27f45018a2713c5089608b82b5099a00ec20c841d14e629dc53a8a7b0a460894535822d8b023baa112c039058a090410a86331d66197c763829f053a125c24a822d0462096c029805d14de109c1cd841107ce111422783b914e105061ac835702820894540841d159e296c56a42258282089412c8b09036e095a12cc039048a137412c8a8d055a2ae454c42ad899a00ec1b5803903fa146c15b8417042a2a2c319862f09e613e41ed8a8684b300e412284cd00760d6c1ab82b5083a08543198eb304ae06dc5858b0314fa00e426e8add074e0b1452c8231007a014c76d425786b20d5c1a1422b82160342112caaf06b20d5c53f841d1582296c5624141955e133401d8039044a2aec53f82b5022e08ac12282150c760864306814106fe0e9c0c683c7148e292a115caaf158508961128ad1074e0e845268abf1595089611584cd00760dac01c81fd0d1e0ab408b8225048a13744ef82150c6618ec31c865f0432183436b814106fe0e9c0c681df078e095c28d85430a8218bc15085d309ee221a12bca5d1f6e0d32112c22b055a1a3c5868117099a00ec1b5803903fa0d641ae851b05921b0c10a89b3044a089c11189eb04ae096470742c98a36045c319863b0c72197c10c86d7053e0a841c2813f0a86150416282c9063e077c2e981990aee1bd431142ad855a2a3a513c25b144d1a3e15b82b5153108ae115868f15722a32347c09b00720d743478ad3056a045c4d989e3144f133401d836b03fa088c1148f9893670d641ad835d144e27a412a89b28d1f133401d827107920dfc347863d042e0ad455c8ace845708ac266803b06d62b3454382b515f609c4531422b95462a5456984cd007600e41ae8357056a29141b5822a9547133401d827115462a0455986330c761aa4306837f078e2a340db85b908ea11142278a8b0c37046c30d4ab3899a00ec01c8ea5048a2a3a551c271099a00ec1b58ab9159e0ad4531c217045708ac3194a5b836e2ada30dc51d081508ae01c81fd06b20d6c1ae89fd1406278c14d861a811f00e40fe835906ba08ac114862b0bbe13cc047826c948b08541228a45051d29562c0854a87b70f6c7bd4995854219943154095932a088c499405b83fa025402d8006948f04141a64097812e3e04521ca6306b20d5c1a181b71545025e1488097099a132c57b4097812e3eaa344c4f70a1919e600980ce869b00f47c4411f86fe1a242864097948e025c0858a60812f025c1a6811f14f200e401d80ed04820aec10a863b0bee295433c4097869a00ec523811f15662bcc0858a4314e6298404b8a5b14f5025e160809704292bce5228a7894b70d641ad8aaa948b00e412186798206296a1a6ca47023e2acc1488039148a29b45728a83006e29247d58fb11602025c10a824315e5025e28c841b02320dc401c81fd069a18cc31d86390d52086436b840908163b5c09f85410a8615540a9858d02ea077c2e985771d921be402b86790392177c04b844c960303b401b8a6d160200e27d8c29115ed2c0612082150c7617dc52a8af38206294252ac05702ca0202524c2c115ed291e1ac835b1da9186e115825d0c5d047e1ac835b1daa3ec408f8a61055b0ab41d38a48855b00f41d08a471509047e7d8803b06d600e426e8245156607f47da82130c6618ec31c82190c1a1b5c08f841d1db20e9c1d082ad0c3629545798abf807a291e082863f80ca021230dc6a90232146476b813f0c5e102420585410a86077c0a983af0b1a18fc2b8861b02d90ab6354803903fa29cc5238a6f02321464032862f0812102c21083af07360fb4538411f86b20d6c08f8a7b0a4a0e9c1568a47001a0054776411f807600e412282130c76183410c8b01155e2acc1ac835b157e2b1408c84190a4a05041bf83a7055a06341e38a4b001a) (ReplayFast.packedGroup 6 0x146402d86b10d5218f4374821309de150202dc05b0a320464204840b084211141cf83c317722f040498bd107260d3202dc2c10a3204641b5868b0c6618ec31c86a904321b5c2058ed70a8611140c685a708ea2f32003c5190232127c24e84b909360dc4047800700b607ec1608251042a18cc31d86390d5208642fd86d70812102c76b85430a821084222818d0b4e15ac21f83c308ea3a4c7398275080d016e28c81190972126c02d80df0572037410c86af1dae06341d2807681bf127424d813f0d561a5c0b183cd1a5a0f041f680de82c7126c1d28d2b073a09741f38d2d012613d41da413f881210841cf80df874a34aa06ec6ed0a3215042b580dd0c121aa429140dd8dda14642a0856d0ae215ac02d85430b52169c08c83711dae04fc0c6818f02c6037c35680dd08ee34ba06ec66304020a7c06e82a081bf102403b8421071a145a06ec4ef06a6174c32280df09ba015c11784990bd6037428186fd1479037e32582cd0cd219b4339865b064a13dc13980910932097c2f584d701be09fa02dc51902320dc45548aa71a660ae4130829f05420e1437685430a82174c2c7856b0ada148c358860f1dae04fc0c8818f02c616b438387090cd607240e3805b0ae20b321c2c51902321abc20483851ae1098628c86630cbe1abc37485410ad6148a003c4b909360e440038253049609846a0862b1a29098628c8119093e127425c849b0bc6098415545e3893e0aa2130c24b04a60e941b882610c961abc204840b084211141cf83c30be9098618e80b504c20b3c11d82811a35001e24d84b90722146408c849f093a0dc400382bf05520aac2f186b10812102c2108445073e0f0c1d285f5863a34e46ac8d51059e0c9c1e68d0d1a3e20ac26e82730d19178e18e82c30c9a17d42f18261059e350405a83271a35098618e8d15016a0c9c68340b589ee09cc13040778812102c2108445073e11c46aa400782320dc403b86ed0dde08640034077893612e41c8851902320dc42a0856b0a461ac430780079dae04fc03b8a150fd202d400345238a3204642048421073e145e21c83a51aa50e4608c837103f60b041288390811f146408c8371011e148c28b8251042a18cc31d86390d52086436b840908163b5c2a18541084211140c685a70ad611d421f8c608a2f145c306825304962ffc5fc862b859e08f228bc51902321ac428b84088c1b0dc428c85230232183c2fa813f02ca2ffc15482c3059e2fe42f1c4dd1ec5148e16082bf05520aac6068bff05860b3c1938bf917f607f426e824b00ae13dc715408f811e0ae41608bfc811f146408c8371011e092c1288bf917fa303411e823b04020b0c140829f17f6197c33284f70dd218ac27685408a2f10841cf83a51805023e28c8119011e301c6138517042a186c31d8639088a086436b8ed70a8606342d3847518c1023e28c81190a461aa43748f830a81000608c849f0972126c013800d001200046078b2b04a2023c615851d056a085431986a9081210841cf83a518a1023e08c8c0f04a23e3461d808f18e508c608881dc811f094415482ab05860b3c1938c19184a137402b82710462023c75240018232127c25c8027001a0dc40008d7d17ba07ec1288f8d1c4a18346fb82a905560b0c16783271b4a372426e8057012208c432085e287230e4410a460d84a20464013851d056a08543198e990d52148e1c284088003127c25c8027001a00045af831f16be09d44d3431f84ea0ad45c7852305562dc418e8327048a0c7c5be452385760aa41678ba0880f024c1e685df00ea0302000c49f093a12e424d800d0012000420383cd09e7359412e83a51ab5101e08c83a51ab60e741cf83ed07ce10846b2809309ea0ed434c86ad0812147469a83e705560c741938d2514020fb46b240018232009c006800b00120dc40fd827504a23a947c686331d8e1aa41c882b509e6000402b80590a460e741cf83e7084210242038497088a0f0c306868f879a0ed2291ce091bc2148c6ca460d9c2237a46cc8523859e0aa2279c6a91d66009c006800b00120dc42ef8091012613cc15482ab05860e94291839f084210242038495088a08c41e18d99059e3842291c3271b7d13ce00580091bd20f0c222840708420e7c25fc3a51bc10e4631d8219027e01dc7ca89788593127c24e84b9004e00341b882c902320e4474f8d7b1d2e31c45ed8275053a1a2c7c984be853b07ec013800d056a0aec14e8df51c460b3c1558da3064e090c02b8dc71f1e3a9225fc119001610ec2108407088a0f0c74183cd14290e4608c84b9004e14641c88e951ade318c5e781fb04ea0b0428b86c3081618ec31c844504321b5c76b8543031a169c23a8e908723046424e84b90936009c006800b00120e446bc8bd918de0b0427985190232009c00580090812102c2108445073e0f0c7338e8100b2024c1a643918a32046424f849d0972126c1b884bf1d5a2c9c0fd82c10a2e10242058421088a0e7c1e18c4d18ae0e4421c856b09ea3ea424c4517858213ce358860f0c7a04fc03f8214869b0b040fd851902320dc42ef80070dd21ac41a644bf82320dc41b58b5b097e0ae415f8d311a7e0aa415582cf063a0c9c6898d2303fa015c27b827301223d4c13044bf86d6146408c838508121ac4354860f0dd23b5c2a1818d0b4e11dc6b94385884210ea1b5c5190232)))) (q (q (ReplayFast.packedGroup 6 0x9c0058371012601d41378dc904d609a418e8327050237dc6d2851d056a015c7a182a080eb024c20d8e9d1d3209440fd8119004e00241b88ea50c6618ec2ef85fb00b239ac1cf842d01262c3c5888075017e063423882c908ed0156004800b001a009c001841b000a12e424d8055074a094401382751d4a18dc77c8009031e2bfc57e8e791cfe39641ce839f07e210bc06081a5038d03060048aff15fa39e473f8e59073e11c423b842d059101561d2849d00160f0c20d848104ba398457c80dd1cc9001608c849f093a12e424d83711d3e35ec6388bdb04ea0a74002400781260f3406040058012001c34586330d523acc0fd8119004e002c1b880051b46015c2ef80910126371c74183c3088a015413c822f092a13842068e6908420e7a02ac00b04d100160048004800f090c6d18005847609e414086db1b8d000e24f849d0972000c6808d03190e2d0c5f982ad04ea1a2c67d86330c763b1c2fd800519ce0f0c2298cf5151e2a44047400581260f3405a81630181000e24d837100062d145968b47162609d428c8007167e1a2c31b86351df2179406f84b9000a0f3402a8b3a81bf0914597823b04f20a0436d8b3080ab12e412e8b3909b60862002c4910a1a14cc10e4003893e127425c849b0006001402a849d0972126c08d8c8104ba037a08dc25104ea3a9431b86351df2179408d8ce3074a335c1ce839f07e210bc10a42c98b2e1742130c46f030611da10acce507fa0854130850b0b4e09b623784770306119210acce5042a142c130c49304333e0c2784215950e2a242d3846f08ee11540e3c1af03b9058e1f380ed07f5046e1e183c1074a12041f68cd919b62a1406ec453011f174403bc4430abe10ea02acce907820e941f68cde800b0dc404980051a0a322428c81fb00ee18cc32f805509f2327c06e8cb3056e046c15085df063a015c13682811929015603b86390dae18cc763865f19fa07ec28c8a971526024c1b8862f09b2135c26d84dd19be0e741f383b9088a100c22385df00aa11bc2d3808f027e32ca047c2b7053e14fc2b8856f0b920b3203bc251042a3e7c659400582c6322c28c8c8500ee1a7434c8ec70d3617f435683a518fe0e7c21086df079a13d40498371000a188426e8c75011e144406185a71f4d023e1398c77050209a2002c0050402103463c8445027d01de05a83e7073a037a02dca531d49000e24e84b909362fd45ef8bf7011e18cc31b8bf11df2000c1d28bea80073acc0e3839d073e108400183ed17d9000e1f386a91d8e146427a805b088a0ee4001840c80b711bc2d3850a8003127c24e84b90936009c006800b00120dc4164800100b601dc5fa8bdf17ee07ec28c808f0c661aa41308bed09ea18bc26d8beb073e108410c840517ca111409f8bf084c30f0c2228405074a10841cf8bea838f09441388be304d209e41408be109ba015c117408f84a2127c25c8f9f1d4a2f9413880dd17c501de24f849d0972126c03b8d051912023c1d28cde811f094428c839d073e0f9c2108219196608540e3863319d21aa404783c28433094428c811b1f423e7a0e3c09304a207ec28c8371042a18cc31c8ec70d521b5c10c8405075e11143178cfd09ba32540e382bd05520b3c66241c7838e150a10cc3b3088a04fc67e42159d4a09bc64f80dd864e0aaa03bc49f093a12e424d837100ee03746458519074a31fc1ce839f04ba0f9c2108c8109ea0f3405a882b0d321a6c36b86ad0c42101427584450a7a32140e3c5a708dd037606e816319d60f041f68191874a33820b1c25104ea3a9431b8ef9031d037612882751d4a18dc77c80dd031e0e940b1418f89ea0f3428641638a32094413a8ea50c661aa466b839f084210142228ce5027f11bc238833f0555037628c825104ea3a9431986a9078611142028421073e0e9421d8cd880ef127425c849b00ee18cc06e82511f4503766458c790a32046c06e8c8107820fb406fc3a518fd037604984f5079a0e9463f839d073e0f9c21083b51d7e102203bc49d09360dc43548077191631e428c82010236186c204844508420f0c1cf8c8118fe024c02c85de80ef1aa424e84b906e207ec12882751d4a18ec2fd8077196a046c30d8407088a0f0c675407789723b1c24e8077056e03741d28ca681bb126c1ce825d07ce32a405ac09309ea1a3a03bc51904ea094475286390dae18ec2fd81fb0d52150c2a085a70ad601dc6568caf087211bc210808f888a101203bc6a906e2046c30d8409080e111421083c30872338a02dc49f093a12e41b88b45165a2d1c58982750a32001c34586330c7618e476186a90bf61b5c2a185a71682016c599861b088a0f0c23a8b3b031a024c1e680c280b70aac18e8327016a2cc2003c1fb093e12e415b82bd16662cd415482ab059e0c741938b2f1662137427b8ea10169000624f849d0972126c013800d0016002408c80010a32001c02d8b5d162a01dc35886a90c1e1934374808f05722d34155831d064e02d45a5408f8a323b5c2a1818d0b4e11dc5ac407786e210242058421088a0e7c1e18b5316aa136c04984f5079a20ac1c98e0e80b7146408c837103f60b0402d8b2900ee10242058421088a0e7c1e18b1f1642136c27a8499164a1b5c76585431dae169c0c6847480ef0b040fd86b10d5a1aa431e86e904261b0c2a1854109da141424c405b8582) (q (ReplayFast.packedGroup 6 0x1092358c4d91b1511ae0a885d514490ea627783a888c711ac23146af9e0a05ba2d8c5d90a1214d42d846ad9e161222355c15f05c913b60998f590d921b1c30a86e102ce0704240445588aa13b41d280b28bcb1aac2f289048d5704cc09a89a68c630c442c244eb83d6079c438445589d618c43558d7a826f1c0422a40b3816604da355c2b9058234c2279c33d0555109621283ea82ff006c0bf84f28cc7054451241938266064a261cf1b098518c62758c8689db13b4331419383be064c0b443ad875a18c208acc5502291aa61d383a51a89047608e81608bbb1774512469b9bf630e461683c9186115ce5ec8bbf079a2c9a289c16d0a2615ca34cc15f05c51a5e6378c450742313a347cbd91c9a0e8c733468d80762eaa302c1ef01e3123c30280f08653199c166419d9d0231bc1e58e4c833704a419440b3841602cc5a382b5171d05be0cd81bb033900de01b8ea482d705bc0de816a8cdb07040cb448d8baa1232334ce21173e0e9c7014665857231da331cd5b18fe0ae4695461b813e186a330c043010918666a68c0d0796358a307c4670b75179e0c483388bc7178c6ba435180de08ea0e4c581063505ee035860e826f02cc5af4115979e2ecc5d3409997762f6c1d08bae80e714d42e980db08fe079c2b986f90de6186435381c906a21b4c0b4816d07d2045404c858d026604dc039817b0bcd197e036842f073d0ca619482aa8c9b05447a8464b8016004c04446458b021352321c5d90c8307ac247422f801208ba31cc2ff126918d6183892e8c430ae4684461b8346032a2f7c0450bdd183e169823c8c1b1bcc37d86670d060b340de83608c130cb4135439183d20e422fecc7117e60ae461445f9836e03422fbc3a5074e38c22fac5711d3117be0d881430bd7006c06542c98592123a2f2c139121915de2ab85768bc735241e48d5e8b9317246a383cd180117261e783c9180916b605080ce8b53394474283cb18e5164609282a88adf01941ce456d83ce28622a1c1e71e7d15061ae86f089a704a4269410382063d9229fc0331f450ab601a82ac8a7b0d6477340c183f60302291c0e11e7114760bc8590891711e4245409184e602421dac02d0769096601d82588777119c1dd41ff83fe1b3a28bc1fb0d85097e1a2834b03020ce2048c09109ee097a21ac44f0785052e08e814a835b159c21a4109891e3d541f540cd87c2006c0068109035a0332288c2bb057e2d7a286c07f05ee1b9a285c06d0735140e0e881cd037113e603481dc89e705240dc44ed89da0adc15a8ce089db329c1608de089d713ac6fa82c1196113ae15b82b51a0513661d383a31b21135e01c824504822b7a269c1d703aa132e29482aa898707a40b444b9840a0dd427380d489331d543ab84b6892f125c24c8a0b0266238224cc13d026a232224bc895122e04e44904495814209aa249c17508a912060f2819688eb07bc388445583ca06621c5c4d30715111e0248eba887f00f40318eda88730f74760440d814209a2205c2cf054d10261d08ae8880f07fc25d8f9c880b086457444038036050a200cec7016900fe01f8ef50291096e0c6825a87730f747a743b589823b3a1d9c4c11d490ebe08783fa872707c41c8c5dd06c217e4648431f890612147cd839a809f134c027831e870b036c796438184322c121bfc281047d0dae2608033042d0d3609082aa866b18743688488863f0f7476242c99e0615da161c15303d617547bc42ad87960dfa150c36506950a7e090829d8a4a0aaa12dc5a708e508be00980ca843b2c1c10cc48308750856005849d1d89071e01d8a1d06fd058e0908148828314942a7411f81c23cd208dc0650735037e262811e81bb01bc79440c184ea1b0a05fc26f16f502ce05982b705722cb2059cb3305822d3203ac04300ea026c1ee8bd680eb02cc021804f004e002c00480bf16ba2f6426582c10836146408c80750c6618e435486d708121504210856b087e2f4205fc0b30836026c02184c3017e0dac1ee8bcc817f026c021804f07ba2d62059c09b07ba01340218b408137000c1c140818b2e117203ac2c103f61b0c109826f048a2dec5b7828104d20156252823a800b13fc1e140038092010c027804d004e0034005800906f60ff425c849d093e133c1c080010006106c002800717ba2f1c3878a5f16562f4c52e831f04ea1a2c31b8ef9031e2f0c06e83c2800f0024005800d004e000c20d8005000e31cc1fe841b0972303c128849d00aa3a9431983a518a2126c1ce8ec7093e01d424b84010a3a30ac1f3849d04ba31641dc809b184a09ac19a833308ca24f203acc6d04a201547528633074a31441cf84210d520464206844500ea04fc615407583f6046415a86a90cbe3b0c1b882a1053e0c74161826b184a13dc31784db09ba314460c839f047e108413c840d0d9e11141e18c5880ab04641388c2504d60c7419380bf1855001e004800b001a009c001841b000a046424e837100aa35f46bb800704e634941358269063a0c9c13c82811a6a345c100851d09ba092c02b822f0c8a190c2fb85ef0cc202cc15081390101001e25c84f309ea0f3400385fd0dc61432003c3cd0126001c06180ed031a0fec23b83e70b4e096a02ac0090016003401380030836001424e84b90936015403a8e8507820e941f68e6a817f147415a8141054101d60fd81190836) (ReplayFast.packedGroup 6 0x92114c57118a1089646f8a2905da281a08ec11d03b9083e1058aa71bae0ad466a41ad840e2a1a04bc1ad06a21a6204aca7d1b7235341378c4480a714fc550835b012a083c0298ae3006608b45418225158e2bdc1608097133d089601c835b056a0894114899e845b14fc550805300662b8c107809500720d641ad8ed5158e0894114899f055e08b456b422983fa0a64149822304521e9453f422586b60d744c882931325014e29f835906ae29b45568052841f14fc550857714da2abc55e827115dd025e29f8aa1044a0d6c1ac8ab115ca0dc429f8aa10072025c0198ae3023207f41ae820f0c66177c114892c812b14fc04a80530aee2a0c550835913420ad45244095935a00e41ac835d012a0d6437949ad8a7e0d641ad89ad0aee294402945778a7e15dc5504a5186b60d644d686f38a7e2a841ab8343036229b42bbc27515dd14fe1ae8357051e086c3898eb715da126c528800907ee0e941ce8ae0884b131c529853e865307a40f688548593145421241bd8bb213bc17c82230aee0b2437981bd06512a6e79d8a9a80bb07f402e46eb8dd632d420b8caa8dd7107420c8dec8d773b7c35d86ea943f04cc50f4acf899e0e0a566c59708c9279e0c489e68b37166c2cf84b68807002c2014acb85020d42562c55f0b052b0e1278fae84ff038413f4ac186b615842e84005815a001255cc06f15712ade2af858484af003412b401d801e00740674aa7954e0b0415b8ca48d5336d46db83a516e919866348c4b074a0e8459286611881179655b86a90bc92aee433807b113d2ae6273839c956f2d6c5a883a116a52ace03f807d10992aa61978f5e954f31f415c8d28954714a415345ab80fa02ca293c52b0a4e17422a8c5510b55147e290851f0ba106660f080b7033119be2ea853b0b1e19bc2434a9781c23c42372c51504461b9233dc6e10cf60d7a54ac55d0ab612da1b0c361038a19f430a8a90952707b478b80f69523079c7b04a8f861a360a546cbdf05722ff2332c6651a312a2e1ad831911a2135c54f4a898732261627185d09243127425689208a6f14dc4c249218b2a24824c2c0ef130a14ec4c74a87840a0a1a542cc6b050d1a9e034839a84ff145435c86a704fd1c1e2558706877b13ec1de46a78d4e197253fcf91041d01160d980448a7f131c29f44638b2e118a34cc5670d310d462738350852b0dc414a499584022652518c3091371257e4af8a3114fe28da518c2f1061628c253fc2f9145129365268a8514fe28da542c30b061e237a540c2751a351be60f586f894ff0c244754a7d94fa09d41398d1c94fb30741388c00941735e45058c6e94f705b478d835e94df38fc72746538ca629ba530ca19148d29665308a5904a2090c6cf4a71853610f2512cd3f04e236ba50cca1d143229c4512495f92fa25b417a895e94ef350461c826f1b61286613a8a1894eb2f3c5b4824516ad29c61398a5a943b29c450e4a1984862862329c6531a4209cc6034a73872625ea538c27304ea2d2a537cdc318ca09bc6b84a47948e36846bc824317b1291e5238b5d048a2dba523c251148d29ae58f83a1164d29a61d383a31cd1299e4de839313a9298e49a8393127d29865b58b59048a2f5252fcc0b0486305a02ec05d1c1d297658b8245164d296e605824b17f129666b9824b1a212936452897d061a25b2523cd15049635e2123c24704822d6c5a48249169d0906523824f04822db2523ca471739091e5268253048e09346894a4d9496342c1258d3e949709441218d84948f09145b04a45948a2cdc59e8417168d2916522841d08322f2a522cbaf08362e92022c0451d5d290e0f28136944f3c1c49a4a25944a092c1288d06944b348c1218d7e943b2c641388b14943309c46084a0b84de371205fcb29017e2d72329c2710ca514be64181651a7504b6297812c93fb2dcc1388b4e905736a41388d368f7f27f441587be940b33b420b8cce890305d42404a0387463132500c13519e527f641581e903c622624efcc67079a39e2039c3070aaa054c03949b38e1a0a6a096c12d08291ede3db8436934f00f404241098baa0422302c5d900f630840e28604933300247c3498798920e94631493d9c0a385c1d08dfc924315342dd490d8796334a482cc89057234ca443c2b7196520ae0f881e503d6225240ec8d101f51fa672e8e91074a2f323e0c4dd1b1d1efe47181df12451ef673183a31c8d027e04f809d03b91ede034839c8f4302a40ee4757913204f44674755874e2c8a2f3c207041220742f388028e1f004c1ce466d8baa19b2385c38f0e16123a36bc13503ce01ec24486fb0d8e070436b470b9eaa2812383c01707391c0606c89988dff0bfc07746fd86f20dd414d87b682b70b8416f815b047505a62ea813302d119b60f581391ef115d6781857482d3077c24786c90d8e1854370866d02d11bee09a84890df336340b346f5999a33641d18b3e8de311cc1f246ef8f7e1f0425b46ed8f761ef425b46e985ea15da2f2cd570746352a2bcc5e5116a22f409e88928aeb15e42df85748dcf2ec472b83a71c4d1b8e2ea8486883f14ec09e841e8a6f14dc29a8986826f04dc24446a19eaa148a28ec51d0d42148a286c1510a191ab60f581510d591b5e3708480884b03840aa84248d9f14cc29a88cc832f16ac38581968d87163c1904391861a0e42212c38f0ab2))) (q (ReplayFast.packedGroup 6 0x1fdc2e58155104a06f43c240c7810a20a400c80110046007c05580250e660204407881f0162208c1fa81ef102a031c3b48175026d031e0588733010a20a406587cf0f5e0cfc32d8255100902ae0428829018e065c40a86ab03a604fc0558816827f0ddc1bc8acc8157021441483c706fa16e423884b3004612841b98011036a04fc3f28eb10155065e411873303de032c3e7837706f21ebc05d8f310cb617fc12a869f100a148c36740c7901e0f1c00f8011019d02160cb8769090e031c042846906690a5e0f780f4810b021414b82c787ee205214bc085103e032c3e783f9052e2042042c81f018e208c2ea80cb0f9e008c00c801f00221ccc0f7848f0d921b1436886150d3e0b1c40a8523010a0092163c0c70b4e0fd423740858d3e208c39981ef01961f3c06c85d508f2065c3b486f306aa0064254801106ea0de435e84690da6207c1fa881507d21c2c40d829b047e1fdc3a780850a860d4c03d82c708922d9a14bc6a10dc5031e41185d501961f3c40780b1018e0a5c39940c7890e065c3b480c7066b0cd44084487890e208a371c6e310450a5e06c81ef052e123a243c5d50de63b4424346f386ee0de42c786f28d7b032c3e7851507ea20520cbc82303ca17541bb8379102e1af44f3880502e6163c0cb87e48d7b205c41181e5031a169c011837300220dd41bc881f08e61af440d829b0fee1d3c0a28151026a336c66783a30df51af60f285d508961af4247482d887601dc21b40cb8516032a407c37306ee0f9409588108f4b296c1288a5e8f433c1424940cb8512032a34bc0b71ed502061bb837901010cd628487ae82ab2b042af87f71036055419a40cb8196204400f837300220ddc3d780cf0f0a3c242e4820d0fc9032e411837706e6032c39986bf102a0f9405881ef09121b2c0ae8f4481971afc40a8733104607bc06d80cb08da20a438886cb02ba03dc399807d0f09032e3b48733003e00443d780cb016e1ebc399801906e600441ba8785010e3c2434b85e500fa28741408a5c832f04f429d81968de720142c686cf93ce207a352c38f0d4a26aa35fc37506ee1942355c37506ee0fca33ac3a51c59196e7a28a11023d18661ba837701b6186230ec37506f205440a9861c8ca303a41f9461d8ff60a6c41b461987e620b2170c29d0e1a04a40a641db862215841ad82e103b617422e4c5c90c31138e2e8845708690f4617184e30ace3b320dec5570379001e1e8800681572a9c05545fd85fe0bb44ae45f5860e25322d5c5f51d2910ce2af843285230a44470409b81363b0212ec1ef091508c6118886500fe212a118c07d00f6226a107c5670d5502ae1078d4e80030f3c0008dd1079e000412e8013001602ac7768b80821b043476e40ab879e00041e68dcf04ba004c2d580ab074a37341f6839a81570f3c00085ab0ca20f3c00083cd1b9e097405380ab00a62b241e383ed085e08c41fd425d8b560f3c00080531592374c1e68dcf078e15dc7898b8104ba17f430e8651874a373230ec577085a17422fec05315920e946e683ed1511177e1d28b808b570f3c0008dd48aef13ec22983c289cb0fb455c44358a4e10521f7c0a707de0efa12ec3cf1ba200061e38f0f000232c41e683c7086a0e9400083cd078e09740038f0f194d09767878ca8800f09741f68ec50012002c7cb839c80030f1c0008003801a3b02000c5ab0aee01c41e3838b025e0f341e780b1000e13941c18acf1d8200040018de28b87133c2a740078b5615dc1e684e50aee0f1c09783cd0162001c1c18003878e097476080031bd60e946ed400780e20e2c6f18383159e001c76044e58826177c21385c31be213946f345df9bca13946f745c3874a37742728dd88b570f1c24f83828aef0f1c1e6843489cb113c20a443587063d3c760849d17162e140058003086a2e1a0dfc9b31de504661ee8f0e81f3146408c84e480ab0a0402a86be81e703cc0df80f886a70d4c0a8861c889b123c35e844c852315dc1468853117a0a4444b80b711e223d47b588ef0512231406c8f6907ea239a2bbc28d10a622a445e8291112e02dc0a388cd0b5615dc2e1804704363adc24d849f09a2002400684f30bfa094c125828906ca08ec60945c38b5622f445488cd041a0cf446e828d10a60a4444b80b705120d94462824701b20954110827b04ee194432b45ab917a22a4466820d067a0a344298291112e02dc38985ab0106004c03180cb17f2302c124836517fd16ae46e828d10a60a4444b88bd016e002c01e8289118a099412a8bfa8aef22f445488cd041a0a440a3833d051a214c44b80b70aee011c10d8b1309a20d9459582bf163515de46e828d10a622f41488897016e2c5414488c504aa27e45a543238b860c8a148c57711e60d041ab828d05120cec1b282911e960c8655b843b0b150a4646288bd11ba095442980d9119a22a4106829104ca099c00580130036127425680830292153c15585aa852323d446e858f118a22a44668d1b05d623542b0832105220acc0ad8d25094f126c253854e86432a741908d190cea196c13d822105c6055c2654577917a0d0447a88cd0d9e15ac2a58365115208341828d431d6e011c10d833b001630ec24e826b1c4a09cc6d940a584ca02943d0453f862215842c4441188a2104214cc29901de0c3c4a7429986060c1c4be422d825a0a6a012c811101e) (q (ReplayFast.packedGroup 6 0xc3c28942ad8f8a0a4c156422786ca1f1411387df0a6a1f740fe87cb041208140e387c905261e7c3bd82ad8412080c175820d1a4d089e11383410ebd089e3e28745044e1f740c68021001e0c1c099814306ca08241018ca3056e31ea113c7c5044e04cc3a2422783fa1f2c0b987451eb6187c33886230cd61f140fe87cb02e60634010800f0e8a050c11382e706221f240a8829306460b2a113c209040a071c3e487c505da0a4c0998ca283fb1f1419d875f01121f5c0ba8021001e0cf43ef879f0b1a1d140a18f5d0266189c38487df0f8a12d410482030946081c3e8854f0a76133464582710b5d02260c4808882ab109c06e414f89fa10320a2c24b04a2343a078c57b0ba1035e2ae84e881a71c7403e875c81971e6c03e873e818f168c1a340898412081c2d18338804b079405c80f08047119422f859708ed007e1d28df880330e8461740118046034c044801f00220064783873c80330fdc14580c7004a088c00c40259e0e1f6a00ccf070fb605140aa837506f220cc54b86590c2a19ac73b883d0abe10dc3ad814f03d205b2008c02501960064254823d06e600441ba828d0e5a021c393822316ca2db41d08b62804703b40448019003e0044043802307fe0cd4063cf070ffd008e008801901da021c06380d30112007c254823d02aa0dcc1ba80d70b0202640fe8023176e2d941228f0916a507f61b98bab16c609147848b50804702240698019003e12a411e83a116da07f41138bd906f22f2420b851906ee2efc264802306d20f2427a862f0d0e3b641568b43164e29945ea40d78112004400c80ed010e0ffa069c089003e1dfc06987210e8205140a88a9103ce185c0ae80f715b2035c355878c81a71d040a881450f32177423d4089828a0dcc1ba808901a60d3c6fc40d3828a0dcc1d183a51c0102260448071018e05542c08019003e12a411e814506e60dd41bc83f705160fe406983e90e821e643bf87890f220df41d686ad074a29ba1f4c07f0e8e088c3a543ad80e2031c0aa83750032007c254823d06e6034c0fe85810ad60da41bc84491c5238bc71985190496137425e878d0f120eb427840d38d6213641d28d8681130fa42258740803f055400f831106ea0de414d80d3004a07a4008801901120514231877d0fd6054c03f8a7a88c712840088eb1004a051425984a1095e0dcc25483750bca0e4c3cc820d0dd90fa603f807b0e41034e008801901121284758837306ea1d043a485e5041a1d0a00fc01f02aa0fa40da8d890d7e3bec1ba83790536034c1ff807f089701f438d43e99df60dd41bc829b028a12cc25084af0952076435580d30896126438d875300fa0fa2225c07f07ff05141b9837506a62e42069cefb028a0dd43a0872101a60ffa00fc01f06ea0fdc0a2801900221d0c37e87790f66022403f83e8803f0dd41bc829b002200640448f0906ea0fdc0a2801f095e0dcc14582691b12091c06985e5021636ac1378c2e87ff01ec5c943e9871e2e4a1a9cb9307422e721a7c14506ea077e1d183a71c0d056e4fe8b9e828b056c0a2879905fa1fc20adcf07028b032c0128d8900220b9c1468019010e05143a08f09048d05160a282e702aa12cc01184a905560d3c2b081df0196056a1a7c34f0efa0bb43bf434f86060bdc3f042e3943a02fa162c3a71b7505160a281df86120bfc3be41b58ac20b8a0a2c025067605143b5837906ee279c1ba802506760514162829b08c60d3c181828d0f2a077c0ba8f5d0c3e18740da873707d217ca1a7c1df06f20ddc4f383750536118c01280cb0fda1f1c1a987a70fd605d40a9834f051a1caa1a7c0d90c5a0662162c7fb05ee0bb43be4145804600440a285a906f20ddc4f384b309420dd42a782c505360d3c09c830308961dd43b7876d0a760ffc678444b804600440a284b30942153c3ce84730c250d3e3f987610fda1fac0ef817508961b043148f24858b12cc2d484a10a9e008c0088145019600641b984a906f20aa411f8c8f069e0bb416287610dd604d4652434f8966008c15485a90942153c008814510021d8c3f0853b026a32d41578eb1191506d61a78355036916a619e80248b0f16a47718e3b079a311a291c1ef04ba02ec7a341558886055228ecba9176a0e845ea44cd98ee326415b8ca0890f0c0c18780ee88fb1454385447b851a0092231c47d08f620e2224c37306ea0ddc37343eb8bae2a4a1f4c0d70c310d4e1a7835501961f1a19ac3650049075e0eb85d0858f09d461941c78ac20b7a0dac0cb0fa5065e26681c682ab031c0878efb018d04de72281371c6a0f3461f4137879204da02dc02d098e016a09fc5d51e3904de1e78c5281a71e4c1c7878c818f0dcc1ba81148157172c2c34085817603ca040c443022900960638769010a20a406587cf003e12bc1b9801106ee0de413487af004a207c4f38081100a205c40880d304aa0df405e8c1c804b032c3e78137102a208c063876903ca02ac0118019003e004424486c50d3e148c012413787ee02aa063c0ab058e021441480c701961f3c1bb80851052118c40f80ab0046006400f80110a3a00961fc8024818f0cfc402408188ce0202055c0cb0f9e1ccc06c808510520d540118019003e00441ba83790156009435e80c708da119c3b4881f104607840ba847b07ea205424486c50d3e17cc1f5814f071e206c241829b086e) (ReplayFast.packedGroup 6 0x41c07e819e88b703542dd444d84ea13d421240d381a631ca225c201055110d622d8422880b101421a8c4f04de36f221ac27104ea307a211c4fb0789102622c81d6880f165c0c54405980635641398d1e87ff0c9c38640e581ca0a1a1dfc28108bd0ec60358067033d0ebe199819e871f006c0a44381940a33fa1bec5610c610d561e083bf09f611821a7c52f16ad084626382108237046c23d433582362612078c11b01e10c9608d8aa28647046c271431f823610d208ec11b0239029608d80a484fb046c265409f8236027a13dc11b0a4d092608d851e848b046c544421d82363c6210cc11b1581080e08d853c811f046c0474201823614a20fcc11b1edd049e08d812680c3046c03041e382361c0a0eec11b1d79070608d83fe8377046c2d041ad823617420cfc11b03b906660f1867b069d052e08d819f029505e608d847b0739046e10c819906f61214241817902362bd4204821c833310140bc8381090a0f741d74179843205e20c9c9a3072626a20bcca570702120c242821d074a0e9c57a8ae907ba0e6424d831e82ef14642034175941a0e3c5044143801208ea09dc2ed1455021e01e8679010d04c60048678823f3b041c1800915b50426127824d0ae503e626b824881c7175461040e1920a0b0444340d397ea0b04606408d83560232044c2bf02ca03e2039c27d0b8a3c8202ec0b71ecd015e1608ca2803b165c307401784e635f2007c0170eee015c10184a3040e003c1fa87871d8a007404a837d0f1d015e070807300ae017404480d31e0e1d9a069c1ef01c6034c08480b71e620574365867f1eb20d8c41388030b32179a069c11f0645022604480e280bb0384039805701c60174044c7bb10161dc405b808903c23cc441f860102ea1b840cc405d80ae038c07080d900e607bc02e8765067a1dcc23a86cb02ba034c07b405d83de038c02e8109016e3cc4300815d0dc21b2c7ac8131100e196c0d6833502dd04c6044833d108104263d580890f7101760f7847901c603641aa8175023e1eac3d88717067a14543e187a31eb21754516858d02121ad4362844d1e0213d4369853900b9047e0f780e3016e1e8479840e180e6015c07183550e3a1cd438a873b0e5e079423f80e10a2a022439c81750e46064c19e873f0e523d642ea8a2d0b1a042435a86c5089a3c0428385050da601762988245076204ec09884df00b901ce039805701c61c7439a873b0e4607940b98255023e197432b85ed0ce63c842de848e80e7015c071807310621eec3b8825503c202dc08f8a111e6101ce02b84a100e6032e00b877680e707bc07182550cb6047c05b865d0c0e034c56c405781c6112c19d834100ae1cfc3e1880d106a211412a81ef023e197430380cb15b1015e225833b01c60d5410481f9040a06ec02b88310e321eec40587ef0a2a095408f86570ce61b0c14987fd041e050c41d875900e6210a02bc33b00ae005c3c040578baa07bc07180d90b1e12a43d887e704aa12ac417848f0cde1b2436286cb0d6e1954338815d04fa09ec19286c301ea03dc2e381c102f205dc01480570402108a255c5d50412081410787f90c9a1d42254c58f0baa11e407183550412081428a84a90cba1b5408f825509561ed410787a90dca1dda255c4b5094612c425585550ab21bbc0a187a8895317542f68e7c8377038c39a873b0e461cbc2ea858f04aa047c32e86570bda19cc79081bb091d112e22580170f2d112e783844a8943005c3c544998a12282a23dc06d09f1118e05c8dac88bf02b427f8268889b05d40f2844c8897005c3c1433986620d1a17ac5db06720bd42ab860c889304e417f815309860d7a008c0110b3510460088f40881b004454a43ff8022382a1ecc01107b1035600880d487d300447544159802205621d6c011096d0de65468c0e866b04f440442458412080c10282c10c410086010800f0291020e661824518f5005e00b8203040a003c1bc83350106091a08bc1170a3626521bcc0e304f20d9419a828e86ef07a453d437586ca0c4a124c039154a092454f41d783aa075a09fc1e5027d0da62608ac284830da412043298a5610420f8c1f106510a560508aa881cb004413c80e301c90806100829486e707942764369849a292a1a7c1e31dbd0ce62ed86e8866b042c19a8203040a081c0878a60866b1eec14683239e0e1eb20d6c0e30fc609543d141939e0e1cc20a1c209040a0c440e340e381c6050c19188208287050c0c980e31062005c1018205001e0a2c39d879701b607b40d680b101ea0574043867f048e0b9c1af41ad866a038c102814305161e5c0d680170406081c007808714310cd6071820502860a2c3cb80170406003c0438a46835b1eec071c143066a038c0d64335866a1c7c0f783231dfe1e0a19ac1430326082400b8203040a003c1918083048e0b9c1c9873110261d340f7807915b2180c30a816d02a2054c3fa820f10310c8e144814285bf036c54942ad984609c460542278f4a297458a41fd83b20a1a0c9c0e90359050e3ec819302863bfc3e6419382861f340f887d882871e7c3bd81430f9207f43e583650559050e1b287450412081410787d502a607f43e580210406081c00781c705be1f742a982270fbe0d043af81430f8a1e7c0b98133060e31ec0c9826f1935089e3a287dd02a6174c3a28227051a1c943bd81e700f2))))) (q (q (q (ReplayFast.packedGroup 6 0x16d4290834b068a17840af40f983e603e412385a90a5608e423f85b5066216940c1834883e73d2c27641bd8b1616247788f4b0ac216a20becd3b1c2e09445cc417582ea271418488c082eb0c2c18788b8815f24d444d82f31261014605f828d051601440be81bd07ee0d0c1ac8599040612ac0ba80ae83d3088411c812f80720772057c2e7062a157c057812e837b014414681bd063505f6146831b03d201440f9828b06ea03fc10c85970b26057e1ad843b02be067c0be819b063e083c1a8829a83d301440dec3750ac2160c2da8218825f26744da89d70592274a065c0cb1386267449f89b513b2088c27782f481970e4c4d789c5126a06f44cb405187f20a3418d828d0696014414681f30216032c2bf8f0f070604bc0dc847b068904be1d581d6819701441ba8561159e160a028c28d06960a340f9805101fe116421d40af872626fc4d78997059226ea028c1f3021e0a3414580bf07ee042c07f845905ce032c12285831e960d141ba81f90bc2086419683bd015e01440f4812f058509162e585cf048a0452224c45308dd07a64e188bf13ae26a44ea81e908910b0e1c989bf11720b0c4e34555939e3c1c4dc40af83a202bc1f44503973638741288d3c88b30d142cd8374881f3ccc10943ab86620d240c18ee087333c1c51e434f890e0d3c17e830511c90d3e077830f06162322199c40f029909fe13882751845050e1c485848113086c75b849b028500ae0158088830b380c61682731b5105d62b3843c82cb13f40d6410796362d3c13a8b9e817f042c0c2828b02ca041c1fc83f7021e03fc1468111017e3a2c1d540bf8432158405f8f0f04fe0d0c1a281750b6e134c0dc427f84060cc41a5847b037105d61718653159e15841ad8343068a16dc28182e504422ae40ba8405074a11620c2c10702ca0a2c29a8218820f042c083810f1d1605941fb828b051a3d24156850f0abe086c18984d10b09041e0b283f907ee041c145810f01fe0a340888313030908562c185cf069d061617185c50a7a02fc7878acf0b0a2adc2e7855b0aba0e642ab82a90aaa06141534107821e044414680ff051605941fc83f70626085419985af04fe041c2d68f0f159e155e55b84550ba50cce1ac83330aad08562ce82150b59174e4aa894b128a0b244a8453d84a609345058539981609cc691445987063b0404d849f001a14e4215841508b2067a29ccc5d1ad209bc6e04337931a3c1c4bb40bf8b5a025455c80bf14c2171a083c59d06b2041c19b824501e212ac55b41078236041c0cf43af88fe2adc122434f8b062b141a7427f8b12162c77885cf0abe2b3c12285ac82cb05941fb827f075d143e1cc839b09363eb21d7ce8b021e042c1d5c21b1d6e126c004839d055b14141628273094509fe0b2828b1e910596088828d01fe043c145810b07f20fdc1568165075d05d62028455068a165c28581751e0e27945108a1b075609fa285ca071e0e285a1d7c4430ca50d3e2e5824482cb0594196c34f06b614d4196853c87232ae41cc850b1ee50d3e1ad8267014a13f429c41658a1e0e4410a834f088216f452685d302c90d3e1ad83ae82cb16f4787830102ca0d3c2f343018602227a1a7cbef04ea0d3a180c8a3060222c22f3cb5704ea2c8a2eec95b11660c1c4c745d3821216866b7825316ad0e46287835b072216841d7c15f075e3bca2d0c441026e29342de43918a1e0d6c1338265014a1294009815f04761104123813707210ab614685a1062a0ab22e8c239046e126c7cd45c792f63c1c4b642ad821623442e240bf817e28741e783a7055902fe05f83a71415171653b85c504e62a022e2cbff04e2306a2dece19058e34ea2d0c28d021e0a2c08583f907ee16822d7c24701f216a47c583370a55168618c85a0842b099c10a82648b53091c07c85a88b5b179425182750a09168629a88d10b42091c54585a983ba08e22d0c50f07221a6c760800b04d212741c14391914a25ec4be839112d916761338265094a1c3a2cdc15f03f102a605486088b1b01ec439456b8a020eb22b2c0a904d5158e05183f28ab3165c1a444f986b206b40ddc1bb09f112de2e584b6895f12bc052423f81ce16142b0823e8a6b13f429a44b78a0212da2abc19f0aab0494225455390d20bb4424453d833e14e616a81ac8a6b0cbc133427b84f6104a298c11b073d14be124854d093615a2295c3b1046d14a62e5832b05c90d561aa812a8a4f16dc0d6451f896e06b228ccd431a4e0ae463d45058a0a29ac1d38a028a2b0414080803d0439120e75b821b0012120a289c84905e621a2283c1dd0479141661e8c43074a2c7227fc381083a392a09dca0f0276238a27cc59d075913c622184ed956e10ea271c9871645137e0f5884e82cb05945e844d99572045226bc90d19d1132e5f48bf507922fb2264c3350739130e2618cd116860e8c66e44c389860e9c1d08b3889872cdc1d28cc8896f15942b183ac896b13ec0d644b38df21902258c57d035912be196819e895715fc0d644a982b2142a251c68f0bee2eb41d08bb8858b1aa425182c516ed128e1d083a316f112866318755187d121627480d482c310bc0b04483893608f20b2c16519ed008e0118470830b06140cf4411847a10441f4819e88ff172c2c2447b84061784237447980920f7c2d644758242112a230c2490759041e217839a81fb) (ReplayFast.packedGroup 6 0x6b2249c5cb0ab60ef2245c5350359121e32880e915090b0e161819e836306c4068447d836e0bc223ac0bd01762162163c051045e03441fa839c82fb05f42d0824f058d0e360748286814b02942e24387915e212444888b30d2e229a196c2fb045d0c260d683350ad1005e60780171a490c1e085847885e3042c08942ef821617e2176c28906a10b1e1268bce852f0a5c45882ef11410a5e183859a82a7135c2f940fb8ade03ec46482f1118d03ee18482f713f502ae5a78ba1056e0b045bf84751669029629e82e2812f025c2438097014a24bc23e82fd0a7e0baa052c097014a22d419684ff05ee02ac10c899e814b025c0288231173213fc304409782a6029404b80ef12ae227c2ec81eb091e1b2c368815d0d062a3c4a6805105d9025e0a980a5012e03ec180860900a2163445888af10920bbc2ec81ef1cfa228436386cb0db205742d885dd0682224405b8a4303860a5a052c153014a03bc277805115662f3a052c09702a6124c307409782a63d2c052809701de255c44f81eb058e143c24586cb00a20574176c867051201ec7538944812f054c0528f4b058e025c18040a582a6183c052830082a7162c07d8ef109fe054c4ab889f03d60144433821900f63e1424482890d9625140ae8ea682a703ec27f8f4b05da054c4578f07114614fc2c488a10abe22ac028884903de122436486b712b20e34751811482a73bc4028821909ae16e40a940fb81f6086c16342ed85da0e1c243c56b08fb18345cc438785da121c2b68301014a01441448387128a03bc4ab889f10ce148c2ec807b05320e141fa8950870f121c176856d0602029404bc289070e22c445782ef1142025c4558051109207bc2ec889d0a4611f42f3438780a23d2c2c68b5705760abc59f8b890bde048414e83270ca502961ab8f4b048e0a241a88115099e0e1c12486530a9216d41b3833d035a3e2c16e80a48adb121c7a582c68a3f2d3c0ad8275052a2c6a176c2ed1c290b1e07d8b991a76385c1d38dfd1c320e1c163435d86ae0d7414742ed890e0bb427fcf4b00a213fc1188b57049e2f3a27fc2471de204bc10c86950472045414084cf070e194a176c051090e3d2c176892f12ae227c4338ef1043215b47c2834112a61b5c47d42ed80a2121c7a58ef10a3e0bb445788490b1208642af88a111560ba435288a3114e13fc459834111220fd405b80d1159e128227fc8490d4a229c0f785d5091e1b2435b8959071a04541fa84cf070e3b14452800901761982176cef105da054c10c84d682a714fc2c485530abe01ec0a982bb16ad0bb6176821909ae25841a084ff11f9121e2c584870c0a183e07d821b02f9181670d8e191732183407d821b1a7609d4619810b0bde32fc16080ef12ae227c30288668c1b0144118449380a21832243c58b00a2124c243860d01de2134277807d179d183624383050c1201f442b449380a2124c433889f00f62f32249c58b0ad6014418086090b1a212445888af03de0bbc12e88a10d8e1b8436c85b10bba16ec1a08597112222b405b84928b6317642d888a505120fd404b889d114e11f4455458d860e1632304cbd3057a0afc5ab804b167d15ae2b5848711820c1445a456d92ae219c4ad889f0baa01ec2b68b5704ea2f422f3c8a507ea229a0a9c2ed00f625a44b289630baa054c259451f8432147c175c5e706060bac45b45e791360bb449845d392ae3c1c4a6451f916a24bc17b899e85fb174c17e851e8b3b121c182859c851f014414744cd899a179c15a82c11b4d18066f78cf3056a35b2197c32f068917f60d781a5033d0bee0d581a3033d0be607782f901de252c17d889e8253049409445f78ac2160a2b3c567114517d614c88a48be7228417488a28b9f173c2c245e78cca349217cc30f05f1135e18185fc8997132c26b83cd079e332a2d7c23501ad155e2ab85ae881325341c989568587102416145d3934622d4184892e8b5f232c1848a068b5312d41e1459d85d623622cdc48705da259a17ec30305fa22e22b7c30305fa0bac469456b928218d444d4567872622ba2abc30305fa237a296c4230431147e31c889a86030d3c180850f8a1e0c3437f450f8bea25d227fc147140113f62da845289db086428341c18a8e0702254c4fd096111be10c831285230bf4181829085f30be4463445987da3e5c2b7435b86b6147a0f9c8bb146224da057c0af03e626bc17b88b8886b10d41f244538b96160a228ce911c820e8472e441b801a3bd2015c41b0055109638384a8851b14b414643d7889e0f5c24e83c30036127c20a412f844204ba1fcc27508490fde075819e877b0144007856a87570eac4718a0f060625ca1d5c3ab05fe0bf445743ab919e0c244ab438193be3a6209dc13b05e70bcc46782e911ad0bce17982ff13fd0d261e48e0c825304a40cf432d80fe2e6218acb91079e2e7a185cc07079a357217ac2f516420f2459442f5879e0f2c5e042c99c9613fc71e83808587049c18f428d86560a9a145c3b104750916195827c83f3114423741f386120bc445b41bd8b2e06b20bac3090725057e1c989d8828b0e4c45f40cb94ea05146ce82431add02fe100834c80a3044407f810f07ee0144146828b017e032c07cc9351e0e24fa065c0f902ea032c0af8351088605f4745811482bf091c34c8e8b0882143c49e40f9837a03e42b082190b0a)) (q (ReplayFast.packedGroup 6 0x131c0c78de9000e37841d28df4806f37d401b805f1bae0874615810b07420e9c6f08b8f00cb01944d3421d806e052c10e8d3480bf052c69a805f1856087613a8df680bf052c69a810b08f2369c1388df6806f052c69a84c115aa0ed41d98503006e2e3c0138c2b196a017c77641ff9e262e3a000cdf5043a0a046d3814b1a6a00045c781ff04de12fc61541ff829634d40008b8f043a0a046d38279076a18cc76181ff1bd20e9c1d28dd7000e3782000c14b1a6a130410e82811b4e09e46fb8271087e30ac04880011d861b7c344421d9bea3c4c10e45678ac2161225fc3a708d6375a10ecb8f06a212fa0d3ce8b00a5052e6fa8713171e0e9c7458dd680bf1c1402f80090296069c0304179835605e417d4101807a186c76e8101043915961ea80d087b306b40788f4d07b106fe34c8351037d155e78980528293052429544a580f621b224ac3cb04ae0aaa0a9c3831d82126c0a94417894a12747a6845a81531254054435799fa0d5c6674371807a041410e40a9815206e21b0c47f0b750c3e20b89c885ef30d463682bd18110a1e1b2809684430d94299418183a606041434205997e33e467a858b1f49010608780410c7d07061f18f771ead05de1b881768073088401c8205038105d60ba889284470974365815d1e55038e2ea855701c505d648782231226175432086cb02ba014442d807b03d623e40ba890905120d82166c6cb038a3c7a111c90f044624240ba88f8844723e4028885b121e01e418789110aca241c0a8850d05ee184433186670b7e0b341118289120515961888561043214cc101847f0876151c34c84b9037d0c3e187805110b601e448785d91ee2155e0e28f2c86c33a9c481430d83ce01ec2ed830d06c22a4a2a9c5d90baa277229ecaa9035914e62ab896d114a0bfc4a745338116025a28fc5330aea1c42192c1ad05a20c92281c0331d490fee02883fa89d70a047a4449189221f0472f44df80f60512254c8f7033223c20afc15f1389126661e8e27079a38c2248c4db09c23672242c5bb1b361212230c341051d0a1e2b28286866b133c254846086670cd41cf42f585ea0cca211c4230de1122e4c18f0712e108b61168ef288d70f7c51141d78b66075a175c2eb0a0511961718095074e09fa0efc5a303bd11764ea8f071379077e7bb81df08c9026600f85e5057a0262191c323079a38e2225c0dd050d10d613f82e3074a1012208c365051d034e137827101a50ebe26084bd097635f2152cf7718d609ac2cf845c84ff282c29c827f141507c60f882a4846b07c411a81e711150be617c84eb115d08d60f882a511c507f625282351ee609ac0fe435787923392199cbad17460f3458e42a583de137a075c2a50895027604e80ea804b00940e186f683bb08e42d281dc85d70bac5ea824f16b1052e0ea814a830f061c19941bd86ae06f21aac20508210ae61e383548397173c1d7414b8396052a08bc2b9022d10ae05b80f2882f02e443d4145828a22e2204c0b9126d101e5d08b91082e2e5a1fbcc4b18d20e9459242f989d60be21c3c6950ca20e1a1e5c19b03710b0e215842905850d66168832b03590a961ac82a4871f0e845c1414987620b4c1fb412186a605241f4812105c90e1e1a8823700ce0fca1a9c00b071d0cb61f482e486470f2c1e78e8085e713ec3664013847204bc2cc8221007208e411b852b025e004c00a840685d709341298d72813302645348e33074a393a02ec1ef00b90846143828e827f070c09f41df87a611da0bcc3f102f1071e2488ee90421046e00685ea803f007c0ef8352815710a4191405380a602ac29f405380a6046c07d41619e0e0bca08dc59d00a60d5c14483670a7e025c02880f91e9615ec0788249048e122c2a981c702c20254171811b00f60e9c45984991149046e028855307ea0ab403d82eb070e004c08d81a5086905861ab8249012e03e4028832d01a2095c0d183fb053a0fc408d816105f50cb602883f5053a0bac034806d06590bae1ce849b0a9d0a7625182c504e217920e3c2eb125d014e29f80530157071c0da856102ae161414e832b0431014e0298f4b0b39014e29f80ab012e014c19080f98b6a03c2055c0510a7e091c04b805308d6159c2b6840901f219a403d851f01e202aa235c09709e20a2429f8053012e091c028857b091614f4235405380a6293c1d38ade8a9317f423b453d8a7a15241d3815a8b43271c1c989da8b3b0c8429f459b95b21c0407b44938aba124a23ac47511fe02dc436446b926208c444d893f08d6250a2a9c55310cd144e289886a896b0f5425a860a8b1b01ec451456f8d3210ea10bc4f7042d158e04e85628adb21ac1c9887082cb2abc0b28494862b0c5458d456990ee0e4c43e401f9c02007c5c840df89ee037a2adcdaf074e2dca16fc07b05bd15265128e208a7f110c04b44f9931a0e4c4bb43058b320d0a14cc2990bea232c18288ea89d313a427c43499c3e0d246ff42f983de07944234297852e167417c453d9056380a051c0a3019d14be0098576842f131c52982168a472e841608b348a1f143c15e82b31699143e5c782af16bd0a5e14b82f882a700241cf40fb81f6054c7c241e190f2272c48589cd139226944db81e10d7506ce08581b3022502f628780bd01762182287c925016e2232145c12f051513fe71083a7173d135e2a585b50a5e) (q (ReplayFast.packedGroup 6 0xa0c13240c38a4a16e401f8f3d067e14942dc82ab001a087c1a0803f0a4a0aac00d800d0412105c75c826b025629342e28554807f03e42da82b70abe00fc7458f7d043e00241998114807f00f407c85b90b6a09b410c8341007e025c1c4812b07ca05842de8554807f0cfc635834101f200f42da826d04320adc2dc803f067e2aac3298601018500fe10c81a903423cdc2af811d01fe00fc04b416182c208920bfc00b02fd0ba618689c28517078c145429393720ba44d8412388fe0c72046c03d0a42153a01ec2930b6a151c028800f0a8a03c40d682190aba103401e808d0a02028423c822f1eca0dfa046c0510ac900f60d6855d043202341de83d500a200f404b408d8aba014409180c90c3602341b880968247014423c80a10262048c1bfc37f00a50ec614785af062505e60d18178820b041404540a387aa028a1b4c07f12f50d7655c829a863f014444742cb8b320862149c5b504d901860308eec840711dc21d842f063d06f613a83b4827f10ec04b40858ae23ccc1b4407780ee23144f18303128d01de0288881118a01ec045807708222e6203bc051010a27cc44088c500f6038c4fb813f13da05b432085bf087601dc0de89e902a2150c30886670596080c4f5829313c506f6188869906a206f4116416d80f6079c36486cb0c2a05740b68223838a074a09fc39313e5017605b813f00b902160288881010a27c406d89f513e6014444081ef0446251a042c3f513e6014444089f50bb239f4365815d13de251c028888100fa02144cd430591e2287c49542cf84b609ba15bc5b503590ad618285ba80af146402b802d056a000202bc2b700ad0a36167828c81a70d7406940a386ba028a0bcc35d02f10e561ae84d686f30d741ec437186ba0dc20a4c35d029104061ae810086df0d7429e432586ba0c92199c35d06650d661ae835883bb0d740ee42c386ba0b0a1aac35d0a9102ae1ae80aa817f0d7405f40f986ba03e219ac35d09690a2e1ae828a86130d74184427b86ba09ea191c35d0b5104a61ae8128863f0d742fe42fb86ba0bea18ec35d09d90c3e1ae852685af0d7429842cd86ba145213ec35d099109be1ae850684db0d74258426986ba12aa130c35d0a55096e1ae83b084970d741aa40fd86ba03f2078c35d01e109261ae831e823b0d7408e424586ba09f204fc35d013d090e1ae8248811f0d74047420186ba0802030c35d00c106b61ae81ac833f0d740cf4235874210120c3c01b1e9a15340c383c4840f0af401641d783b21eda0e9c1e71c8506ee2e581ba80f3237c03c896c81270d741408535051e0d9c049828a817b02f41878174836f1614011c43b07f60fc411a8427085e10b40db80230bfa17342dc826c836f075c130408381063232093c127046d046603e807f10a1045e1c58a4481c30f4c0878edd08b1034e169852a802f1334069801706f209cc07041138af2130a085cacf09e1017e1eb8ab480b30f1c02f836f09ea0f241e6810b0416044c0db8c4300b209fc7a78a79098e045c04d8ec107063174005800d093e104c29e8429012d045e1038a79022e31c42dc8eeb094e0cd208bc11917e629e404d8ec107063174005800d093a127c1ff841304d609a429e8c29063a0a0421884290922045a02cc05f07920f340db8c430226042c02c811917e501661e38c63156a3d3c7518ec101360fec24d849f164e31c4004800d18ba0f9c20985170842109c3198c4d0ca21a4402c839509c208ec60b41b7878e0bbc089c05f0792391c1e681d318d1042e02f83c9078e042c723838b1ae5042e085805f07920f3423e8c428217017c1e681d3009e302a02fce7b1e1a042c62b832300be339c0858c571cf60c8c1e38d6104ea044c7378f4f177e39d455a8ea307f63b0421d849b1d060f9c0048421084e145c72b86510c660164348839509c208ec6cb4113878e026a085ce7b0216044c0db8e7a83a70f1c511409383a6024a11ac3d300b507c60f8823482431734122402180420482055c0ab04f508761668f70832311d40ba840910c9049e188828e819b137c2b440a387b6113c25683ef082a0334093405b87da0fea01bc4c11d8e1b7c2f8402d805a33547898b47074e340a016cd03006e32847458c8b1e262d1c01683a51596338201bcf13168e340c02d8bf707be17a4645802d074a338401b835080b7341468184f7032209cc10e8d051e262d1c02d83a5079a028c670421d9d16322a0c8cd031e262d1c1288c8b1e262d1c74582428147001c67540379a0601440688087050a2a6417d8b47014600dc68240a384a20e946708695043a24ba01bca9904e200dc650403d807a028a016c02d17ee0e9c2358cd4805b325c12d8191005a092c1d986371df213046828243000e063c675425b84b62fdc13a8d0484b734140858271194211e4121c3a719a9087616982d7198e0abc00041ff9cb62f141d28e8683ab316c2138c60829703741c686a70895039e25380e68187268c78389a8812707440ea84ae80d72e8415b8b7e80bf0f1c1c540558b1e17542a8891a806f0a0402a828f00ce01ac1b384ae80671a2c31d85fb0c663b1c01984f501260edc79380c3088a096a000c14b1a6a00046c08037048607fa01bc0371bae3c4c5c783a71be900de01b846b185500de02f80371e9e2e3a02fc3dd1be500de0a58d3500be00dc31b8ef91bee) (ReplayFast.packedGroup 6 0xe0c08f849b0cbe0e7c21683f10169001e01b800701363a2201bc42702a5001e7a7838b0136047c1c1849b1d8200241cf8427085a197c00383f1016a359a003cacf0716288c04d811f07ce0e0c24d8ec100120e7c21380c5085a197c787800707e202d40ea80371cd902d61878354806f09d405a83cd0d3a18f401b80c119dd03166b58e8f18be2f2c0de80070c66100473840a784e2085a04fc46f06350236130818303b9020e06c80f71e2a1ae2027ca9b0d1100ee6628cc1007632dc041804f18f5020e660803b196e0f7404182ef17cd020e66184bb198200ec65b83dd1e9e09d459a83b50c6e3be40c78cbb00be026c65e403b998a330401d847d17cd00ee66183a71986020c01d809e81072cd46618cc1010632ec070808c81072cd466183cf09ea0e8465c804118f6029c05a83e71572020c1fc40a7879e00da04fcc7b04ea3312046c3a1197100ee1d383a1166a010465c402f806a00bc01d8b14810f021c0618522810f2d3c2888b2c80e7159c07d406980d200fc173832080d30d04180406782e6095403940658512117a01ec03d11fe019c493805110be07bc032848f0e221704494828902ea245406c8ea70bfe0cf432a8f2312390196033805110be1b2c0ae806501ed019e028807d10bd019606c8289122900f648f8f07124d0046008806700a204c40328ef707f6158c067804902290046023803d00a20194033846b0c8a04c41fd8563021a15fc028800f0022035c1d88289024d00f6235805100ce021c029813100d200f407e828900d215ec01e805100ce021c02381b1068a178419a847b011a0bac2e3408d8692178c1ab82bb05d6174a034c05100ce04c4091808700a5019e034810507be019a034c06500d209b4053808d051e0a1402883b102f6027a046c289062208e424d808c814f09b42be803d00a20d941a580c9018a003c189832d07d2029a034c05102020f7c034806780ce014a034c36500ca0f7c1f083d5051e03a406b8051001e011c26a848501fe046c24984e900d1046e028800f04020eb408d8263064903fe028800f008e1354242828f01ae01a407f8263081a13a208dc051001e172c0dd816481d30f7c1ea8051008e13542088289050a0a0424981ad06ea0b4c04fc2fb023607dc0cf809f066215640c54067887e019404b8067064200f4028822f01d203f6253823a81d310ec0288289050a07dc161829b094e08f206ac58508fe15840f4409d89b62ed2033c0c501920fd4235843b0aae0144007815905f601440338285013901a61b2834480cb0194028825700d203f406a80e9023a160c2c4803d094e0e741f8803d094e04940bd82fa824b0e3420840fd80ca08aa074c11d035a05942c18589029e16642d184a7051209241898ed3073d0356034846b023a06b407e80d5023a06b4032836501d10356028800f008e139c56582ed0c56191406a80fe81fb01940288abf08d6014c06e84e702aa10bc07e82fb01a103a614a8211051e01b607483fa80d30194028806d00d20bec4cc406580ca0fd4096806900da04941cb82fb058d049621d8129024a0192096c11d073a04b42c1803d094d04b613e839b085e2ae402883650626083c053c529068a029c1a1406587ea2ae41ef805100ca014a094c3f5042904961fa803d06ca0d2c06480c5084a129c0bc411d8b96157c1994011835a00441914111861635c207fc051001e0d140dd825e81fb10dc1f881d681870aec10340ab879e065a053c5930b6e0cfc1a68595048a006c135840b0422073c24a84d30372003475b870d0b6a3c4c1ef82c914b2122a04ac5b5014e08640538547007e16d404a85250336191c2c88aab05520f8c2198327001a0054199821f1d6a02ac0b0841b0ca615e437a40ab815615e408786f4815703f432940a7812a14940538aab067a153418b881c814f02542dc82b705a20b6c16c8f6d099e025c1e88450812b029c04a85250336044407f819f05b60ada053c0a70156061c04a82b705b2155a055c1c906ca14942798125003600342dc833d05c2061c0b080c3012a066c1b3812907de047409580ab05b20ada055c21f067a16d434c81e10b8a0b9c14c8561036a0d9c14540958a4a0aa404a811101fe04a204ac52505520034555821f00360cf419f85b903820f8c0cd8161030e029c05582b9012a05d44dc89cd134a27241498198812b14940b082a9030e0034555821f064e16d404a80f104fe16d415b8235085a0c22055c5250552006c555833d064e16e40e0818702c208242dc85b5015604ac2aa85b5056e03c41ca895f085a1714086c651082102ae1e1849d06f1029e0c381610a4a16e41f28225093a029c15481c100360fd41e240a7844a151c0c381610b720f94292819b014e0eec1f6812d14e1029e112849d030e05842dc83e50a4a066c0ab82a306b20adc05582db05b205341e280a7033e043402941578b72149415582e102ad08962da820906f1061e0c3800d1e5d061e29282a9099e16e42da82090432105c1ad4161856e030c117811b0a4a0aa406882d105b20f7c77b8052825f04bc11d415780360f14296849d030d030e292833f0556030c0ab83d504ad055e1a0833f053e14942dc83cb039e030c63582a7056e0b6410840c3867e16d419282b7067e1494155801b054e055c06182fb023a066c10482d9096e133c1668052823b)))) (q (q (ReplayFast.packedGroup 6 0xd941a08289067a16e4490826701a10006144804300021044009843d01aa155a009c28908220d041b38043067a06fc009855680030a2404c833d005a01442088341050e022420d8edd04ca091400082050ca615e2021c33d00a20d9c1a080e1050e010c77280e107720a1a070c289082213c2068c2970b8a0382021c41b1dba062c0214099851211840a3402d824a0bc404c805101a200b40088eee805b3c4c04c8051036203440238257067e004423081ab03460d042358053048a0a1417d802d0b76000408182f30a16174c1a78348805b16d401682b6820702642dd84d50b2a165c25c860b0ca102662d383c7020616ec14a83f507be011c082812700a62ae400f80990bca128c162829d038e029c126824f0d19040e028811f1dba0494081411f8b6a01440938125023e111c029822f025d049e08f8410824b118408fc11f0512004418d411f80220476789853e81eb03d46ea85df1b9903360f8815f0ad2051406682e9023708743214117801e110a087c47314b101de1f0807681ff14743de83a70ce90186260840e806709d4019404380860182010c021060903ee220807081db15c402040bf86c2110a05ec07f028902ce19e809e816301640ce40a9956e104a045c58d10d5012e6af8d75079a302201fca230ae62f5402f809b179100863ab81350272246200dc1330075005e2b883a51655003e00d803f001e02f41b0833f002211840258017017e0dd4010817f03f9008601f836106ea06842308d9b08b6135402683530162008200bc04b007e02f400d85bb06c2022c17383410b26165419f8011079602a400b404b807e02f4230801b0b76114c1b0808b05ce0d042c985970b2a0cfc008804b1d16086c75b80a90372126c004800d0302105411e82c901f6299c21d82ad06ba13941fa80ec803700fc05e85bb08a60d8404582e70682164c2cb8d9b067e00440e681cf03520dd400d82e50126005c7458eb7001a105421d82c906ba10dc07d83f507da03b200bc017032603041714017802e08c4059401b848a102c00d8aa9042102f605e855d061d02f623683fb017a0c3a076c11705ea01da05ec33f0b9615842af8461034a06bc16782d7090d01de4bc80770522285203bc03d00ee01444464077873228cc4bc807f01da02f40f3828900ee3a9c301815d0c2a1b2c51e80e304ba14345208a3f145e00fc1be40bd811625e403f83991466034405e8365163503ee07d807f00fa214a07dc86f00f622a207ac0f5071e2e3207ac3a3074e377a06dc4d10281036649f889b125e03fc4a1405781b6162c020402d85ba0b3a00cc01914c5000602b8001057a00b2044ce8b0e260224029405d927e289c0878175127e0794028886500ba119c0c8893b01f61abc07a80d9051224b202ec10f02ea24fc4a18f590d921acc497848d126624ec02e83fd083d043e086893f144e05d4238893f03ca24fc24486cb02ba03b414483f50462166a07dc13d125d036e2d5807081a708a462640b1850a096c125406783a2034a017c00b005d00ce1e6803280bb06240ef402581720092016c2b3057e31e2000c02d00020ac402b40558baa3922020c98b12820154020898f1202014402e887280830144439804112fa250402a89011e0e25d4231865d0cee0a244a480d900ce0cf44b5404180a221cc02a8901128202dc1fa89811e8a057433f85ff01b60d8c4ba833d12d6010408d405580aa043c4ba405580aa25f44a0833b068225ac4c785d50a123aac38485ed116207ac3884055928201444398289067625244b5825500aa02c432d83f51301015608e8341067625ac07781f5051225244a0825500aa014443981ef131e03ec2c781b90096152c29b86a305ee09d46bb4055931e11a44c4853700a903ee2c7894102e23c8407d8676823b0b9c1b2839312e9046e1448948821f3c1c4c5403d80a2214408788cb02360cf41a088db007a22ec05b82891186229406c8255041a01043278276823723b4465810f00a20a2408d808b0192047429d88e6823b2294465810f06ca22ec0728053041a02245af411b823622ec0878acf1196014452a88a51e96022c106805305da179208dc10f00a20882087c8df0a720e4c47440e59e9e14fc7a780e5159e0e2c78780071d820024006847f0432043c0918247129d043e075845481cb2b3c2c540a1823a160a017c01b01420392014c02f04b22d440148c00820307b41af86810c0e2b6434289e08083195433880668033043c00c81011859006608785c50236047c58d80410031047e1d3811b986e043e08781010309043e08d810f04e6156a08dc4ff021f1c4c2e241019d16171207fc5d501fe04040b48175021e014407e81eb10ca046c188887f09de147c43d411b80e2046621d8289067606fa087c0510202175407e887502a219b443d410186060404086c05110c9040618180ff0baa01ec73e83730d8a1b2c0ba867102ba074c0e181c509660ac419d8f75126503fe2ea80ff05fa03f207fc2fd0726014443b40fd82da39f207dc5ed0e2100e606e811d00722ada07bc2430b8502ae13a80aa81d302e405d817481c315e406bc147007501c60388b99021e14ca038c071012d033e789809680d701ac5a740c98232129445240c5878615dc22b82a50a8103065598aba80e701cc18040b580b23a6a01bc1210359001e0038ec10012) (q (ReplayFast.packedGroup 6 0x10e0028f13005900ee008804916b900b60088042800b00b4789803b00a6016c0238005005a0a2402a8068800b00140168f130076016c17e801e808f3c4c07f803b87f600b47898005008e0fb401d87e9159e02fc06c403b80ba00b4789803b012d011e1c5802d1e2605f41c5802d1e26091c002805f0ba20a24057804680bf2b3c2b3844280bb00b41c58f1300ee0174123817d05d6001c02f84771d820a6c2db800904dd01761fd83ed1e260014008814100ba0fda03bc02d1e2604fa016c365005a001403ac31300e70b9c188860d025a006c0a285a101c6270c1f581c506ed01461af86810c0e0e4c1bb8dcb063d00fe08f807f011100b6039837b05ce3c4c002860d00a20004016803f00ea2764277893e80eb154c03a810301fa230203ac07509de043203ace7d01fa1b2444d8693075100b64e889cf005a00f40b6825c80e70fec1f68f13010101c60868939010624b2032c2fd0c1a009a023c027017a298a002c0051e260194008804680cb00140088e8b0e26086c75b849d00160f041f682ac800b117c144807118d600142d183bf035a0194039831b04da17dc18940738afe110a032cf13034e00bc123806480e301c47898c6b000a168c22f82e7051201cc10c83bf034e00bc12380bb026101ce78982e70a7d01c663580050b4601c478982e7011e025a038c45f051201cc0128f131efe01c4539407380e63c4c7bf807180220efc038822680e73c4c7bf801100ca01c6745850480cb3c4c0088047015a0efc22f8f7f00ca031409780bb011e138a035c0110b5901a60f4852f046d013e24c8011820a00441b2804e8023004418d804f802214fa026c39306d1012658a83cd16a9011e2328435000e194a022cb2b029e09d45af403b822e112404740359d4602d2013cb9f006a2e440138e8b169d009e027806b1636082c0348027098e00d45c88ba1008a00ec04385170c6618dc77c8b9d0482011c5b986db04f22e6c1a88b9309b605dc0244047841601a40238026808b00d45c8804d174201ac58d820b00d2009c26381fb008a2e74120836b0c66058c0238b7f16e6146c27b86db04f20d441b68b9280d700d42358b9080d300d45c88107060e056a024c069172d009e0138035172210e45cd4027898e00d45c8802700923a9458d86371df2013c03a8b97173601a602f818f1729013e01a8b911d462e6a023c093048101160b1806a806b2e7c5cd8f0d06f6013c0238b4f00762e440228b1b00e600d412380aa808b2e6c5c8804507922e540518069172d0116022807680d301a41e382ee80d301dc20c81b3007501165cd8045172206cc01d8071083201a45cb404597222e84203841d007601145cd40739722107420c807117422e5c5cd8069803e109c07d832901e1013e0298035862a2c6c0348107172201a45a7803501262dca01ac035098a013c06f80a7031a04f406b4069972213142758b731dfa1b7c761809104f20d4400f40558512033c2b78351023a158421d822d0bc206fa021cbbd16460f345e8402f81ca014a012c03d008628d40f78079004a28dc526811a804b00f40218a35003628e429c80e28043283c0108127119201ec73e802f0d9628240ae83f5140e074c0108127119201ec0128e7d0d9218540e28a9100d2284c02a89a2804b049c48b8497004900be5078021070a049a010c1270bb217540778a13003703e404c802100363d3c760809b158a0024006827b014207fa00dc021003600f4039802f0132003c78980e90941008600d809500e60b9c1c9813b004203e405b409980e615fc1878098816f00742544099801e0262039c073016703e4278409d81f20d8204cc0f9056901ce07c858a803704ec07c800f028e0d0c2cc80730166006c010407385ce01ca04ac13b0042025451d813d138602dc0b7862502ba03cc03e8972812b0254010800f0f7e1224365815d12e2117403e842a812b008400787bf027603e409e84890d8e1b2c370815d02de12040ca80b90aaa00744e04021801e1efc09d80991246025444c807b05fe0d7c33e8615004205aa04cc00f0f7e3c1c04c84890d921b2c30a815d013a225403d822302cd04ee0078151000204ec48b8f07123104ee07c800f0f7e054c0928a0f016e36b4340835f05ce159c09d415389123c1c365812702ba02dc3248a4282a326a47838001134503e607c8f1309fa09b404b4085849e0212033c1cd00cd053e7898bdc8073139c01c404f84e6013a062c4fb0189021625e808480d7143c035407980f2010a071c07b01c505361a28411050a14a2094c129033d0526290847e813b0084783849680db02745ea402f802210441b2822b063201b4208836505f60b4c16a8211005e0dba066c0591d29014602880cc822f014408b408b80a2022a007c051001d030602880c0828301440c8413980a2052209ac05103e104ce02882f882630144289412f80a215b2096c0510ad1032602880c8825301440fb412780a2220a092c0511109047e028886a8207014443f40e180a221c2068c05110a90266028885c812b0144431408980a2213a021c051111100b602888788027157c0db400180023d2c144800106ca00b4028833d012a16d400981db037e010c76e8265087a01c4329856a80870a24000809506ca004c19e81bf0b6a076c21e8096802700041b2801301f2033a009c001005a) (ReplayFast.packedGroup 5 0xa4251801f0bca03d416282af014d007603e807f007e0e4c068401380261c4c0068e8b00a600662c08269003a0a82009c00d000e004c789824704d2006400ec5b70569006600380131e2600341238269021e000c00e80c68027003400380050006004407c858101e215ec12381430c96108c07880f9018d00360038f130026032c0068f13000a1362009cf4b1e260034002821502290036002800307ba3c4c00582150fd1002e07c834a800f001c002800d066e0eac78385d512de022c1c2811e800f000c00583dd000e0b9c04e400d801a13e2005c0110026002c1478f130046014c140801900d60bf2011cf130016004c173806b14c5002e3898f4b1d6e0024005801705ce001c009801101b2027c55482ac802f048c0294013800a2ae4789805305ce0c4c04f80070026083c1ac834480270e6c1c880150241003600683930bae25fc45782df01c100364b988a301c6047a003c01b025d00161fa8003801a0d9418d801300460094006857f035a0fec002801100063a2c09580b1074a0e9c02783f10b6e080a001c01300460094789800d0afe160406080171e1e001c0018454802f0014008812b0b92161c78682c10995004e0118025002e3c4c002801105ea004c1474003800600da012c00d06ca008c00280cd001a004409b8e8b004a3c4c016825105ce04bc03d88af0726022a012c0110221008e00b803d001a0b9c012804d004a04d401e800d05ce014200bc365001b0014789800d005e0fec1c380e500aa005c01180dd1de6009c0088acb03e61194526806f0072036c09140238ca20a3a00bc0c9001b0014008800d0d36042c0674013800a001c32883fa801b0014008800d01620044002800d02563c4c029803304a6025c1d283a7009e008c06e8587002603b2006c033000a003400b8253002200ac7518e7318c20f34749402b80220e042c580ec802f00341c58f13000a004401a80591af2042402b400d800a003402c80b50136005c746400d800e0e2c0028011001a012c1fd83f303b220b400bc08f088602cc0fc400d8066094c567838b1e2600447878031000e001400683a51cd60fec7608571010a1944004804109ba08fc6c9400d800e2b3c789838b00223c3c018803304a60ebc0618017000a0f341d28e5919ae39542b8802b1d822ad40208e53001a127c05440179e260014008801709ba136c60a80d300820fec32880d4802f00440428061002e3142019cf13000a004417a8573071600ec08484c100862b3c78780870062084c31b8ef9006602140228b2b029e063c5e14033800a004478982f507163c3c5678087000e00ec2b984db00da2ec458f80331771))) (q (ReplayFast.packedGroup 3 0x3c4c0078007000a00540098015051e2ae40a582470422157c0f1831303b20532009cf13002210d4009401581260cbc04f824680273c4c03a8064801b002c789800f000a00447458f4b04363adc24d8009002e0e7404f8313065e0ab4039400b8026002c241834b05960d0a005c00b001a00740098281000e0044091847f002a018c11980eb014a097c17e801b0259003600c800c803b00140098ab9001a001c00f80d504d20354789828d003a0ce409d814708a9007606a80671e260b9c09481cf0272100c00e8455004204041c98124803f004c006800501f2090c2c080f10b862ae4049834706563c4c00183c70022) (q (ReplayFast.packedGroup 2 0x42f2806b09461414306844d00e1000600280011e5e0024073823a801f3c4c001800f07ba0baa007cf13001a001c035814702250036002828900163c4c04b8001067607d408c808c80173c4c002800100a6025c04784f10292170a003cf13000e0014000800300a60fd407b81ca800f0bb4002c00d0016) (ReplayFast.packedGroup 1 0x300020472001c6dd000300141b2800505123c4c0008e8b00a63d2c06a4001801a0014144800b01aa000c1fa8f13000e0f1c008800f0266))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20978 : (runProg 6 (evenMask 217) (s20978,get4 s20978 0) p20978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h46 h76 h84 h86 h88 h90 h94 h100 h104 h106 h112 h120
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u104 (R u88 Z2895 88) 104) 120)
  have u118 := (R u120 (R u104 (R u88 Z2901 88) 104) 120)
  have u116 := (R u120 (R u104 (R u88 Z2904 88) 104) 120)
  have u128 := (R u120 (R u104 (R u88 Z2905 88) 104) 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20978 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4468,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5519 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2089,Z6907,Z2089,Z2089⟩,⟨Z3393,(R Z7649 u116 116),Z3393,Z3393⟩⟩,⟨⟨Z162,(R Z4806 u106 106),Z162,Z162⟩,⟨(R u88 Z1156 88),Z6118,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7045,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3618,(R (R Z7815 u116 116) u118 118),Z3618,Z3618⟩⟩,⟨⟨Z390,(R Z5071 u84 84),Z390,Z390⟩,⟨Z1407,Z6670,Z1407,Z1407⟩,⟨(R (R Z2750 u118 118) u119 119),(R (R Z7170 u116 116) u118 118),(R (R Z2750 u118 118) u119 119),(R (R Z2750 u118 118) u119 119)⟩,Z3873⟩,⟨⟨(R u79 Z647 79),(R Z5290 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1757,Z6808,Z1757,Z1757⟩,⟨Z3113,Z7331,Z3113,Z3113⟩,(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4538 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R (R Z5577 u90 90) u112 112),Z917,Z917⟩,⟨Z2189,(R Z6941 u44 44),Z2189,Z2189⟩,⟨Z3452,(R (R Z7685 u116 116) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4924 u76 76) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1260,Z6194,Z1260,Z1260⟩,⟨(R u113 Z2528 113),Z7081,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3682⟩,⟨⟨(R u65 Z440 65),(R Z5141 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1469 u30 30),Z6723,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2943 113),(R Z7197 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z3984 u84 84)⟩,⟨⟨(R u94 Z703 94),(R (R Z5328 u86 86) u90 90),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u36 Z1821 36),Z6828,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u127 Z3165 127),(R (R Z7395 u116 116) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4255 u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4706,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z972,(R Z5801 u106 106),Z972,Z972⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6997 u46 46),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3500,(R (R Z7759 u44 44) u46 46),Z3500,Z3500⟩⟩,⟨⟨Z270,(R (R Z4950 u76 76) u86 86),Z270,Z270⟩,⟨Z1308,(R Z6334 u46 46),Z1308,Z1308⟩,⟨(R u49 Z2545 49),(R Z7114 u46 46),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3741⟩,⟨⟨Z484,(R (R Z5206 u84 84) u86 86),Z484,Z484⟩,⟨(R u94 Z1542 94),(R Z6744 u46 46),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2989,(R Z7236 u118 118),Z2989,Z2989⟩,(R (R Z4056 u76 76) u84 84)⟩,⟨⟨(R u15 Z731 15),(R Z5368 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1920,(R Z6861 u118 118),Z1920,Z1920⟩,⟨(R u63 Z3234 63),(R Z7476 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4308 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4761 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1048,Z6030,Z1048,Z1048⟩,⟨Z2344,(R (R Z7027 u44 44) u46 46),Z2344,Z2344⟩,⟨Z3559,(R Z7790 u44 44),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5005 u76 76) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1390,Z6534,Z1390,Z1390⟩,⟨(R u49 Z2610 49),Z7144,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3813⟩,⟨⟨(R Z562 u76 76),(R (R Z5240 u84 84) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1629 u30 30),Z6767,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u127 Z3051 127),(R Z7269 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4136 u90 90)⟩,⟨⟨(R u15 Z760 15),(R Z5423 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z1965 104),Z6885,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3318,Z7604,Z3318,Z3318⟩,(R Z4372 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4486 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5534 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2107,(R Z6913 u46 46),Z2107,Z2107⟩,⟨Z3412,Z7659,Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4850,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u120 (R u88 Z1217 88) 120),Z6140,(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z7051 u118 118),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨Z3635,(R (R Z7838 u46 46) u118 118),Z3635,Z3635⟩⟩,⟨⟨(R u104 Z394 104),(R Z5077 u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1411,(R (R Z6690 u46 46) u116 116),Z1411,Z1411⟩,⟨Z2773,Z7175,Z2773,Z2773⟩,Z3878⟩,⟨⟨(R u79 Z660 79),(R Z5305 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6813 u44 44),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R (R Z3122 u116 116) u128 128),Z7356,(R (R Z3122 u116 116) u128 128),(R (R Z3122 u116 116) u128 128)⟩,(R Z4220 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4552,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z934,Z5599,Z934,Z934⟩,⟨Z2218,(R Z6968 u116 116),Z2218,Z2218⟩,⟨Z3458,Z7735,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1285 u90 90),(R Z6227 u118 118),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2532 113),Z7099,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3697⟩,⟨⟨(R u65 Z449 65),Z5164,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1479 94),(R Z6729 u118 118),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2953 113),Z7217,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z3994 u90 90)⟩,⟨⟨(R u94 Z709 94),(R (R (R Z5336 u86 86) u90 90) u112 112),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z6844 u46 46),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨Z3182,Z7424,Z3182,Z3182⟩,(R Z4262 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4734 u76 76) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z979,Z5958,Z979,Z979⟩,⟨Z2313,(R Z7004 u44 44),Z2313,Z2313⟩,⟨Z3517,(R (R Z7764 u46 46) u118 118),Z3517,Z3517⟩⟩,⟨⟨Z291,(R (R Z4968 u76 76) u90 90),Z291,Z291⟩,⟨Z1356,Z6412,Z1356,Z1356⟩,⟨(R u49 Z2549 49),Z7128,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3760⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z5220 u84 84),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6748,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R Z3013 u90 90),(R Z7253 u46 46),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R Z4068 u76 76) u90 90)⟩,⟨⟨(R u15 Z741 15),(R (R Z5383 u86 86) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1930,(R Z6871 u116 116),Z1930,Z1930⟩,⟨(R u63 Z3247 63),(R Z7488 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4771 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1072 u86 86),Z6050,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2383,(R (R Z7031 u46 46) u116 116),Z2383,Z2383⟩,⟨Z3574,(R Z7795 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5025 u76 76) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1395,(R Z6552 u44 44),Z1395,Z1395⟩,⟨(R (R Z2645 u116 116) u119 119),(R Z7150 u118 118),(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩,Z3842⟩,⟨⟨(R Z588 u44 44),(R Z5246 u84 84),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1659,(R Z6774 u44 44),Z1659,Z1659⟩,⟨Z3068,(R Z7280 u116 116),Z3068,Z3068⟩,Z4148⟩,⟨⟨(R u15 Z764 15),(R Z5436 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2001 u40 40),Z6891,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3322,Z7611,Z3322,Z3322⟩,(R (R Z4393 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4520,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z886,(R Z5540 u90 90),Z886,Z886⟩,⟨(R Z2130 u106 106),Z6917,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3432,Z7666,Z3432,Z3432⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4904 u76 76) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,(R Z6160 u116 116),Z1235,Z1235⟩,⟨(R u49 Z2510 49),Z7062,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3642,(R (R (R Z7843 u44 44) u46 46) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z5086 u86 86),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1427,(R Z6712 u118 118),Z1427,Z1427⟩,⟨Z2778,(R Z7184 u46 46),Z2778,Z2778⟩,Z3885⟩,⟨⟨Z682,(R (R Z5313 u86 86) u90 90),Z682,Z682⟩,⟨(R u36 Z1773 36),Z6819,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u63 Z3140 63),(R Z7367 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4228 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4634 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z941,Z5623,Z941,Z941⟩,⟨Z2229,Z6974,Z2229,Z2229⟩,⟨Z3467,(R Z7739 u118 118),Z3467,Z3467⟩⟩,⟨⟨Z247,(R (R Z4935 u76 76) u84 84),Z247,Z247⟩,⟨Z1291,Z6254,Z1291,Z1291⟩,⟨(R u113 Z2536 113),(R Z7104 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3706⟩,⟨⟨Z465,(R (R Z5195 u84 84) u86 86),Z465,Z465⟩,⟨(R u94 Z1483 94),Z6733,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2972,(R Z7224 u116 116),Z2972,Z2972⟩,Z4006⟩,⟨⟨(R u94 Z714 94),(R Z5343 u86 86),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1886,Z6848,Z1886,Z1886⟩,⟨(R (R Z3203 u30 30) u46 46),(R Z7432 u118 118),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩,(R Z4282 u86 86)⟩⟩,⟨⟨⟨Z87,(R Z4742 u76 76),Z87,Z87⟩,⟨Z986,Z5990,Z986,Z986⟩,⟨Z2327,Z7008,Z2327,Z2327⟩,⟨Z3528,(R Z7768 u118 118),Z3528,Z3528⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4977 u76 76) u90 90),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1371,(R Z6438 u116 116),Z1371,Z1371⟩,⟨(R u113 Z2576 113),(R Z7134 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3764⟩,⟨⟨(R u15 Z518 15),(R (R Z5227 u84 84) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6754,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z3017 u90 90) u106 106),Z7257,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,(R Z4090 u76 76)⟩,⟨⟨(R u79 Z747 79),(R Z5388 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1951 104),(R (R Z6876 u44 44) u118 118),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R u127 (R Z3263 u119 119) 127) u128 128),(R Z7592 u44 44),(R (R u127 (R Z3263 u119 119) 127) u128 128),(R (R u127 (R Z3263 u119 119) 127) u128 128)⟩,(R Z4342 u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z4780 u84 84) u112 112),Z141,Z141⟩,⟨Z1083,Z6070,Z1083,Z1083⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z7035 u116 116),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3589,Z7807,Z3589,Z3589⟩⟩,⟨⟨(R Z375 u40 40),(R (R (R Z5038 u76 76) u106 106) u112 112),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1399,Z6566,Z1399,Z1399⟩,⟨(R Z2669 u56 56),Z7162,(R Z2669 u56 56),(R Z2669 u56 56)⟩,Z3854⟩,⟨⟨Z618,(R (R Z5261 u84 84) u106 106),Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6778,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z3086,(R (R Z7285 u44 44) u118 118),Z3086,Z3086⟩,(R Z4174 u112 112)⟩,⟨⟨(R u15 Z768 15),(R Z5481 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2010 104),(R Z6897 u46 46),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3326,(R (R Z7627 u46 46) u116 116),Z3326,Z3326⟩,(R (R Z4408 u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4530,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5557 u90 90),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2145,Z6931,Z2145,Z2145⟩,⟨Z3437,(R (R Z7680 u44 44) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4917 u76 76) u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1247,Z6166,Z1247,Z1247⟩,⟨(R u49 Z2524 49),Z7069,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3666,(R (R Z7848 u44 44) u118 118),Z3666,Z3666⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5111 u90 90) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6716,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2920 49),Z7189,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z3959 u112 112)⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R Z5319 u86 86),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R Z1812 u100 100),(R Z6824 u44 44),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z3154 127),Z7376,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4240 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4676,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z965 u84 84),Z5724,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z6980 u118 118),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3493,(R Z7745 u116 116),Z3493,Z3493⟩⟩,⟨⟨Z262,(R (R Z4941 u76 76) u86 86),Z262,Z262⟩,⟨Z1298,Z6290,Z1298,Z1298⟩,⟨Z2541,Z7109,Z2541,Z2541⟩,Z3721⟩,⟨⟨Z475,(R (R Z5200 u84 84) u86 86),Z475,Z475⟩,⟨Z1499,Z6739,Z1499,Z1499⟩,⟨Z2983,Z7229,Z2983,Z2983⟩,Z4030⟩,⟨⟨Z719,(R Z5364 u86 86),Z719,Z719⟩,⟨Z1897,(R Z6854 u118 118),Z1897,Z1897⟩,⟨(R u94 Z3222 94),(R Z7451 u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩,(R Z4294 u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4751 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1032,(R Z6014 u46 46),Z1032,Z1032⟩,⟨Z2340,Z7015,Z2340,Z2340⟩,⟨Z3539,Z7775,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z308 15),(R Z4989 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1382,(R Z6474 u44 44),Z1382,Z1382⟩,⟨(R u49 Z2596 49),(R Z7140 u44 44),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3773⟩,⟨⟨(R u79 Z551 79),(R (R Z5233 u84 84) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6760 u46 46),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z3037 63),(R Z7263 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4106 u76 76) u112 112)⟩,⟨⟨(R u79 Z751 79),(R (R Z5413 u86 86) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1957,(R (R Z6881 u116 116) u118 118),Z1957,Z1957⟩,⟨(R u63 Z3270 63),Z7597,(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R Z4354 u112 112)⟩⟩,⟨⟨⟨Z158,(R Z4790 u86 86),Z158,Z158⟩,⟨Z1129,(R Z6090 u116 116),Z1129,Z1129⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7040,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3613,(R Z7811 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5057 u84 84) u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1403,Z6598,Z1403,Z1403⟩,⟨(R u49 Z2719 49),(R Z7166 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3863⟩,⟨⟨(R u15 Z634 15),(R (R Z5278 u84 84) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6790 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z3097 u44 44),(R (R Z7290 u116 116) u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R (R Z4192 u84 84) u86 86)⟩,⟨⟨Z811,(R Z5509 u90 90),Z811,Z811⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6901,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3375,Z7643,Z3375,Z3375⟩,Z4438⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4470,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5525 u90 90) u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2090,Z6908,Z2090,Z2090⟩,⟨Z3394,(R Z7650 u118 118),Z3394,Z3394⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4815 u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1158 88),Z6130,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7048 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3619,(R Z7816 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u88 Z391 88),(R Z5073 u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1408,(R (R Z6674 u44 44) u46 46),Z1408,Z1408⟩,⟨Z2761,(R Z7171 u116 116),Z2761,Z2761⟩,Z3874⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1759 u100 100) u106 106),Z6809,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7338 u44 44),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4210 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4540 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,(R (R Z5582 u90 90) u112 112),Z922,Z922⟩,⟨(R Z2212 u44 44),(R Z6943 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3454,(R Z7686 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4926 u76 76) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1273,(R Z6218 u46 46),Z1273,Z1273⟩,⟨(R u113 Z2529 113),Z7095,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3683⟩,⟨⟨(R u65 Z441 65),(R Z5144 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1470 u30 30),(R Z6726 u44 44),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2946 113),(R Z7199 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z3986 u86 86)⟩,⟨⟨(R u94 Z705 94),(R (R Z5329 u86 86) u90 90),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u36 Z1822 36),Z6840,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z3166 127),(R Z7396 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4258 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4714 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,Z5879,Z973,Z973⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R Z6998 u116 116),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112)⟩,⟨Z3503,(R (R Z7760 u44 44) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z272,(R Z4957 u76 76),Z272,Z272⟩,⟨Z1341,(R Z6338 u116 116),Z1341,Z1341⟩,⟨(R u49 Z2546 49),(R Z7115 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3756⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5207 u84 84) u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z6745 u116 116),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨Z2990,Z7237,Z2990,Z2990⟩,(R (R Z4060 u76 76) u86 86)⟩,⟨⟨(R u15 Z732 15),(R (R Z5369 u86 86) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1922,Z6862,Z1922,Z1922⟩,⟨(R u63 Z3237 63),(R (R Z7481 u44 44) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4310 u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4764 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1064,Z6034,Z1064,Z1064⟩,⟨Z2345,(R (R Z7028 u44 44) u116 116),Z2345,Z2345⟩,⟨Z3560,(R (R Z7791 u46 46) u116 116),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5008 u76 76) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1392,Z6538,Z1392,Z1392⟩,⟨(R u113 Z2634 113),(R Z7147 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3817⟩,⟨⟨Z567,(R Z5241 u84 84),Z567,Z567⟩,⟨(R (R Z1630 u24 24) u30 30),Z6769,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u127 Z3057 127),(R Z7270 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4140⟩,⟨⟨(R u15 Z761 15),(R (R Z5424 u90 90) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1968,Z6886,Z1968,Z1968⟩,⟨Z3319,Z7606,Z3319,Z3319⟩,(R Z4374 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4498 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R (R Z5535 u90 90) u106 106),Z864,Z864⟩,⟨Z2108,(R Z6914 u116 116),Z2108,Z2108⟩,⟨Z3417,(R Z7662 u44 44),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4855 u112 112),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u120 (R u88 Z1218 88) 120),Z6146,(R u120 (R u88 Z1218 88) 120),(R u120 (R u88 Z1218 88) 120)⟩,⟨(R (R Z2477 u44 44) u46 46),Z7052,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3637,(R Z7839 u46 46),Z3637,Z3637⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z5079 u86 86),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1412,(R Z6698 u46 46),Z1412,Z1412⟩,⟨(R Z2775 u56 56),Z7176,(R Z2775 u56 56),(R Z2775 u56 56)⟩,Z3879⟩,⟨⟨Z669,(R (R Z5308 u84 84) u112 112),Z669,Z669⟩,⟨(R Z1763 u106 106),(R Z6814 u46 46),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7359 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R Z4222 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4593 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z935,(R Z5604 u112 112),Z935,Z935⟩,⟨Z2219,Z6970,Z2219,Z2219⟩,⟨Z3460,(R Z7736 u44 44),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4931 u76 76) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1286 u90 90),Z6234,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2533 113),Z7101,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3701⟩,⟨⟨(R u65 Z450 65),(R (R Z5174 u106 106) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1480 94),Z6730,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2955 113),Z7218,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z3996 u90 90)⟩,⟨⟨(R u94 Z711 94),(R (R Z5338 u86 86) u90 90),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1873,(R Z6845 u116 116),Z1873,Z1873⟩,⟨(R (R Z3200 u30 30) u46 46),Z7425,(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩,(R Z4266 u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4735 u76 76) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z980,Z5970,Z980,Z980⟩,⟨(R Z2318 u46 46),(R Z7005 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3524,(R Z7765 u46 46),Z3524,Z3524⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4970 u76 76) u90 90),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1364,Z6414,Z1364,Z1364⟩,⟨(R u49 Z2550 49),Z7129,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3761⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5222 u84 84) u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z6749,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7254 u116 116),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,(R Z4072 u76 76)⟩,⟨⟨(R u79 Z742 79),(R Z5384 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1931,Z6873,Z1931,Z1931⟩,⟨(R u127 Z3253 127),(R Z7573 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4773 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1074 u86 86),Z6054,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2384,(R (R Z7032 u46 46) u118 118),Z2384,Z2384⟩,⟨Z3575,(R Z7796 u118 118),Z3575,Z3575⟩⟩,⟨⟨Z349,(R Z5027 u76 76),Z349,Z349⟩,⟨Z1396,(R Z6554 u46 46),Z1396,Z1396⟩,⟨(R u36 Z2655 36),Z7151,(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3847⟩,⟨⟨(R Z589 u44 44),(R Z5256 u84 84),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6775 u46 46),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z3071,Z7282,Z3071,Z3071⟩,(R Z4164 u106 106)⟩,⟨⟨(R u15 Z765 15),(R Z5447 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2002 u40 40),Z6892,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3323,(R Z7620 u116 116),Z3323,Z3323⟩,(R Z4400 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4522,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z887,(R Z5541 u90 90),Z887,Z887⟩,⟨(R Z2133 u106 106),Z6920,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3433,(R Z7673 u44 44),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4905 u76 76) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1236,(R Z6161 u118 118),Z1236,Z1236⟩,⟨(R u49 Z2514 49),(R Z7065 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3654,(R (R (R Z7844 u44 44) u46 46) u118 118),Z3654,Z3654⟩⟩,⟨⟨Z406,(R Z5087 u86 86),Z406,Z406⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6713,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2779 u56 56),(R Z7185 u116 116),(R Z2779 u56 56),(R Z2779 u56 56)⟩,Z3886⟩,⟨⟨(R Z692 u30 30),(R Z5314 u86 86),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u36 Z1774 36),Z6820,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u127 Z3151 127),(R Z7368 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4232 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4636 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z960,(R Z5718 u106 106),Z960,Z960⟩,⟨Z2238,(R Z6977 u44 44),Z2238,Z2238⟩,⟨Z3488,Z7740,Z3488,Z3488⟩⟩,⟨⟨Z250,(R (R Z4936 u76 76) u84 84),Z250,Z250⟩,⟨Z1292,(R Z6274 u44 44),Z1292,Z1292⟩,⟨(R u113 Z2537 113),(R Z7105 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3710⟩,⟨⟨Z471,(R (R Z5196 u84 84) u86 86),Z471,Z471⟩,⟨Z1490,Z6735,Z1490,Z1490⟩,⟨Z2977,(R Z7225 u118 118),Z2977,Z2977⟩,Z4008⟩,⟨⟨Z715,(R (R Z5345 u86 86) u106 106),Z715,Z715⟩,⟨Z1893,(R Z6851 u44 44),Z1893,Z1893⟩,⟨Z3209,Z7433,Z3209,Z3209⟩,(R Z4284 u86 86)⟩⟩,⟨⟨⟨Z88,(R (R Z4744 u76 76) u106 106),Z88,Z88⟩,⟨Z990,Z5994,Z990,Z990⟩,⟨Z2329,(R Z7011 u44 44),Z2329,Z2329⟩,⟨Z3531,Z7770,Z3531,Z3531⟩⟩,⟨⟨(R Z298 u86 86),(R Z4980 u76 76),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1375,(R Z6442 u118 118),Z1375,Z1375⟩,⟨(R u113 Z2577 113),(R Z7135 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3765⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5228 u84 84) u90 90) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6755,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z3018,(R Z7260 u44 44),Z3018,Z3018⟩,(R Z4092 u76 76)⟩,⟨⟨(R u79 Z748 79),(R (R Z5393 u86 86) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1952 104),(R Z6877 u44 44),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u63 Z3265 63),(R Z7593 u46 46),(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R Z4344 u106 106)⟩⟩,⟨⟨⟨Z146,(R Z4782 u84 84),Z146,Z146⟩,⟨Z1086,Z6078,Z1086,Z1086⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7036 u118 118),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3591,(R (R Z7808 u44 44) u46 46),Z3591,Z3591⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5040 u76 76) u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1400,Z6578,Z1400,Z1400⟩,⟨Z2700,(R (R Z7163 u44 44) u46 46),Z2700,Z2700⟩,Z3858⟩,⟨⟨(R u15 Z621 15),(R (R Z5264 u84 84) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6781,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z3094 u44 44),(R (R Z7287 u46 46) u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4186⟩,⟨⟨(R u79 Z786 79),(R (R Z5490 u106 106) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2029 u119 119),(R Z6898 u116 116),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3327,(R Z7629 u46 46),Z3327,Z3327⟩,(R Z4420 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4532,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z5562 u90 90) u112 112),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z2146,Z6934,Z2146,Z2146⟩,⟨Z3439,(R Z7681 u44 44),Z3439,Z3439⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4921 u76 76) u84 84) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1248,Z6170,Z1248,Z1248⟩,⟨(R u113 Z2525 113),Z7070,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3668,(R (R (R Z7849 u46 46) u116 116) u118 118),Z3668,Z3668⟩⟩,⟨⟨(R u1 Z426 1),(R Z5113 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6719,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u49 Z2921 49),Z7190,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z3976 u76 76)⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R (R Z5320 u86 86) u106 106),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R Z1813 u100 100),(R Z6825 u46 46),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z3162 127),Z7387,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4250 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4678 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R (R Z5734 u106 106) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),Z6981,(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112)⟩,⟨Z3495,Z7747,Z3495,Z3495⟩⟩,⟨⟨Z263,(R (R Z4943 u76 76) u86 86),Z263,Z263⟩,⟨Z1302,Z6298,Z1302,Z1302⟩,⟨(R u49 Z2542 49),Z7110,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3733⟩,⟨⟨Z476,(R (R (R Z5201 u84 84) u86 86) u106 106),Z476,Z476⟩,⟨(R u94 Z1529 94),Z6740,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2984,(R Z7233 u44 44),Z2984,Z2984⟩,(R Z4034 u112 112)⟩,⟨⟨(R u15 Z726 15),(R Z5365 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1899,Z6855,Z1899,Z1899⟩,⟨(R (R Z3224 u118 118) u128 128),(R Z7458 u116 116),(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩,(R (R Z4298 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4752 u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1037,(R Z6018 u116 116),Z1037,Z1037⟩,⟨Z2341,(R Z7023 u46 46),Z2341,Z2341⟩,⟨Z3540,(R Z7782 u44 44),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z309 15),(R Z4993 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1383,(R Z6476 u44 44),Z1383,Z1383⟩,⟨(R u49 Z2597 49),(R Z7141 u46 46),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3774⟩,⟨⟨(R u79 Z555 79),(R (R Z5234 u84 84) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6761 u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z3045 127),Z7264,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4108 u76 76) u112 112)⟩,⟨⟨(R u79 Z753 79),(R (R Z5414 u86 86) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1959,(R Z6882 u116 116),Z1959,Z1959⟩,⟨(R u63 Z3271 63),Z7599,(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R Z4356 u112 112)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4792 u86 86) u106 106),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1150 u24 24),Z6098,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7041,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3615,(R (R Z7812 u46 46) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z380,(R (R Z5059 u84 84) u90 90),Z380,Z380⟩,⟨Z1404,(R Z6622 u118 118),Z1404,Z1404⟩,⟨(R u113 Z2743 113),(R (R Z7167 u46 46) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3864⟩,⟨⟨Z643,(R (R Z5281 u84 84) u112 112),Z643,Z643⟩,⟨Z1712,(R Z6791 u118 118),Z1712,Z1712⟩,⟨Z3100,(R Z7291 u116 116),Z3100,Z3100⟩,(R Z4194 u84 84)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5510 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),Z6902,(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,⟨Z3378,Z7644,Z3378,Z3378⟩,(R Z4444 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4472,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5530 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2104,Z6909,Z2104,Z2104⟩,⟨Z3395,(R Z7655 u44 44),Z3395,Z3395⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4822 u90 90) u112 112),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u88 Z1161 88),Z6134,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7049 u46 46),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3620,(R Z7817 u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z5074 u86 86) u90 90),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1409,(R (R Z6676 u44 44) u46 46),Z1409,Z1409⟩,⟨Z2762,(R Z7172 u118 118),Z2762,Z2762⟩,Z3875⟩,⟨⟨(R u79 Z656 79),(R (R Z5296 u84 84) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6810,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7340 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4212 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4548,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z925,(R Z5586 u90 90),Z925,Z925⟩,⟨(R Z2214 u44 44),Z6945,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3455,(R Z7687 u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4928 u76 76) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1282 u90 90),(R Z6222 u116 116),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2530 113),Z7097,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3684⟩,⟨⟨(R u65 Z446 65),(R Z5158 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1471 u30 30),(R Z6727 u46 46),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2947 113),Z7201,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3990⟩,⟨⟨(R u94 Z707 94),(R (R Z5331 u86 86) u90 90),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u36 Z1828 36),Z6842,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z3175,(R Z7397 u118 118),Z3175,Z3175⟩,(R (R Z4259 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4718 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z974,Z5915,Z974,Z974⟩,⟨Z2295,(R Z6999 u118 118),Z2295,Z2295⟩,⟨Z3505,(R (R Z7761 u44 44) u118 118),Z3505,Z3505⟩⟩,⟨⟨Z282,(R (R Z4959 u76 76) u106 106),Z282,Z282⟩,⟨Z1343,Z6346,Z1343,Z1343⟩,⟨(R u49 Z2547 49),(R Z7116 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3758⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5208 u84 84) u90 90),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z6746 u118 118),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨Z2992,Z7248,Z2992,Z2992⟩,(R Z4062 u76 76)⟩,⟨⟨(R u15 Z735 15),(R Z5371 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1923,(R Z6869 u44 44),Z1923,Z1923⟩,⟨(R u63 Z3238 63),(R (R Z7486 u116 116) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4314 u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4768 u84 84) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1070 u86 86),Z6038,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2347,(R (R Z7029 u44 44) u118 118),Z2347,Z2347⟩,⟨Z3561,(R Z7793 u46 46),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z340 79),(R Z5010 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1393,Z6546,Z1393,Z1393⟩,⟨(R u113 Z2635 113),(R Z7148 u46 46),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3823⟩,⟨⟨Z579,(R (R Z5243 u84 84) u112 112),Z579,Z579⟩,⟨(R u94 (R u88 Z1643 88) 94),Z6770,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u127 Z3062 127),Z7271,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4142⟩,⟨⟨(R u15 Z762 15),(R (R Z5427 u90 90) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1975 u118 118),Z6888,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3320,(R Z7607 u44 44),Z3320,Z3320⟩,(R Z4380 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4510,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,(R Z5536 u90 90),Z875,Z875⟩,⟨Z2109,(R Z6915 u118 118),Z2109,Z2109⟩,⟨Z3418,(R Z7663 u46 46),Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4869 u106 106),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R Z6154 u46 46),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨(R (R Z2478 u40 40) u46 46),Z7056,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3639,(R (R Z7840 u116 116) u118 118),Z3639,Z3639⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z5081 u86 86) u106 106),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1413,(R Z6706 u116 116),Z1413,Z1413⟩,⟨(R Z2776 u56 56),Z7179,(R Z2776 u56 56),(R Z2776 u56 56)⟩,Z3880⟩,⟨⟨Z671,(R (R Z5309 u84 84) u112 112),Z671,Z671⟩,⟨Z1765,(R Z6815 u116 116),Z1765,Z1765⟩,⟨(R u63 Z3127 63),Z7361,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4224 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4624 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z939,Z5606,Z939,Z939⟩,⟨Z2223,Z6972,Z2223,Z2223⟩,⟨Z3462,(R Z7737 u46 46),Z3462,Z3462⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4932 u76 76) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1287,Z6242,Z1287,Z1287⟩,⟨(R u113 Z2534 113),(R Z7102 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3703⟩,⟨⟨(R u65 Z452 65),(R (R Z5193 u84 84) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1481 94),Z6731,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2956 113),Z7219,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4000⟩,⟨⟨Z712,(R Z5340 u86 86),Z712,Z712⟩,⟨Z1874,(R Z6846 u118 118),Z1874,Z1874⟩,⟨(R (R Z3201 u30 30) u46 46),(R Z7429 u44 44),(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩,(R Z4270 u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4737 u76 76) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z984,Z5978,Z984,Z984⟩,⟨(R Z2319 u46 46),(R Z7006 u116 116),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3525,(R (R Z7766 u116 116) u118 118),Z3525,Z3525⟩⟩,⟨⟨Z295,(R (R (R Z4972 u76 76) u90 90) u106 106),Z295,Z295⟩,⟨Z1366,Z6418,Z1366,Z1366⟩,⟨(R u49 Z2551 49),(R Z7132 u44 44),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3762⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z5224 u84 84) u90 90),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1553,Z6751,Z1553,Z1553⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7255 u118 118),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,(R Z4078 u76 76)⟩,⟨⟨(R u79 Z743 79),(R Z5385 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1934,(R (R Z6874 u44 44) u46 46),Z1934,Z1934⟩,⟨(R u127 Z3256 127),Z7588,(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4326⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4775 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1075,Z6062,Z1075,Z1075⟩,⟨Z2394,(R Z7033 u46 46),Z2394,Z2394⟩,⟨Z3577,(R Z7804 u46 46),Z3577,Z3577⟩⟩,⟨⟨Z353,(R Z5028 u76 76),Z353,Z353⟩,⟨Z1397,(R Z6558 u116 116),Z1397,Z1397⟩,⟨Z2656,(R Z7159 u46 46),Z2656,Z2656⟩,Z3848⟩,⟨⟨(R Z590 u44 44),(R Z5259 u84 84),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6776 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z3073,(R (R Z7283 u44 44) u46 46),Z3073,Z3073⟩,Z4168⟩,⟨⟨(R u15 Z766 15),(R Z5457 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2004 104),Z6893,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3324,Z7622,Z3324,Z3324⟩,(R Z4404 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z888,(R (R Z5552 u90 90) u106 106),Z888,Z888⟩,⟨(R Z2134 u106 106),Z6923,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3434,(R (R Z7678 u44 44) u46 46),Z3434,Z3434⟩⟩,⟨⟨(R u1 Z206 1),(R Z4910 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1241,(R Z6162 u118 118),Z1241,Z1241⟩,⟨(R u49 Z2515 49),(R Z7066 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3661,(R (R (R Z7846 u44 44) u116 116) u118 118),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z411 1),Z5093,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6714,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u63 Z2826 63),(R Z7186 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3895⟩,⟨⟨(R Z693 u46 46),(R Z5315 u86 86),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1791,Z6821,Z1791,Z1791⟩,⟨(R u127 Z3152 127),Z7369,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4236 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4646,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,(R Z5721 u112 112),Z961,Z961⟩,⟨Z2240,(R Z6978 u46 46),Z2240,Z2240⟩,⟨Z3489,(R Z7743 u44 44),Z3489,Z3489⟩⟩,⟨⟨Z256,(R (R (R Z4938 u76 76) u86 86) u90 90),Z256,Z256⟩,⟨Z1296,(R Z6282 u116 116),Z1296,Z1296⟩,⟨(R u113 Z2538 113),Z7106,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3716⟩,⟨⟨Z472,(R (R Z5197 u84 84) u86 86),Z472,Z472⟩,⟨Z1491,Z6736,Z1491,Z1491⟩,⟨Z2978,Z7226,Z2978,Z2978⟩,Z4018⟩,⟨⟨(R u94 Z716 94),(R (R Z5348 u86 86) u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1894,(R Z6852 u46 46),Z1894,Z1894⟩,⟨(R u94 Z3210 94),Z7444,(R u94 Z3210 94),(R u94 Z3210 94)⟩,(R Z4290 u86 86)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4747 u76 76) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1025,Z6006,Z1025,Z1025⟩,⟨Z2331,(R Z7012 u46 46),Z2331,Z2331⟩,⟨Z3536,(R Z7772 u46 46),Z3536,Z3536⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4984 u76 76) u106 106),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1377,Z6446,Z1377,Z1377⟩,⟨(R (R Z2593 u116 116) u118 118),Z7136,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,Z3767⟩,⟨⟨(R u15 Z531 15),(R (R Z5229 u84 84) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6756,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z3024 63),(R Z7261 u46 46),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4098 u76 76)⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5399 u86 86) u106 106) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z1954 104),(R (R Z6878 u46 46) u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u63 Z3267 63),(R Z7594 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z4346⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4786 u86 86),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1095,(R Z6082 u44 44),Z1095,Z1095⟩,⟨(R Z2399 u106 106),Z7037,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3594,(R (R Z7809 u44 44) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5041 u76 76) u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1401,(R Z6584 u44 44),Z1401,Z1401⟩,⟨(R u49 Z2706 49),(R (R Z7164 u44 44) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3860⟩,⟨⟨(R u15 Z622 15),(R Z5266 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6783,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z3095 u44 44),(R (R Z7288 u46 46) u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4188⟩,⟨⟨(R u79 Z787 79),(R Z5492 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z6899 u118 118),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨Z3328,(R Z7631 u116 116),Z3328,Z3328⟩,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4534,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5564 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2156,Z6936,Z2156,Z2156⟩,⟨Z3445,(R (R Z7682 u46 46) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4922 u76 76) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1256,Z6176,Z1256,Z1256⟩,⟨(R u113 Z2526 113),(R Z7079 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3670,(R (R Z7851 u46 46) u118 118),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z434 65),Z5129,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1447,Z6721,Z1447,Z1447⟩,⟨(R u49 Z2932 49),Z7192,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3978⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R (R Z5323 u86 86) u112 112),(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨(R Z1814 u100 100),(R Z6826 u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z3163 127),(R (R Z7389 u44 44) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4252 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4680 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R (R Z5798 u106 106) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6992,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3496,(R Z7755 u46 46),Z3496,Z3496⟩⟩,⟨⟨Z267,(R (R (R Z4945 u76 76) u86 86) u106 106),Z267,Z267⟩,⟨Z1303,Z6310,Z1303,Z1303⟩,⟨(R u49 Z2543 49),Z7112,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3735⟩,⟨⟨Z478,(R (R Z5203 u84 84) u86 86),Z478,Z478⟩,⟨(R u94 Z1530 94),Z6742,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2986,(R Z7234 u46 46),Z2986,Z2986⟩,(R Z4036 u112 112)⟩,⟨⟨(R u15 Z727 15),(R (R Z5366 u86 86) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1918,(R Z6858 u44 44),Z1918,Z1918⟩,⟨(R u63 Z3232 63),(R Z7459 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R (R Z4300 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4757,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1038,Z6026,Z1038,Z1038⟩,⟨Z2342,(R Z7024 u116 116),Z2342,Z2342⟩,⟨Z3542,(R (R Z7787 u44 44) u46 46),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4995 u76 76) u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1387,(R Z6478 u46 46),Z1387,Z1387⟩,⟨(R u49 Z2598 49),(R Z7142 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3794⟩,⟨⟨(R u79 Z556 79),(R Z5236 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6762 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z3049 127),(R Z7267 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4122 u84 84)⟩,⟨⟨(R u79 Z757 79),(R Z5417 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z1961 104),(R Z6883 u118 118),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u63 Z3274 63),(R Z7601 u46 46),(R u63 Z3274 63),(R u63 Z3274 63)⟩,Z4362⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4795 u86 86) u112 112),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1153 u24 24),Z6106,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7043,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3616,(R (R Z7813 u46 46) u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u88 Z382 88),(R Z5060 u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1405,Z6626,Z1405,Z1405⟩,⟨(R u113 Z2744 113),(R (R Z7168 u46 46) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3866⟩,⟨⟨(R u79 Z645 79),(R Z5283 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1723 36),Z6792,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z3101,(R Z7292 u118 118),Z3101,Z3101⟩,(R (R Z4200 u84 84) u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5514 u90 90) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2083,Z6904,Z2083,Z2083⟩,⟨Z3380,(R Z7647 u44 44),Z3380,Z3380⟩,(R Z4454 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4482,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5533 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2105,(R Z6912 u44 44),Z2105,Z2105⟩,⟨Z3397,(R Z7657 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4824 u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1181 u119 119),Z6138,(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z7050 u116 116),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨Z3632,(R (R Z7834 u44 44) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u88 Z393 88),(R Z5075 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1410,(R (R Z6680 u44 44) u116 116),Z1410,Z1410⟩,⟨Z2771,Z7173,Z2771,Z2771⟩,Z3876⟩,⟨⟨(R u79 Z657 79),(R (R Z5297 u84 84) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1761 u100 100),Z6812,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z3120 u128 128),Z7353,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4218 u84 84)⟩⟩,⟨⟨⟨Z35,Z4550,Z35,Z35⟩,⟨Z926,(R Z5591 u106 106),Z926,Z926⟩,⟨Z2217,(R Z6966 u44 44),Z2217,Z2217⟩,⟨Z3456,Z7733,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4929 u76 76) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1283 u90 90),(R Z6225 u118 118),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2531 113),Z7098,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3686⟩,⟨⟨(R u65 Z447 65),(R Z5161 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1478 94),(R Z6728 u116 116),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2952 113),Z7215,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3992⟩,⟨⟨Z708,(R (R (R Z5333 u86 86) u90 90) u106 106),Z708,Z708⟩,⟨(R u36 Z1834 36),(R Z6843 u44 44),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z3177,Z7422,Z3177,Z3177⟩,(R (R Z4260 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4733 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z978,Z5954,Z978,Z978⟩,⟨Z2312,Z7000,Z2312,Z2312⟩,⟨Z3506,(R (R Z7763 u46 46) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z288,(R (R Z4966 u76 76) u90 90),Z288,Z288⟩,⟨Z1350,Z6410,Z1350,Z1350⟩,⟨(R u49 Z2548 49),Z7117,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3759⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z5215 u84 84) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z6747,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨Z3002,Z7249,Z3002,Z3002⟩,(R Z4064 u76 76)⟩,⟨⟨(R u15 Z738 15),(R Z5372 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1924,(R Z6870 u46 46),Z1924,Z1924⟩,⟨(R u63 Z3241 63),(R Z7487 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4316 u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4770 u84 84) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1071 u86 86),Z6042,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2382,(R Z7030 u44 44),Z2382,Z2382⟩,⟨Z3572,(R (R Z7794 u116 116) u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5022 u76 76) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1394,(R Z6550 u44 44),Z1394,Z1394⟩,⟨(R u113 Z2636 113),(R Z7149 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3830⟩,⟨⟨(R Z587 u44 44),(R Z5245 u84 84),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z6773,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u127 Z3063 127),(R Z7279 u46 46),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4146⟩,⟨⟨(R u15 Z763 15),(R Z5429 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1977,Z6889,Z1977,Z1977⟩,⟨Z3321,(R Z7609 u116 116),Z3321,Z3321⟩,(R Z4390 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4518,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z885,(R (R Z5538 u90 90) u112 112),Z885,Z885⟩,⟨Z2128,Z6916,Z2128,Z2128⟩,⟨Z3420,(R Z7665 u118 118),Z3420,Z3420⟩⟩,⟨⟨Z194,(R Z4872 u112 112),Z194,Z194⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z6158 u116 116),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R (R Z2479 u40 40) u44 44),Z7058,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3641,(R Z7841 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z5084 u86 86) u112 112),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1414,(R Z6710 u118 118),Z1414,Z1414⟩,⟨(R Z2777 u56 56),(R Z7183 u44 44),(R Z2777 u56 56),(R Z2777 u56 56)⟩,Z3881⟩,⟨⟨Z676,(R Z5312 u84 84),Z676,Z676⟩,⟨(R u36 Z1770 36),Z6817,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u63 Z3128 63),(R Z7365 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4226 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4626,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z940,(R Z5618 u106 106),Z940,Z940⟩,⟨Z2224,Z6973,Z2224,Z2224⟩,⟨Z3465,(R Z7738 u116 116),Z3465,Z3465⟩⟩,⟨⟨Z244,(R (R (R Z4933 u76 76) u84 84) u112 112),Z244,Z244⟩,⟨Z1290,Z6246,Z1290,Z1290⟩,⟨(R u113 Z2535 113),(R Z7103 u46 46),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3704⟩,⟨⟨Z459,(R (R (R Z5194 u84 84) u86 86) u90 90),Z459,Z459⟩,⟨(R u94 Z1482 94),Z6732,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2958 113),(R Z7223 u46 46),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4002⟩,⟨⟨(R u94 Z713 94),(R Z5341 u86 86),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1879,Z6847,Z1879,Z1879⟩,⟨(R (R Z3202 u30 30) u46 46),(R Z7431 u116 116),(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩,(R Z4272 u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4740 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z985,Z5982,Z985,Z985⟩,⟨Z2326,(R Z7007 u118 118),Z2326,Z2326⟩,⟨Z3527,(R Z7767 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R Z296 u86 86),(R (R (R Z4975 u76 76) u90 90) u112 112),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1369,(R Z6434 u46 46),Z1369,Z1369⟩,⟨(R u113 Z2575 113),(R Z7133 u46 46),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3763⟩,⟨⟨Z512,(R (R Z5226 u84 84) u90 90),Z512,Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6752,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7256,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,(R Z4080 u76 76)⟩,⟨⟨(R u79 Z744 79),(R (R Z5386 u86 86) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1943,(R (R Z6875 u44 44) u116 116),Z1943,Z1943⟩,⟨(R u127 Z3259 127),Z7589,(R u127 Z3259 127),(R u127 Z3259 127)⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4777 u84 84) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1082,Z6066,Z1082,Z1082⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z7034 u116 116) u118 118),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3579,(R Z7805 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z5029 u76 76) u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1398,(R Z6562 u118 118),Z1398,Z1398⟩,⟨(R u36 Z2667 36),(R Z7160 u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3849⟩,⟨⟨(R Z591 u44 44),(R Z5260 u84 84),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6777 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z3082,(R (R Z7284 u44 44) u116 116),Z3082,Z3082⟩,Z4172⟩,⟨⟨(R u15 Z767 15),(R Z5474 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2007 104),(R Z6896 u44 44),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3325,(R (R Z7623 u44 44) u46 46),Z3325,Z3325⟩,(R (R Z4406 u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4528 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z889,(R (R Z5555 u90 90) u112 112),Z889,Z889⟩,⟨Z2144,(R Z6929 u116 116),Z2144,Z2144⟩,⟨Z3436,(R (R Z7679 u44 44) u116 116),Z3436,Z3436⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4914 u76 76) u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1242,(R Z6163 u118 118),Z1242,Z1242⟩,⟨(R u49 Z2518 49),Z7067,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3665,(R (R Z7847 u44 44) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z414 1),(R Z5104 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6715,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2912,Z7187,Z2912,Z2912⟩,(R Z3911 u86 86)⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R Z5316 u86 86),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨Z1811,Z6823,Z1811,Z1811⟩,⟨(R u127 Z3153 127),(R Z7374 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4238 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4652 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z964 u84 84),Z5723,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2241,(R Z6979 u116 116),Z2241,Z2241⟩,⟨Z3491,(R Z7744 u46 46),Z3491,Z3491⟩⟩,⟨⟨Z261,(R (R Z4939 u76 76) u86 86),Z261,Z261⟩,⟨Z1297,(R Z6286 u118 118),Z1297,Z1297⟩,⟨(R u113 Z2540 113),Z7108,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3719⟩,⟨⟨Z473,(R (R Z5199 u84 84) u86 86),Z473,Z473⟩,⟨Z1493,Z6738,Z1493,Z1493⟩,⟨Z2981,Z7228,Z2981,Z2981⟩,(R Z4024 u106 106)⟩,⟨⟨(R u94 Z717 94),(R Z5354 u86 86),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1896,(R Z6853 u116 116),Z1896,Z1896⟩,⟨(R u94 Z3213 94),(R Z7450 u116 116),(R u94 Z3213 94),(R u94 Z3213 94)⟩,(R Z4292 u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4749 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1031,(R Z6012 u44 44),Z1031,Z1031⟩,⟨Z2338,(R Z7013 u116 116),Z2338,Z2338⟩,⟨Z3538,(R Z7773 u116 116),Z3538,Z3538⟩⟩,⟨⟨Z300,(R (R Z4987 u76 76) u112 112),Z300,Z300⟩,⟨Z1381,Z6454,Z1381,Z1381⟩,⟨(R u49 Z2595 49),Z7137,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3771⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5231 u84 84) u90 90) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6759 u44 44),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z3025 63),(R Z7262 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4100 u76 76)⟩,⟨⟨(R u79 Z750 79),(R (R Z5404 u86 86) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1955,(R Z6880 u46 46),Z1955,Z1955⟩,⟨(R u63 Z3268 63),Z7596,(R u63 Z3268 63),(R u63 Z3268 63)⟩,Z4350⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4788 u86 86),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z6086 u46 46),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R (R Z2400 u106 106) u112 112),Z7038,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3595,(R (R Z7810 u44 44) u118 118),Z3595,Z3595⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5047 u76 76) u112 112),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1402,(R Z6590 u116 116),Z1402,Z1402⟩,⟨(R u49 Z2707 49),(R (R Z7165 u44 44) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3861⟩,⟨⟨(R u15 Z632 15),(R Z5267 u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6784,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z3096 u44 44),(R Z7289 u46 46),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4190 u84 84) u86 86)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5493 u106 106),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u120 (R u104 Z2066 104) 120),Z6900,(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨Z3357,(R Z7632 u118 118),Z3357,Z3357⟩,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4536,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R Z5568 u90 90) u106 106) u112 112),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6937,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3451,(R (R Z7683 u46 46) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4923 u76 76) u84 84) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1259,Z6186,Z1259,Z1259⟩,⟨(R u113 Z2527 113),(R Z7080 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3680,(R (R Z7852 u116 116) u118 118),Z3680,Z3680⟩⟩,⟨⟨(R u65 Z437 65),Z5139,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1464,Z6722,Z1464,Z1464⟩,⟨(R u113 Z2940 113),Z7193,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z3982 u84 84)⟩,⟨⟨Z702,(R (R Z5327 u86 86) u90 90),Z702,Z702⟩,⟨(R Z1815 u100 100),(R Z6827 u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z3164 127),(R (R Z7392 u46 46) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4254 u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4694 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,(R Z5800 u106 106),Z969,Z969⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z6996 u44 44),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3498,(R Z7756 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z268,(R (R (R Z4948 u76 76) u86 86) u112 112),Z268,Z268⟩,⟨Z1304,Z6326,Z1304,Z1304⟩,⟨(R u49 Z2544 49),(R Z7113 u44 44),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3739⟩,⟨⟨Z483,(R (R (R Z5204 u84 84) u86 86) u112 112),Z483,Z483⟩,⟨(R u94 Z1536 94),(R Z6743 u44 44),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2987,(R Z7235 u116 116),Z2987,Z2987⟩,Z4046⟩,⟨⟨(R u15 Z728 15),(R Z5367 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1919,(R Z6860 u116 116),Z1919,Z1919⟩,⟨(R u63 Z3233 63),Z7460,(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4306 u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1046,Z6028,Z1046,Z1046⟩,⟨Z2343,Z7026,Z2343,Z2343⟩,⟨Z3553,(R (R Z7788 u44 44) u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z317 15),(R Z5003 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1389,(R Z6482 u116 116),Z1389,Z1389⟩,⟨(R u49 Z2608 49),(R Z7143 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3810⟩,⟨⟨(R u79 Z557 79),(R Z5238 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z6763,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u127 Z3050 127),(R Z7268 u46 46),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4130⟩,⟨⟨(R u15 Z759 15),(R Z5418 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z1963 104),Z6884,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3317,(R Z7602 u116 116),Z3317,Z3317⟩,Z4366⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4797 u86 86),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1154 u24 24),Z6110,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7044,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3617,(R Z7814 u46 46),Z3617,Z3617⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z5064 u84 84),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1406,Z6628,Z1406,Z1406⟩,⟨(R u113 Z2745 113),(R Z7169 u46 46),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3868⟩,⟨⟨(R u79 Z646 79),(R (R Z5288 u84 84) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1737,Z6806,Z1737,Z1737⟩,⟨Z3107,(R Z7304 u116 116),Z3107,Z3107⟩,(R Z4204 u84 84)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5517 u90 90) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2084,Z6905,Z2084,Z2084⟩,⟨Z3392,(R Z7648 u46 46),Z3392,Z3392⟩,(R Z4456 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20978 ok20978)
