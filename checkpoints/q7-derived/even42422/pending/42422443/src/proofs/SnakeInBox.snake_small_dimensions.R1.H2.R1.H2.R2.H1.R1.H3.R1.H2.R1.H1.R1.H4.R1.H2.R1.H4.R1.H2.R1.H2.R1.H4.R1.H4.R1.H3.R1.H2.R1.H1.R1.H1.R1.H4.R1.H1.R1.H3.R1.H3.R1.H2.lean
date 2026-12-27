import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s31481 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 97867675353126) (lf 57349)) (node (lf 1044936279962468516) (lf 92362466721808) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7315480589) (lf 9150539919346505515054) (lf 7315480589) (lf 7315480589)) (node (lf 16175194319) (lf 990895278490615868) (lf 16175194319) (lf 16175194319))) (node (node (lf 3020038157) (lf 116561319460880) (lf 120959835799626) (lf 3020038157)) (node (lf 32439284441139) (lf 7084306414808068325404) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610133) (lf 8855392018564662329398) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 8707601870102859120652) (lf 2023543) (lf 2023543))) (node (node (lf 1237127) (lf 107213927448620) (lf 9002902924058358759484) (lf 1237127)) (node (lf 66524816023593) (lf 774711498374479912) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832803997) (lf 9150548947436481200212) (lf 14832803997) (lf 14832803997)) (node (lf 1007679) (lf 9003001976861882023948) (lf 1007679) (lf 1007679))) (node (node (lf 1237135) (lf 107214866972730) (lf 1237135) (lf 1237135)) (node (lf 105565801250972) (lf 864785690750517292) (lf 105565801250972) (lf 105565801250972)) (node (lf 9076870068535266164902) (lf 860290893927120932) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391789) (lf 1098959680724205588) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335443) (lf 3457393) (lf 8560235097389424853030) (lf 1335443)) (node (lf 129205167055019) (lf 954858784151683088) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405666967751) (lf 1080966172666970164) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192107217) (lf 1044946171204460618) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13892706443) (lf 819744752848519196) (lf 15838576728) (lf 13892706443)) (node (lf 64325255864371) (lf 8043555121041219354652) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215151126) (lf 9150539925943575281722) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926621122649) (lf 120955675049996) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 6107144219) (lf 1116988376039227438) (lf 945864779305205830) (lf 6107144219)) (node (lf 94905178124558541550665770) (lf 864783491727261736) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990885) (lf 860280996711710732) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 747678907909849108) (lf 8658067569) (lf 8658067569))) (node (node (lf 29140078370853) (lf 116559171977288) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 8855274919476792344620) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132506789404841) (lf 860285396771553322) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506487) (lf 9002776810074652622884) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 114361155321906) (lf 4765048839)) (node (lf 59926403915789) (lf 1116994970222805008) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965257) (lf 8322089012) (lf 7583965257) (lf 7583965257)) (node (lf 7718199347) (lf 127550328922200) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422740499) (lf 1116982328255512604) (lf 7748479285549995622450) (lf 3422740499)) (node (lf 64324987297813) (lf 1116978477548339228) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549287205854937160) (lf 9150548936441364922432) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 141303956185273) (lf 7305757406889440149516) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 33537050976269) (lf 119857706909748) (lf 1098992666073038928) (lf 33537050976269)) (node (lf 9224227824150619963546) (lf 8855274917277769089064) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 860261) (lf 990868890211549196) (lf 860261) (lf 860261)) (node (lf 3457287) (lf 6789203541226405904404) (lf 3457287) (lf 3457287))) (node (node (lf 56628540153895) (lf 113260637421646) (lf 56628540153895) (lf 56628540153895)) (node (lf 127007486173319) (lf 8855392013067104190508) (lf 127007486173319) (lf 127007486173319)) (node (lf 7181262891) (lf 13960208464) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 7674647265562168016932) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5033517067) (lf 107213926793232) (lf 108864268189756) (lf 5033517067)) (node (lf 8707709974640019669132) (lf 1080977167783411728) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8929206034056162730178) (lf 119855089664052) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528305913909) (lf 7748299120674179547148) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182836931262867980292) (lf 107213926858796) (lf 7453376419664914595896) (lf 10182836931262867980292)) (node (lf 135801968418967) (lf 954848888547246108) (lf 135801968418967) (lf 135801968418967)) (node (lf 990912328639266970) (lf 1117010363385823304) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1130536563082215610) (lf 8117477196528920117260) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 846763051944411276) (lf 1080963977066709046) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738221912093) (lf 954855488301465640) (lf 35738221912093) (lf 35738221912093)) (node (lf 7449944167) (lf 936830092729516052) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 9002857866071852417044) (lf 3359007) (lf 3359007))) (node (node (lf 1384489) (lf 119857707188314) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 1116988373152989230) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 945860937054306354) (lf 132507057873069) (lf 132507057873069)) (node (lf 3359055) (lf 891802892078989348) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 115459861659686) (lf 1106053)) (node (lf 58827831877675) (lf 1080956277062172688) (lf 58827831877675) (lf 58827831877675)) (node (lf 893021) (lf 100060390408244) (lf 893021) (lf 893021)) (node (lf 16040911055) (lf 108858027212870) (lf 16040911055) (lf 16040911055))) (node (node (lf 774704907278172292) (lf 131952334995472) (lf 115462680232016) (lf 774704907278172292)) (node (lf 92487031301390908245950482) (lf 8855193845887406506012) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007206611) (lf 9150666024534118629430) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986667575) (lf 6936741460621285212172) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 837765199141748782) (lf 9002920938456868274236) (lf 14429642899)) (node (lf 12416639145) (lf 774711499716657192) (lf 12416639145) (lf 12416639145)) (node (lf 778319) (lf 9150666041026793046100) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 90169885884436) (lf 2105591) (lf 2105591))) (node (node (lf 4362346525) (lf 927848738507571264) (lf 4362346525) (lf 4362346525)) (node (lf 516143) (lf 963864884029063212) (lf 516143) (lf 516143)) (node (lf 57731273269289) (lf 990896932388569124) (lf 57731273269289) (lf 57731273269289)) (node (lf 3506479) (lf 9003074038853966594068) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409392645) (lf 3539315) (lf 114360618450986) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 4832264208) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1071971074416656582) (lf 927847081589604404) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 141303419314385) (lf 114355585351760) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 927837190347636870) (lf 864780749122306076) (lf 134155183489116) (lf 927837190347636870)) (node (lf 29140480991253) (lf 783712100559470620) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164759) (lf 927847081589669952) (lf 135804116164759) (lf 135804116164759)) (node (lf 66527500640313) (lf 6789203536828359393292) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537361555) (lf 107214597963828) (lf 936859779073704010) (lf 10537361555)) (node (lf 103916399648923) (lf 963862685005807656) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990887) (lf 860285394758287372) (lf 1990887) (lf 1990887)) (node (lf 8657969217) (lf 9002776801278559600660) (lf 8657969217) (lf 8657969217))) (node (node (lf 88255274414891845003001860) (lf 119859854393416) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 8855301941074556616748) (lf 1663171) (lf 1663171)) (node (lf 136904835899561) (lf 105014769680426) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391803) (lf 108862657576996) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1368199) (lf 3441021) (lf 129754318340146) (lf 1368199)) (node (lf 130303739125925) (lf 1080969471201902608) (lf 130303739125925) (lf 130303739125925)) (node (lf 16174948559) (lf 1080977167783411764) (lf 16174948559) (lf 16174948559)) (node (lf 16443662547) (lf 1044956072647655516) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 774711505823563816) (lf 891810588660383794) (lf 12013707411)) (node (lf 31339772796967) (lf 9150404801462079504412) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 1116998269026631744) (lf 1794139) (lf 1794139)) (node (lf 1121531563521933496) (lf 8707709956493916209164) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85837127663781805736280076) (lf 136350381572148) (lf 9003074071839315427408) (lf 85837127663781805736280076)) (node (lf 35738222026797) (lf 8855301938875533361192) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315693605) (lf 1098983321835044876) (lf 7315693605) (lf 7315693605)) (node (lf 3490065) (lf 7748434233061047418900) (lf 3490065) (lf 3490065))) (node (node (lf 88859811120685952352403462) (lf 981901280086278228) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 9150548925446248644652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726059) (lf 1564760) (lf 15906726059) (lf 15906726059)) (node (lf 3293509) (lf 8707664933691781955620) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13624254603) (lf 13086654480) (lf 12617187388) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 1080980466318344208) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206034056095482002) (lf 7822257256844736544822) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582258228) (lf 6272631652368769122316) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 83418980840616371454885892) (lf 878307491996762156) (lf 8707773031077955321912) (lf 83418980840616371454885892)) (node (lf 9076653869361651826838) (lf 1116978477548503068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1117024657037197384) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 8560226075896518934540) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270363) (lf 107214598537270) (lf 270363) (lf 270363)) (node (lf 68723570810925) (lf 9150566937645734903848) (lf 68723570810925) (lf 68723570810925)) (node (lf 7986798663) (lf 81370236518420) (lf 7986798663) (lf 7986798663)) (node (lf 3522847) (lf 9002902902068126203924) (lf 3522847) (lf 3522847))) (node (node (lf 57728185999397) (lf 131954482577520) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410416439435) (lf 864786790799114286) (lf 120410416439435) (lf 120410416439435)) (node (lf 1080994218402152620) (lf 1062954527366152242) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3490127) (lf 8117477209723059650596) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 129753513033766) (lf 1597573)) (node (lf 90068884532266470469812234) (lf 819749693805658128) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 1080963973643681844) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 1044943972181205062) (lf 1974385) (lf 1974385))) (node (node (lf 774704907278172292) (lf 10939760656) (lf 129756331606096) (lf 774704907278172292)) (node (lf 837769598262853778) (lf 774704901304713244) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134155184283858) (lf 8855301948771138011194) (lf 134155184283858) (lf 134155184283858)) (node (lf 16712130743) (lf 8707628891700623392780) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237141) (lf 107214061240366) (lf 1044938474623008828) (lf 1237141)) (node (lf 136902151184553) (lf 774711503206318120) (lf 136902151184553) (lf 136902151184553)) (node (lf 17181671632) (lf 1080981566635507798) (lf 17181671632) (lf 17181671632)) (node (lf 2056431) (lf 7305649324896429572116) (lf 2056431) (lf 2056431))) (node (node (lf 319523) (lf 981891934036115520) (lf 319523) (lf 319523)) (node (lf 1564847) (lf 94566321913900) (lf 1564847) (lf 1564847)) (node (lf 62129453998121) (lf 1062939679261450276) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309875) (lf 9002758795676143108132) (lf 3309875) (lf 3309875)))) (node (node (node (lf 172037) (lf 3342709) (lf 9002812842170206535722) (lf 172037)) (node (lf 33538124898341) (lf 119852807651344) (lf 33538124898341) (lf 33538124898341)) (node (lf 1071970524325265550) (lf 1080969471201902644) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1153054011731837136) (lf 115461539430482) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1225023080250851340) (lf 927831143905607708) (lf 6936804531906789441586) (lf 1225023080250851340)) (node (lf 33538930286613) (lf 837755296490618908) (lf 33538930286613) (lf 33538930286613)) (node (lf 135254360342678) (lf 1080969471201968192) (lf 135254360342678) (lf 135254360342678)) (node (lf 113643749955258445145505848) (lf 8117369110137863028748) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12550627475) (lf 10939334708) (lf 990902974870650954) (lf 12550627475)) (node (lf 138001394393243) (lf 92367298658344) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925315) (lf 891789696731439116) (lf 1925315) (lf 1925315)) (node (lf 2105585) (lf 108861583835156) (lf 2105585) (lf 2105585))) (node (node (lf 774711505958748292) (lf 13087244360) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1630279) (lf 954857684640268332) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461608) (lf 12819300408) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3522875) (lf 11006574628) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 111063023042616) (lf 11208417415)) (node (lf 103915460010125) (lf 116553870278672) (lf 103915460010125) (lf 103915460010125)) (node (lf 12470512453668972429395) (lf 981901273039798324) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16846315731) (lf 1099005865245966440) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013756563) (lf 92369916067880) (lf 9002956961756329164850) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 8855274910680699322396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 1117005965339246664) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 7748524300655548481548) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572230805) (lf 837769597188259894) (lf 1098993765584666706) (lf 121506572230805)) (node (lf 33539064504349) (lf 954855485617012776) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906709733) (lf 12819005460) (lf 15906709733) (lf 15906709733)) (node (lf 3277077) (lf 9002812830075578630164) (lf 3277077) (lf 3277077))) (node (node (lf 100616656707719) (lf 116561319788628) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047028807) (lf 1116987273910353964) (lf 7047028807) (lf 7047028807)) (node (lf 16846250155) (lf 15570108511) (lf 16846250155) (lf 16846250155)) (node (lf 3227975) (lf 828752497295687716) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13624369291) (lf 107214866432016) (lf 134153036005436) (lf 13624369291)) (node (lf 131403384971407) (lf 117656066375696) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241820755) (lf 9150449851752004452406) (lf 6241820755) (lf 6241820755)) (node (lf 136905641320661) (lf 6936714439023520940044) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10537312389) (lf 927848737165393964) (lf 945857082723811384) (lf 10537312389)) (node (lf 31339772813353) (lf 927827293467426844) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605853) (lf 8855392031758801862734) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 8707809035685718540300) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221199) (lf 927848738104918074) (lf 221199) (lf 221199)) (node (lf 106115557187741) (lf 1116985074887098408) (lf 106115557187741) (lf 106115557187741)) (node (lf 16577798375) (lf 1044916484390510612) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 8707773011286746021908) (lf 3309861) (lf 3309861))) (node (node (lf 11342766245) (lf 774704900767711248) (lf 11342766245) (lf 11342766245)) (node (lf 1053955576127045770) (lf 954858784151896110) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 891817741928415288) (lf 1957999) (lf 1957999)) (node (lf 3342675) (lf 9002956954059747770404) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 7305757421183091310630) (lf 1597575)) (node (lf 102815948431499) (lf 1080958476085461008) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929432590) (lf 927843783054671924) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577312605488510992464) (lf 945866978798223434) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3154255887) (lf 783715955829489692) (lf 129756465823826) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 774704902646890524) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 1080966172667084858) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 108861046964236) (lf 16577781943) (lf 16577781943))) (node (node (lf 12349259924) (lf 963877534318641198) (lf 8560199086184591867974) (lf 12349259924)) (node (lf 1531963) (lf 7822203205952626606120) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 666609717040283660) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 8560027921910960783380) (lf 1958079) (lf 1958079))) (node (node (lf 1368227) (lf 105564056027200) (lf 1368227) (lf 1368227)) (node (lf 96718788228421268288241696) (lf 7822239236948668891180) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108807751456828358694338600) (lf 990883183862710310) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359031) (lf 7674611236765148987428) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1351813) (lf 3424633) (lf 8707908131370195288106) (lf 1351813)) (node (lf 59927477723179) (lf 864791188308672528) (lf 59927477723179) (lf 59927477723179)) (node (lf 5436465169) (lf 116553870278708) (lf 5436465169) (lf 5436465169)) (node (lf 7986913395) (lf 1062964968028889170) (lf 7986913395) (lf 7986913395))) (node (node (lf 1204243) (lf 981874339434151964) (lf 7748461271151486107698) (lf 1204243)) (node (lf 64325255864341) (lf 954848888547082268) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526426882133) (lf 8855392024062220468288) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775456441) (lf 7748461250260765179916) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698373275) (lf 116559171977268) (lf 8707854105766852788298) (lf 14698373275)) (node (lf 138001260044443) (lf 8855256902879259574312) (lf 138001260044443) (lf 138001260044443)) (node (lf 8929278100447367282850) (lf 945832893937762316) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 120956211920916) (lf 3187075) (lf 3187075))) (node (node (lf 1026915284114751620) (lf 981897979403911246) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736546106405347334) (lf 1116987273641525292) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1925227) (lf 13288333382) (lf 1925227) (lf 1925227)) (node (lf 3440961) (lf 134151425392676) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1384581) (lf 89620666875920) (lf 120958627840056) (lf 1384581)) (node (lf 846771849111306380) (lf 136347495497744) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12470512453668972421138) (lf 1080981565829988404) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 2007157) (lf 81373255860236) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 92369916493864) (lf 846777890921480248) (lf 1220629)) (node (lf 101717107859607) (lf 7822284264148849655836) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 1080980466318344264) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315707) (lf 9002902897670079692812) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914386137229) (lf 107214598111286) (lf 1098999263142838360) (lf 103914386137229)) (node (lf 68723570860061) (lf 1116985074618269736) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906676901) (lf 860290892853379092) (lf 15906676901) (lf 15906676901)) (node (lf 3391773) (lf 9002839851673342902292) (lf 3391773) (lf 3391773))) (node (node (lf 8486322024707362447522) (lf 1117010368419266646) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7047094345) (lf 927837185984856110) (lf 7047094345) (lf 7047094345)) (node (lf 8389533805) (lf 16375513183) (lf 8389533805) (lf 8389533805)) (node (lf 3162443) (lf 8707709969688055742500) (lf 3162443) (lf 3162443)))) (node (node (node (lf 15944059559947) (lf 13086818320) (lf 129755660517446) (lf 15944059559947)) (node (lf 1071961176664260750) (lf 131949717749776) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6241853525) (lf 981884780365283382) (lf 6241853525) (lf 6241853525)) (node (lf 136355885498580) (lf 7748371178268217606156) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1237015) (lf 1080958479508570156) (lf 7453376421863937851452) (lf 1237015)) (node (lf 66524279136297) (lf 954848891231698972) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369885) (lf 9150666037728258162766) (lf 8389369885) (lf 8389369885)) (node (lf 1056891) (lf 1062926485121859596) (lf 1056891) (lf 1056891))) (node (node (lf 86441664369572614215221262) (lf 1080966176089964602) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 105565801365676) (lf 8855220876281263800364) (lf 105565801365676) (lf 105565801365676)) (node (lf 16040911015) (lf 12819136548) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 9002956945263654748180) (lf 3309863) (lf 3309863))) (node (node (lf 12416524453) (lf 954848888546885648) (lf 12416524453) (lf 12416524453)) (node (lf 761931) (lf 7822347324439237607470) (lf 761931) (lf 761931)) (node (lf 7449927727) (lf 1062954527768805432) (lf 7449927727) (lf 7449927727)) (node (lf 3211609) (lf 8707908128071660404772) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 101166210285606) (lf 155653)) (node (lf 1400875) (lf 819747494782369808) (lf 1400875) (lf 1400875)) (node (lf 761937) (lf 954858786836348974) (lf 761937) (lf 761937)) (node (lf 16175194287) (lf 1098983325056270396) (lf 16175194287) (lf 16175194287))) (node (node (lf 3020136461) (lf 117660831105040) (lf 127556905664586) (lf 3020136461)) (node (lf 30240126951443) (lf 756690504137375772) (lf 30240126951443) (lf 30240126951443)) (node (lf 7852499029) (lf 9150539923744552026166) (lf 7852499029) (lf 7852499029)) (node (lf 8121147507) (lf 9002749775282748817420) (lf 8121147507) (lf 8121147507))) (node (node (lf 1499287) (lf 95668450787374) (lf 7748542341442337062972) (lf 1499287)) (node (lf 11511308765289750364200) (lf 6715389554328785485864) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 121510666338460) (lf 963886876812034132) (lf 121510666338460) (lf 121510666338460)) (node (lf 974959) (lf 8707908114877520871436) (lf 974959) (lf 974959))) (node (node (lf 1564823) (lf 105564055601216) (lf 1564823) (lf 1564823)) (node (lf 532543) (lf 94562832252972) (lf 532543) (lf 532543)) (node (lf 1908841) (lf 909817291058266148) (lf 1908841) (lf 1908841)) (node (lf 3506477) (lf 8707854076080038838292) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597587) (lf 3482023) (lf 1044926379995103270) (lf 1597587)) (node (lf 129205167022219) (lf 100059182432272) (lf 129205167022219) (lf 129205167022219)) (node (lf 114912858267791) (lf 1116994970222805044) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192074449) (lf 1062960575552520266) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745222791) (lf 878301993364799516) (lf 16375513176) (lf 11745222791)) (node (lf 33538661834789) (lf 8855211860285916020764) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038939215052822) (lf 954865383906115642) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077785) (lf 127552744914956) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3959644179) (lf 1116999921649516590) (lf 1044943972181147718) (lf 3959644179)) (node (lf 94905178124558541550665754) (lf 92363808997416) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 765688908842614796) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 8560036929110215540756) (lf 8658067521) (lf 8658067521))) (node (node (lf 29139809902597) (lf 116561319460936) (lf 29139809902597) (lf 29139809902597)) (node (lf 140750441922748) (lf 837764097012875308) (lf 140750441922748) (lf 140750441922748)) (node (lf 136904835915945) (lf 860288695306485802) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522871) (lf 97867541135396) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9666409167489918418951) (lf 3375485) (lf 115460666966066) (lf 9666409167489918418951)) (node (lf 59927477723149) (lf 102262903357456) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436416017) (lf 954876376337989684) (lf 5436416017) (lf 5436416017)) (node (lf 111830139851395719213236274) (lf 129755190755416) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5570453523) (lf 1116999920441557020) (lf 846774592386596914) (lf 5570453523)) (node (lf 93091568025198314593337380) (lf 85770228891676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549304248486510676) (lf 8855419045659984740416) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1153058410315284712) (lf 7453331359479384997900) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 51131384569877) (lf 119859854393396) (lf 8707854109065387671632) (lf 51131384569877)) (node (lf 9224227823600260169882) (lf 9150422822457658785832) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258149) (lf 1044912086343999500) (lf 7047258149) (lf 7047258149)) (node (lf 3375377) (lf 6936777493816350752788) (lf 3375377) (lf 3375377))) (node (node (lf 30239724199943) (lf 113262784905294) (lf 30239724199943) (lf 30239724199943)) (node (lf 1035945575865442498) (lf 9150539918246993887276) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040960235) (lf 13959422032) (lf 16040960235) (lf 16040960235)) (node (lf 3178821) (lf 7748434241857140441124) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597722763) (lf 95668450738192) (lf 111063291478076) (lf 9597722763)) (node (lf 1062952877763625100) (lf 1117005965339246608) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8043744303020015894674) (lf 1117024657037197364) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727329169461) (lf 8559955859918876213260) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10182981046450943836164) (lf 819749701120606252) (lf 891813887195267128) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 963856087936204828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020867820241050) (lf 1080983764853276744) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 68727732084845) (lf 8707773006888699510796) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 990878240020267148) (lf 1116992774085738550) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723839311917) (lf 8855401018067335692328) (lf 68723839311917) (lf 68723839311917)) (node (lf 7986815079) (lf 945860935041040404) (lf 7986815079) (lf 7986815079)) (node (lf 3408159) (lf 7453376399873705295892) (lf 3408159) (lf 3408159))) (node (node (lf 31338833174565) (lf 119859854671962) (lf 31338833174565) (lf 31338833174565)) (node (lf 6107553867) (lf 95665833541678) (lf 6107553867) (lf 6107553867)) (node (lf 132507057823917) (lf 105015306551346) (lf 132507057823917) (lf 132507057823917)) (node (lf 3408207) (lf 8560181053094384680996) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 11140792358) (lf 1138821)) (node (lf 32438747488267) (lf 1116985074618007568) (lf 32438747488267) (lf 32438747488267)) (node (lf 761869) (lf 927841584031383604) (lf 761869) (lf 761869)) (node (lf 16040911023) (lf 990900782491205702) (lf 16040911023) (lf 16040911023))) (node (node (lf 85771370446980) (lf 131954482479120) (lf 13959364688) (lf 85771370446980)) (node (lf 92487031319405306755432466) (lf 9150341751067296202780) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510330785941) (lf 1116992771468492854) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130803) (lf 7674611223571009454092) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 864786796906020910) (lf 945859281747066940) (lf 12282159239)) (node (lf 136901614297257) (lf 7822194198753371848744) (lf 136901614297257) (lf 136901614297257)) (node (lf 17248788689) (lf 1080980467123880020) (lf 17248788689) (lf 17248788689)) (node (lf 2105583) (lf 6567779561946705330196) (lf 2105583) (lf 2105583))) (node (node (lf 4362346513) (lf 954870336271843392) (lf 4362346513) (lf 4362346513)) (node (lf 1581247) (lf 981879282806980652) (lf 1581247) (lf 1581247)) (node (lf 66527500738601) (lf 990882084351082532) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522863) (lf 91270471270436) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2483134469) (lf 3178869) (lf 127554758180906) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 113254932578320) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 936862535504150670) (lf 954868679756480564) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9445818464107210014928) (lf 1044949475577888848) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 44531361898509) (lf 878307490923020316) (lf 129757942218856) (lf 44531361898509)) (node (lf 64324987412517) (lf 7822203199355556839452) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116066455) (lf 954868679756546112) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950943288) (lf 6936777489418304241676) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537361547) (lf 102265520603188) (lf 8707800062571324244042) (lf 10537361547)) (node (lf 138001394393267) (lf 981877083783725096) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892547) (lf 860288693293219852) (lf 1892547) (lf 1892547)) (node (lf 17249018097) (lf 97866467393556) (lf 17249018097) (lf 17249018097))) (node (node (lf 88255274414894044026257412) (lf 131954482479176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 9150449846254446313516) (lf 1728707) (lf 1728707)) (node (lf 136905372803241) (lf 93464864423978) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440955) (lf 111061680865316) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1630343) (lf 3506557) (lf 134152364916786) (lf 1630343)) (node (lf 103915460059277) (lf 1116998268757737488) (lf 103915460059277) (lf 103915460059277)) (node (lf 16107839694) (lf 1117005965339246644) (lf 16107839694) (lf 16107839694)) (node (lf 16443662515) (lf 1044956066809110620) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 92369915904040) (lf 9002902918560800620594) (lf 14161191059)) (node (lf 65424633258023) (lf 819740902410338332) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961290) (lf 954876376337989704) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058410315186360) (lf 9002857861673805905932) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85837127663780156267462668) (lf 136352529055796) (lf 990907372917162066) (lf 85837127663780156267462668)) (node (lf 35738222026781) (lf 9150449844055423057960) (lf 35738222026781) (lf 35738222026781)) (node (lf 958565) (lf 860277698713649172) (lf 958565) (lf 958565)) (node (lf 3522833) (lf 801722103438393364) (lf 3522833) (lf 3522833))) (node (node (lf 100617059377319) (lf 1080980471888609364) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 8855419034664868462636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 778328) (lf 16040943819) (lf 16040943819)) (node (lf 3342661) (lf 9002812838871671652388) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11476787339) (lf 100066497314832) (lf 120958896275516) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 1117009263874179088) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1744981) (lf 864791188845625398) (lf 1744981) (lf 1744981)) (node (lf 112434528969722038816768052) (lf 90169349013516) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10182981059645553156100) (lf 94568939323436) (lf 936849883469054008) (lf 10182981059645553156100)) (node (lf 9076653868811560468630) (lf 85770229055516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869909) (lf 131949717749832) (lf 6241869909) (lf 6241869909)) (node (lf 68727329366077) (lf 8707800028486463782924) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270359) (lf 864793393975787578) (lf 270359) (lf 270359)) (node (lf 68723570810909) (lf 981877086065737768) (lf 68723570810909) (lf 68723570810909)) (node (lf 7986798631) (lf 990896931314827284) (lf 7986798631) (lf 7986798631)) (node (lf 3178789) (lf 7748542319452104507412) (lf 3178789) (lf 3178789))) (node (node (lf 1333122668064743462) (lf 136350381604984) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 129206509461643) (lf 7822284274044454305838) (lf 129206509461643) (lf 129206509461643)) (node (lf 131957302050988) (lf 1062947375842844722) (lf 131957302050988) (lf 131957302050988)) (node (lf 3162451) (lf 8707773020082839044132) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 134151559610406) (lf 1138823)) (node (lf 102816082665643) (lf 864785690750451728) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535523139655) (lf 100063880069172) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856946281) (lf 1062958376529264710) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 94568470126724) (lf 13087244304) (lf 134154378182736) (lf 94568470126724)) (node (lf 1089973376620322978) (lf 6715389547731715719196) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 120960574963860) (lf 9150449853951027707962) (lf 120960574963860) (lf 120960574963860)) (node (lf 16577880279) (lf 97865930522636) (lf 16577880279) (lf 16577880279))) (node (node (lf 12416376981) (lf 954858789453594670) (lf 1098981670956761148) (lf 12416376981)) (node (lf 16711688377) (lf 783718697629237288) (lf 16711688377) (lf 16711688377)) (node (lf 2097360) (lf 1117012562677792858) (lf 2097360) (lf 2097360)) (node (lf 2056383) (lf 7674584206371291693076) (lf 2056383) (lf 2056383))) (node (node (lf 352291) (lf 1080969474624847936) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 6863008545114027376684) (lf 1581121) (lf 1581121)) (node (lf 66527500509225) (lf 1098983323445657636) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326259) (lf 93469494558756) (lf 3326259) (lf 3326259)))) (node (node (node (lf 303109) (lf 3252619) (lf 846770194340085802) (lf 303109)) (node (lf 24741897609229) (lf 131948911951888) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 1116998268757737524) (lf 1712209) (lf 1712209)) (node (lf 1153054011731804368) (lf 115455096979538) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10035389081661512728588) (lf 927848736091652124) (lf 7305739413381651562546) (lf 10035389081661512728588)) (node (lf 64325524332597) (lf 864776894657495068) (lf 64325524332597) (lf 64325524332597)) (node (lf 135254360244374) (lf 1116998268757803072) (lf 135254360244374) (lf 135254360244374)) (node (lf 113643749955257345633878072) (lf 6936804511016068513804) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14698111123) (lf 13086818356) (lf 1044946171204403274) (lf 14698111123)) (node (lf 102816351084699) (lf 7084369471799921393704) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 891789698409218060) (lf 1925283) (lf 1925283)) (node (lf 17248952513) (lf 111060607123476) (lf 17248952513) (lf 17248952513))) (node (node (lf 1026915284316102818) (lf 954876381639639118) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 47834058006599) (lf 963864884029227052) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020816129425576) (lf 12819333180) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3350935) (lf 120957285662756) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3408255) (lf 114361557975096) (lf 13355901063)) (node (lf 130304812884133) (lf 117653516124176) (lf 130304812884133) (lf 130304812884133)) (node (lf 12470404365078758055954) (lf 1080980466318344244) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16846315699) (lf 1099008064269221996) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161240211) (lf 1080956280485314600) (lf 1098976173398622258) (lf 14161240211)) (node (lf 101717107957927) (lf 9150422815860589019164) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 113258019799112) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 891789697939456012) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186381) (lf 878304194132918326) (lf 9003074072938827055186) (lf 103914386186381)) (node (lf 68723570860085) (lf 963862685005971496) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443580645) (lf 9932890132) (lf 16443580645) (lf 16443580645)) (node (lf 3293461) (lf 6936804515414115024916) (lf 3293461) (lf 3293461))) (node (node (lf 127005875314855) (lf 981902377450422358) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874311) (lf 837765192095268910) (lf 57729796874311) (lf 57729796874311)) (node (lf 15772246187) (lf 15839256684) (lf 15772246187) (lf 15772246187)) (node (lf 3260743) (lf 8707691955289546227748) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13624500363) (lf 105564055535632) (lf 114362497499206) (lf 13624500363)) (node (lf 131403384938639) (lf 1080983764853276688) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433491) (lf 864791192335286326) (lf 7852433491) (lf 7852433491)) (node (lf 136905641205973) (lf 7305649320498383061004) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14295474325) (lf 954857689941966892) (lf 9002956965054864048184) (lf 14295474325)) (node (lf 66524279136309) (lf 8043735265026314502172) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369941) (lf 9150539936938691559502) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672121417788) (lf 9002956940865608237068) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778267) (lf 954870335869190202) (lf 778267) (lf 778267)) (node (lf 103916399599773) (lf 783720896652492844) (lf 103916399599773) (lf 103916399599773)) (node (lf 15638257863) (lf 1062954525352886292) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 9002947938064399990804) (lf 3326245) (lf 3326245))) (node (node (lf 12416524455) (lf 85765396856848) (lf 12416524455) (lf 12416524455)) (node (lf 1053962173196812426) (lf 981880382318772270) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 909832140437930040) (lf 7584211023) (lf 7584211023)) (node (lf 3408215) (lf 1044925280483475492) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204363) (lf 3375473) (lf 7748479278952925855782) (lf 1204363)) (node (lf 129205167038635) (lf 1116987273641295888) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858300615) (lf 954865381221548084) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132323242064) (lf 111057050468426) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5301739535) (lf 878297595318222876) (lf 134154512400466) (lf 5301739535)) (node (lf 33538930286643) (lf 7600833263271384809500) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106587207) (lf 1116994970222919738) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 111060070252556) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 981880387217866798) (lf 8707773038774536716358) (lf 1269787)) (node (lf 33539064487979) (lf 9150368779262130241576) (lf 33539064487979) (lf 33539064487979)) (node (lf 13060808272824844976162) (lf 860277698176778252) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 1153058960071049406) (lf 8707601874500905631764) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 1400995) (lf 107215269625920) (lf 1400995) (lf 1400995)) (node (lf 11806492703664705601568) (lf 8855256905078282829868) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 108807751488355205487591464) (lf 1062940778773078054) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408183) (lf 765702102512386084) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 101167015591986) (lf 10000375941)) (node (lf 59926403964941) (lf 954863182198259728) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843434569) (lf 119852807815220) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852679251) (lf 1098993770618060882) (lf 7852679251) (lf 7852679251))) (node (node (lf 1812111379) (lf 981891931620196380) (lf 8707691962986127622194) (lf 1812111379)) (node (lf 33538661720085) (lf 963856087936040988) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882121) (lf 9150539929242110165056) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956283625) (lf 828739303156154380) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8043618171440365453450) (lf 116561319460916) (lf 8707908148962381332554) (lf 8043618171440365453450)) (node (lf 7010609527555859234970) (lf 9150404808059149271080) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876069) (lf 105012756414476) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 127553281785876) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 1080977171206242382) (lf 1368103) (lf 1368103)) (node (lf 12027736550504451858438) (lf 94566322077740) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7449976939) (lf 13557555274) (lf 7449976939) (lf 7449976939)) (node (lf 3473729) (lf 6789203550022498926628) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11275387012) (lf 107212852920336) (lf 127555697705016) (lf 11275387012)) (node (lf 1062952877763674276) (lf 8322088976) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 120410953392339) (lf 117656066375732) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867109) (lf 6936642381429482881036) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 29139004465171) (lf 107213659013160) (lf 8560136028093227171896) (lf 29139004465171)) (node (lf 135802102669479) (lf 8855301932278463594524) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139035) (lf 1117009263874179144) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846250203) (lf 7674755338759085572108) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572181645) (lf 963877534855512118) (lf 1062977062656868440) (lf 121506572181645)) (node (lf 35738221977645) (lf 92367298822184) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443547813) (lf 891794096455729172) (lf 16443547813) (lf 16443547813)) (node (lf 3473693) (lf 7305757411287486660628) (lf 3473693) (lf 3473693))) (node (node (lf 8486285992611741450374) (lf 117660831416406) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047159881) (lf 954858784151732270) (lf 7047159881) (lf 7047159881)) (node (lf 68727060930605) (lf 860290894866645042) (lf 68727060930605) (lf 68727060930605)) (node (lf 3244363) (lf 9002857874867945439268) (lf 3244363) (lf 3244363)))) (node (node (node (lf 15944059559941) (lf 113260637044752) (lf 134153707094086) (lf 15944059559941)) (node (lf 1071961176664227982) (lf 6346436651858344083484) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133264076821) (lf 1080963973643829302) (lf 51133264076821) (lf 51133264076821)) (node (lf 1117027414004498644) (lf 738667310608580620) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3691175955) (lf 1080971124496269356) (lf 7748524327043827548220) (lf 3691175955)) (node (lf 35737953542185) (lf 9150566931048665137180) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832853205) (lf 1080977168588996686) (lf 14832853205) (lf 14832853205)) (node (lf 1056887) (lf 1098955282677694476) (lf 1056887) (lf 1056887))) (node (node (lf 1269911) (lf 1080971125435793466) (lf 1269911) (lf 1269911)) (node (lf 105565801365660) (lf 9150368781461153497132) (lf 105565801365660) (lf 105565801365660)) (node (lf 16577781959) (lf 11006631972) (lf 16577781959) (lf 16577781959)) (node (lf 3424553) (lf 990873288056700948) (lf 3424553) (lf 3424553))) (node (node (lf 128105521160357) (lf 1116978477548142608) (lf 128105521160357) (lf 128105521160357)) (node (lf 893003) (lf 7896161322331974303790) (lf 893003) (lf 893003)) (node (lf 7449731119) (lf 1098983324787834936) (lf 7449731119) (lf 7449731119)) (node (lf 3277145) (lf 9003056033251550101540) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155655) (lf 3490139) (lf 103365233573926) (lf 155655)) (node (lf 32438747504683) (lf 864783491727163408) (lf 32438747504683) (lf 32438747504683)) (node (lf 893009) (lf 837769590141796404) (lf 893009) (lf 893009)) (node (lf 16040943823) (lf 909835989198389318) (lf 16040943823) (lf 16040943823))) (node (node (lf 95118293049483) (lf 119857706909712) (lf 129755928952906) (lf 95118293049483)) (node (lf 63225610018867) (lf 7822176177757792567324) (lf 63225610018867) (lf 63225610018867)) (node (lf 6241820693) (lf 954863184882860086) (lf 6241820693) (lf 6241820693)) (node (lf 8121147479) (lf 91268860657676) (lf 8121147479) (lf 8121147479))) (node (node (lf 1761431) (lf 107214061076526) (lf 909830484728037436) (lf 1761431)) (node (lf 12953526455) (lf 6862963506918730334248) (lf 12953526455) (lf 12953526455)) (node (lf 778331) (lf 8855419056655101018196) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 9003074034455920082956) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 104463940632718) (lf 107215269199936) (lf 104463940632718) (lf 104463940632718)) (node (lf 516155) (lf 927836086473228332) (lf 516155) (lf 516155)) (node (lf 66527500755017) (lf 945846088077295652) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359023) (lf 9003001981259928535060) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 101166478721066) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 102258474123280) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131405666967695) (lf 102262903357492) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057856721) (lf 1062960569982378058) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13892706439) (lf 837759151358033948) (lf 127558113624156) (lf 13892706439)) (node (lf 33538661834773) (lf 9150359765465805717532) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116164807) (lf 9150566947541339553850) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077753) (lf 129751768203276) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959644171) (lf 95668451377198) (lf 8707854103567829532742) (lf 3959644171)) (node (lf 94905178124558541550600218) (lf 927833887449972776) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 12818939916) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 93468420816916) (lf 8658034801) (lf 8658034801))) (node (node (lf 88255274414894044227608610) (lf 117660831105096) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140750441922744) (lf 864785691287486508) (lf 140750441922744) (lf 140750441922744)) (node (lf 136905372803301) (lf 860290894329774122) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277113) (lf 101166076067876) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1171591) (lf 3391869) (lf 11946098738) (lf 1171591)) (node (lf 11068532865973856010252) (lf 105557948629008) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7583965201) (lf 963883575726948404) (lf 7583965201) (lf 7583965201)) (node (lf 16577896691) (lf 129749620613208) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 89620667662364) (lf 9002857882564526833714) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 7084369465202851627036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549304248486510664) (lf 9150666030031676768320) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 9445854497302812360888) (lf 7748479264659274694668) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85835946946058649289785356) (lf 131952334995508) (lf 8707908152260916215888) (lf 85835946946058649289785356)) (node (lf 1548349) (lf 864783492264230952) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 1062954524816015372) (lf 7852630117) (lf 7852630117)) (node (lf 3408145) (lf 7305712375291212873748) (lf 3408145) (lf 3408145))) (node (node (lf 56628540203047) (lf 963886881576763476) (lf 56628540203047) (lf 56628540203047)) (node (lf 963883583311200390) (lf 954857687324721196) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846266603) (lf 14094426194) (lf 16846266603) (lf 16846266603)) (node (lf 3195205) (lf 801730899531415588) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10403029131) (lf 107214061027344) (lf 114361826410556) (lf 10403029131)) (node (lf 1433647) (lf 113258019799056) (lf 1433647) (lf 1433647)) (node (lf 8929188018558074372242) (lf 131949717749812) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187077582389332) (lf 8707529812508821061644) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182981059645553156114) (lf 837764099630121004) (lf 7748542339243313807416) (lf 10182981059645553156114)) (node (lf 9076653869361651925158) (lf 981870486714122268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020867820175514) (lf 1117012562409111624) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 68727732084829) (lf 9002920912068589207564) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 990895282651873428) (lf 1116999922186387510) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 68723839311901) (lf 963862687556223016) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274567) (lf 945837291984273428) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 891794095985967124) (lf 3473695) (lf 3473695))) (node (node (lf 57727112241189) (lf 1117024662070427760) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175328519692063694858) (lf 7822239238048180518958) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 131957302051044) (lf 990896933328093234) (lf 131957302051044) (lf 131957302051044)) (node (lf 3440975) (lf 9002902910864219226148) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 120957419880486) (lf 1204357)) (node (lf 58827831894059) (lf 92367298560016) (lf 58827831894059) (lf 58827831894059)) (node (lf 892941) (lf 954863182198259764) (lf 892941) (lf 892941)) (node (lf 16040714415) (lf 990900776048754758) (lf 16040714415) (lf 16040714415))) (node (node (lf 94567463469188) (lf 136350381572112) (lf 120960238452816) (lf 94567463469188)) (node (lf 133603213631667) (lf 756690507627036700) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470319253) (lf 864793387868880954) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130791) (lf 765688908372852748) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 878307492130979886) (lf 9002956967253887303740) (lf 14429642887)) (node (lf 16711622839) (lf 8855211866882985787432) (lf 16711622839) (lf 16711622839)) (node (lf 1802448) (lf 1117009264142909524) (lf 1802448) (lf 1802448)) (node (lf 2105535) (lf 6789140490831622602772) (lf 2105535) (lf 2105535))) (node (node (lf 1335331) (lf 963877535526600768) (lf 1335331) (lf 1335331)) (node (lf 1564859) (lf 1080958476085526572) (lf 1564859) (lf 1564859)) (node (lf 66528037642313) (lf 1044940127917113380) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162419) (lf 6567788577942053109796) (lf 3162419) (lf 3162419)))) (node (node (node (lf 106501) (lf 3277173) (lf 129753781469226) (lf 106501)) (node (lf 8633913991695749628042) (lf 116553870114832) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071971074416656526) (lf 963875879145439284) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1153054011731837160) (lf 1044949469739343952) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1224996691971784716) (lf 89620667236380) (lf 134155988795496) (lf 1224996691971784716)) (node (lf 64324987412501) (lf 783712105391308828) (lf 64324987412501) (lf 64324987412501)) (node (lf 135254360342726) (lf 963875879145504832) (lf 135254360342726) (lf 135254360342726)) (node (lf 113643749955258445950812216) (lf 7305712370893166362636) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12550643867) (lf 107214866432052) (lf 8707809069770579001418) (lf 12550643867)) (node (lf 103916399583387) (lf 1080956277062271016) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892515) (lf 828739303625916428) (lf 1892515) (lf 1892515)) (node (lf 2105593) (lf 101165002326036) (lf 2105593) (lf 2105593))) (node (node (lf 95119098552453) (lf 136352529055816) (lf 95119098552453) (lf 95119098552453)) (node (lf 696393) (lf 864785694777147436) (lf 696393) (lf 696393)) (node (lf 1117024664621465828) (lf 1098983323848310826) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473723) (lf 114360215797796) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208351879) (lf 3539325) (lf 103366441533496) (lf 11208351879)) (node (lf 130304812884139) (lf 105561438289936) (lf 130304812884139) (lf 130304812884139)) (node (lf 1728595) (lf 113258019799092) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 1062970465587028060) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 819747502097350696) (lf 7748542335944778924082) (lf 12013723795)) (node (lf 65424633159703) (lf 7084387479601361141788) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357961242) (lf 963883575726948424) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410180968632) (lf 7453376395475658784780) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 85837127663781805736230924) (lf 10939760692) (lf 1044950569250914386) (lf 85837127663781805736230924)) (node (lf 68723839311931) (lf 864783495753891880) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564517) (lf 738671709124853780) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 8560090972305744085012) (lf 3178773) (lf 3178773))) (node (node (lf 96218610196615) (lf 1117009268907638868) (lf 96218610196615) (lf 96218610196615)) (node (lf 5436416071) (lf 9150666019036560490540) (lf 5436416071) (lf 5436416071)) (node (lf 16040943787) (lf 14765514844) (lf 16040943787) (lf 16040943787)) (node (lf 3162439) (lf 6936804524210208047140) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13624270987) (lf 107214597963792) (lf 127555966140476) (lf 13624270987)) (node (lf 96218744414351) (lf 116556554731536) (lf 96218744414351) (lf 96218744414351)) (node (lf 5973385299) (lf 7822284278442500816950) (lf 5973385299) (lf 5973385299)) (node (lf 112434676543674628493180980) (lf 6567779557548658819084) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10537312403) (lf 107213927022636) (lf 8560226100085774745656) (lf 10537312403)) (node (lf 1515577) (lf 8043708243428550230044) (lf 1515577) (lf 1515577)) (node (lf 8389369947) (lf 136347764326472) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419804) (lf 9002947933666353479692) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270351) (lf 878307492936286266) (lf 270351) (lf 270351)) (node (lf 68723570745373) (lf 9150666016837537234984) (lf 68723570745373) (lf 68723570745373)) (node (lf 6912794663) (lf 990873288258060308) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 909808494495481876) (lf 3195173) (lf 3195173))) (node (node (lf 1333122668064743460) (lf 136352529088632) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 1053962173398212802) (lf 864786794288775214) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 130307833233580) (lf 1098983324385181746) (lf 130307833233580) (lf 130307833233580)) (node (lf 3195219) (lf 8707800041680603316260) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1204359) (lf 3260777) (lf 6936777503711955402790) (lf 1204359)) (node (lf 96218878664843) (lf 94562832187408) (lf 96218878664843) (lf 96218878664843)) (node (lf 100948774286038799349235726) (lf 864793387331960884) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 111225898279995991999184976) (lf 1062958370959122502) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1171471) (lf 878294296783290396) (lf 14093582418) (lf 1171471)) (node (lf 1089971177395601554) (lf 6862963500321660567580) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134154714497172) (lf 864793391358541882) (lf 134154714497172) (lf 134154714497172)) (node (lf 16577880247) (lf 101164465455116) (lf 16577880247) (lf 16577880247))) (node (node (lf 1515671) (lf 954870335063883822) (lf 9003056046445689634876) (lf 1515671)) (node (lf 16711622825) (lf 7084333443002902364200) (lf 16711622825) (lf 16711622825)) (node (lf 843877) (lf 1117024657305698416) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 7748371182666264117268) (lf 2023663) (lf 2023663))) (node (node (lf 417827) (lf 1080971125838446656) (lf 417827) (lf 417827)) (node (lf 11806208975238779568160) (lf 7084369473998944649260) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 108807751488355205487820872) (lf 12819152934) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375413) (lf 6567806592340562624548) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1155205) (lf 3375481) (lf 8707709972986590625834) (lf 1155205)) (node (lf 59926403964965) (lf 136347495333904) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465225) (lf 105561438289972) (lf 5436465225) (lf 5436465225)) (node (lf 1153054011597586640) (lf 990907373118521426) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1225023081257508878) (lf 954870333855924252) (lf 7453313365971596410930) (lf 1225023081257508878)) (node (lf 31339638464533) (lf 85766739230748) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108003719927611542) (lf 105561438355520) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775554793) (lf 7305739392490930634764) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550627467) (lf 113260637044788) (lf 1062960569982320714) (lf 12550627467)) (node (lf 138001260109995) (lf 819747495990444072) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 909804096918732812) (lf 1990851) (lf 1990851)) (node (lf 2105537) (lf 114359142055956) (lf 2105537) (lf 2105537))) (node (node (lf 8412490009117514285188) (lf 954876383787122766) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027736550504854519879) (lf 981879282807144492) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1117024664621465768) (lf 12617244732) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3375425) (lf 127554355527716) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13356032135) (lf 3506559) (lf 115461069619256) (lf 13356032135)) (node (lf 130303739076749) (lf 119852807815184) (lf 130303739076749) (lf 130303739076749)) (node (lf 12470512451469814947858) (lf 1117009263874179124) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16309182643) (lf 6051198665889813790732) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 1080971124227833896) (lf 9003056040948131495986) (lf 14161436819)) (node (lf 101717107957911) (lf 837755300919853084) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 963886874261880904) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255135803) (lf 8560181039900245147660) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230797) (lf 864791194952532022) (lf 1044956066809086040) (lf 121506572230797)) (node (lf 33539064438813) (lf 981877083783888936) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638241445) (lf 860285395295158292) (lf 15638241445) (lf 15638241445)) (node (lf 3326229) (lf 828743701202665492) (lf 3326229) (lf 3326229))) (node (node (lf 127005875364007) (lf 981902379597906006) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745223) (lf 864786790262145070) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224444023324234301610) (lf 15838576735) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293511) (lf 9002839860469435924516) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7453250302387237781643) (lf 107215269134352) (lf 13288276038) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 1117012562409111568) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5704933397) (lf 954863182198407222) (lf 5704933397) (lf 5704933397)) (node (lf 1117027414004498644) (lf 7453223273088327909388) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14295408773) (lf 954870334929666092) (lf 990893079266000952) (lf 14295408773)) (node (lf 35737953558569) (lf 8855392004271011168284) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820701) (lf 954876379022393422) (lf 6241820701) (lf 6241820701)) (node (lf 114852565098911132447113276) (lf 990868890010189836) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 188431) (lf 963877535123947578) (lf 188431) (lf 188431)) (node (lf 106115557073053) (lf 7822203208151649861676) (lf 106115557073053) (lf 106115557073053)) (node (lf 15638257831) (lf 1062930883168428052) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 945837291514511380) (lf 3162407) (lf 3162407))) (node (node (lf 128105521160359) (lf 864776894657298448) (lf 128105521160359) (lf 128105521160359)) (node (lf 8634058124478159274122) (lf 1080959575597318190) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 105015709204536) (lf 7584210991) (lf 7584210991)) (node (lf 3424599) (lf 1098968476817227812) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335435) (lf 3408241) (lf 846767995316830246) (lf 1335435)) (node (lf 129204227498123) (lf 94566321848336) (lf 129204227498123) (lf 129204227498123)) (node (lf 131405666967755) (lf 963872580610506804) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577380161132323209296) (lf 990902975072010314) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5301985295) (lf 89620667072540) (lf 14764703832) (lf 5301985295)) (node (lf 31339638579237) (lf 7822194192156302082076) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106587159) (lf 102262903472186) (lf 48934106587159) (lf 48934106587159)) (node (lf 9150697582724241866934) (lf 114358605185036) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1946378259) (lf 981891932828155950) (lf 9002920943954426413126) (lf 1946378259)) (node (lf 32439015923739) (lf 819747494782468136) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 738667311078342668) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 9002749779680795328532) (lf 2105473) (lf 2105473))) (node (node (lf 1466531) (lf 113260637044808) (lf 1466531) (lf 1466531)) (node (lf 11806492703664705568800) (lf 7084387488397454164012) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 108807751488355205353373736) (lf 12819185706) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3424567) (lf 8560054952304818077732) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 103366038880306) (lf 11074117765)) (node (lf 33538124849165) (lf 1116992771199516688) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523123217) (lf 131948912115764) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679219) (lf 120952655151192) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 1080953531236483100) (lf 9002839868166017318962) (lf 3422724115)) (node (lf 64325524299813) (lf 981870486713958428) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526426865737) (lf 954868682440998976) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956283577) (lf 8117396131735627300876) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1286173) (lf 117658683621428) (lf 9003074068540780544074) (lf 1286173)) (node (lf 9224227824150620029098) (lf 7084387486198430908456) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315726437) (lf 76972190007308) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 129752305074196) (lf 3285391) (lf 3285391))) (node (node (lf 30239724216359) (lf 1080977173353726030) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736550504854511622) (lf 8855364991469339918380) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7315742795) (lf 13556768842) (lf 7315742795) (lf 7315742795)) (node (lf 3506497) (lf 6936777502612443775012) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1138699) (lf 92369915805712) (lf 129754720993336) (lf 1138699)) (node (lf 1062944631225090188) (lf 954876376337989648) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 133605092925651) (lf 1080983764853276724) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867093) (lf 7305577262904345001996) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29139004465157) (lf 783720904101576748) (lf 8707709980683172020280) (lf 29139004465157)) (node (lf 100617327796375) (lf 9150449837458353291292) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855771) (lf 116556554731592) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250171) (lf 7748542315054057996300) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730837) (lf 981884785264377910) (lf 1099008059235991640) (lf 121508719730837)) (node (lf 35738221977629) (lf 8855392010868080934952) (lf 35738221977629) (lf 35738221977629)) (node (lf 1099008067021611172) (lf 909832138022010900) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3490077) (lf 7748479269057321205780) (lf 3490077) (lf 3490077))) (node (node (lf 8486322021408760414342) (lf 1080983768276009050) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333810761) (lf 963865983540690990) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584194605) (lf 891817741525762098) (lf 7584194605) (lf 7584194605)) (node (lf 3391821) (lf 7453376408669798318116) (lf 3391821) (lf 3391821)))) (node (node (node (lf 24740957921293) (lf 113262784528400) (lf 114362765934666) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 756690502795198492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852466261) (lf 1116992771199664182) (lf 7852466261) (lf 7852466261)) (node (lf 134706416615636) (lf 8117306059743079727116) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 5838921751) (lf 1116987276527599660) (lf 891816086218522684) (lf 5838921751)) (node (lf 66524816023605) (lf 981870488995971100) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832853149) (lf 8043744303011894837332) (lf 14832853149) (lf 14832853149)) (node (lf 1056879) (lf 8560280119092047478796) (lf 1056879) (lf 1056879))) (node (node (lf 1269903) (lf 1116999922454822970) (lf 1269903) (lf 1269903)) (node (lf 864795044787617948) (lf 819749693805723692) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16577781927) (lf 860285396368900132) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 1044916484390453268) (lf 3162411) (lf 3162411))) (node (node (lf 15637749925) (lf 85770228695056) (lf 15637749925) (lf 15637749925)) (node (lf 614413) (lf 8043735274921919152174) (lf 614413) (lf 614413)) (node (lf 16175194347) (lf 909830485197799484) (lf 16175194347) (lf 16175194347)) (node (lf 3293529) (lf 9003074047650059616292) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3539291) (lf 114360350015526) (lf 9518673074317735018500)) (node (lf 32438613270539) (lf 92363808899088) (lf 32438613270539) (lf 32438613270539)) (node (lf 663565) (lf 864791188308672564) (lf 663565) (lf 663565)) (node (lf 16040943791) (lf 945864779774967878) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293049477) (lf 119859854393360) (lf 134153975529546) (lf 95118293049477)) (node (lf 63225878470707) (lf 8043537106642709839900) (lf 63225878470707) (lf 63225878470707)) (node (lf 7852433429) (lf 9150548930943806783542) (lf 7852433429) (lf 7852433429)) (node (lf 8121147447) (lf 93467883945996) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 819750800632234030) (lf 8707773033276978577468) (lf 12282159251)) (node (lf 136902151184567) (lf 7084324435803647606824) (lf 136902151184567) (lf 136902151184567)) (node (lf 778327) (lf 981901275321548884) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 6272631656766815633428) (lf 2105595) (lf 2105595))) (node (node (lf 2214830097) (lf 927847087293972544) (lf 2214830097) (lf 2214830097)) (node (lf 516151) (lf 954857684640104492) (lf 516151) (lf 516151)) (node (lf 66527500754985) (lf 105014367027236) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457327) (lf 9003056024455457079316) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3539313) (lf 103365502009386) (lf 1089541)) (node (lf 8633913991695816810658) (lf 105557411659792) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 113813078204559) (lf 105557948629044) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419347153) (lf 1098989372571549770) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13892968591) (lf 878304192388087836) (lf 129757136912476) (lf 13892968591)) (node (lf 64325524299827) (lf 774704906136551452) (lf 64325524299827) (lf 64325524299827)) (node (lf 118211661586583) (lf 1116994970491748410) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528305946681) (lf 134149814779916) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6107389979) (lf 100066497314868) (lf 8707908146763358076998) (lf 6107389979)) (node (lf 103916399648939) (lf 954855485616848936) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 9396019212) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 6567806583544469602324) (lf 8658034753) (lf 8658034753))) (node (node (lf 88255274378863047984037892) (lf 119857706909768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 7822284272944942678060) (lf 1630403) (lf 1630403)) (node (lf 132506789388457) (lf 945860936517435434) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359035) (lf 103365099356196) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1237127) (lf 3416479) (lf 127555295051826) (lf 1237127)) (node (lf 103915460059301) (lf 954868679756480528) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843385361) (lf 981897974504865844) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846332147) (lf 134153237332056) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403094675) (lf 107212853706780) (lf 7453376416366379712562) (lf 10403094675)) (node (lf 1499191) (lf 819740898920677404) (lf 1499191) (lf 1499191)) (node (lf 1549304248486494280) (lf 1080969472007602240) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 1153058410315284664) (lf 846753701665669132) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85837127663781805736280084) (lf 131954482479156) (lf 9003056057440805912656) (lf 85837127663781805736280084)) (node (lf 35738222026805) (lf 7822284270745919422504) (lf 35738222026805) (lf 35738222026805)) (node (lf 893029) (lf 1062926485121916940) (lf 893029) (lf 893029)) (node (lf 3457297) (lf 7674647256766074994708) (lf 3457297) (lf 3457297))) (node (node (lf 88859811120682653817520134) (lf 981901277938794580) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035941177349128326) (lf 8855401020266358947884) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726091) (lf 14093639762) (lf 15906726091) (lf 15906726091)) (node (lf 3260741) (lf 8560090981101837107236) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11476770955) (lf 10939170832) (lf 115461338054716) (lf 11476770955)) (node (lf 61026049810471) (lf 963886874261880848) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206032956583854226) (lf 136347764326452) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434676557187077582389300) (lf 9002677717688710758412) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10182981059645083369476) (lf 864785697394393132) (lf 909828285704781880) (lf 10182981059645083369476)) (node (lf 9076653869361651925142) (lf 1080949679992668188) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020317460381850) (lf 119855089664072) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 70926889558109) (lf 936825694213242892) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 990895282651873420) (lf 100066497888310) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 33538661785629) (lf 8855419032465845207080) (lf 33538661785629) (lf 33538661785629)) (node (lf 7047274535) (lf 105013293285396) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 8560181044298291658772) (lf 3490079) (lf 3490079))) (node (node (lf 57728185999399) (lf 131952335093872) (lf 57728185999399) (lf 57728185999399)) (node (lf 129207314800843) (lf 7822257252446690033710) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080994218402152620) (lf 1044940128856637490) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3457359) (lf 7748542328248197529636) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 127554489745446) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 94561490010128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124504285802479628) (lf 963870381587218484) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 8855513644349823500462) (lf 1044943978019749958) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 94568470126730) (lf 136352529055760) (lf 127557308317776) (lf 94568470126730)) (node (lf 133603213598867) (lf 6420241642551826022428) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206549) (lf 7822284280641524072506) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130775) (lf 8560054939110678544396) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 95668450951214) (lf 990895278289256508) (lf 14429905047)) (node (lf 12953526441) (lf 9150359772062875484200) (lf 12953526441) (lf 12953526441)) (node (lf 2097372) (lf 9150666042126304673878) (lf 2097372) (lf 2097372)) (node (lf 2056439) (lf 6936714443421567451156) (lf 2056439) (lf 2056439))) (node (node (lf 303139) (lf 981890282822516800) (lf 303139) (lf 303139)) (node (lf 1564855) (lf 1116987273641361452) (lf 1564855) (lf 1564855)) (node (lf 66528037642281) (lf 1044925280483532836) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195187) (lf 747687704002871332) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2483200005) (lf 3309941) (lf 134151828045866) (lf 2483200005)) (node (lf 1417261) (lf 117653515960336) (lf 1417261) (lf 1417261)) (node (lf 1071971074416623758) (lf 981890277923356724) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1085498367919587536) (lf 1062963868517261392) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10035389081661512728588) (lf 107212853280796) (lf 134156257230956) (lf 10035389081661512728588)) (node (lf 33538930286629) (lf 819740897712701468) (lf 33538930286629) (lf 33538930286629)) (node (lf 118211594469526) (lf 981890277923422272) (lf 118211594469526) (lf 118211594469526)) (node (lf 113643491687329514818043960) (lf 7748434228663000907788) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14698127515) (lf 105564055535668) (lf 9002956974950468698186) (lf 14698127515)) (node (lf 138001394393259) (lf 1116985074618105896) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990891) (lf 860290892316508172) (lf 1990891) (lf 1990891)) (node (lf 17249018049) (lf 103364025614356) (lf 17249018049) (lf 17249018049))) (node (node (lf 125905692598437) (lf 10939760712) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459221260487163908) (lf 927836086473392172) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 9150666052579048063144) (lf 12819251250) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3506491) (lf 115459727441956) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355835527) (lf 3359103) (lf 108863999754296) (lf 13355835527)) (node (lf 130303739125901) (lf 113254932742160) (lf 130303739125901) (lf 130303739125901)) (node (lf 50033618231379) (lf 963886874261880884) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 1062977062656868447) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 864783498371137576) (lf 9002947954557074407474) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 837755297430192156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 1080977167783411784) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 7674737324360576057356) (lf 2056315) (lf 2056315))) (node (node (lf 86322065875085) (lf 13087244340) (lf 1062964968028831826) (lf 86322065875085)) (node (lf 33539064504365) (lf 927833887450136616) (lf 33539064504365) (lf 33539064504365)) (node (lf 827429) (lf 860280997248581652) (lf 827429) (lf 827429)) (node (lf 3195157) (lf 8707664924895688933396) (lf 3195157) (lf 3195157))) (node (node (lf 127005338443943) (lf 116559172304980) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973286983) (lf 1080958476891324460) (lf 5973286983) (lf 5973286983)) (node (lf 16846250187) (lf 15570821224) (lf 16846250187) (lf 16846250187)) (node (lf 3211591) (lf 7674674287159932289060) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11476885643) (lf 102265520603152) (lf 129754989428796) (lf 11476885643)) (node (lf 131403384971431) (lf 1117010363385823248) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972369429) (lf 8855301946572114755638) (lf 48933972369429) (lf 48933972369429)) (node (lf 112434676557187076642734132) (lf 6789140486433576091660) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14295408787) (lf 927836092177694764) (lf 9002947957855609290808) (lf 14295408787)) (node (lf 35737953558581) (lf 9150512887853136592924) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241869853) (lf 7896161339924160348238) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658419772) (lf 945832893468000268) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 221207) (lf 107214866546746) (lf 221207) (lf 221207)) (node (lf 106115557187757) (lf 1080956277868068904) (lf 106115557187757) (lf 106115557187757)) (node (lf 16040927463) (lf 1044940126843371540) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 8117477200926966628372) (lf 3260709) (lf 3260709))) (node (node (lf 101716168335525) (lf 756690501989793808) (lf 101716168335525) (lf 101716168335525)) (node (lf 981897982089117834) (lf 927837185985019950) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131957302001836) (lf 860290895269298232) (lf 131957302001836) (lf 131957302001836)) (node (lf 3277139) (lf 9002947946860493013028) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 9002812839971183280166) (lf 1335431)) (node (lf 129204361732267) (lf 954857684640038928) (lf 129204361732267) (lf 129204361732267)) (node (lf 100949364644900102929465358) (lf 102259413696564) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323242088) (lf 1098987173548294214) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140973579) (lf 774708756574732316) (lf 127557442535506) (lf 1140973579)) (node (lf 1089973376418857106) (lf 7084324429206577840156) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134155184283796) (lf 954865381221662778) (lf 134155184283796) (lf 134155184283796)) (node (lf 16577781975) (lf 103363488743436) (lf 16577781975) (lf 16577781975))) (node (node (lf 1515669) (lf 963865988708352046) (lf 7674755370644922777670) (lf 1515669)) (node (lf 1116998273120780456) (lf 783718698971414568) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942181) (lf 860268902083624972) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 738671708655091732) (lf 2023615) (lf 2023615))) (node (node (lf 1351843) (lf 1116998271643877440) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705601592) (lf 819749695013699628) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 108807456308923179341512744) (lf 91265841168422) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424565) (lf 6936741473815424745508) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1220741) (lf 3408249) (lf 8707800044979138199594) (lf 1220741)) (node (lf 33538124898317) (lf 8321925136) (lf 33538124898317) (lf 33538124898317)) (node (lf 7583965263) (lf 113254932742196) (lf 7583965263) (lf 7583965263)) (node (lf 1990771) (lf 1044950569250971730) (lf 1990771) (lf 1990771))) (node (node (lf 1225023081257508876) (lf 963877533110681628) (lf 7674674294856513683506) (lf 1225023081257508876)) (node (lf 64325255864357) (lf 927827290380206108) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106603593) (lf 7896161332227578953792) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775554745) (lf 7453313345080875483148) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698111115) (lf 113262784528436) (lf 1098989367538155594) (lf 14698111115)) (node (lf 138001260109979) (lf 7822239234749645635624) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990819) (lf 945860934504169484) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 9932832788) (lf 3162371) (lf 3162371))) (node (node (lf 1026913085091496068) (lf 963883583041880142) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12027664488512367419398) (lf 1080958476085690412) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1117024664621449384) (lf 13289119814) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3408193) (lf 129753378816036) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1384583) (lf 3539327) (lf 12348751928) (lf 1384583)) (node (lf 130304812884109) (lf 131948912115728) (lf 130304812884109) (lf 130304812884109)) (node (lf 12470512453668838203410) (lf 116556554731572) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 9224480056519836713138) (lf 6124985642184786214924) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 1116985077504344104) (lf 7305757431078695960632) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 864776895194464284) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 981901273039798344) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315739) (lf 8707754992490189996044) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730843) (lf 100066497462326) (lf 1062970465587003480) (lf 121508719730843)) (node (lf 68723570860077) (lf 1080956277062434856) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443613413) (lf 860288693830090772) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 8707691946493453205524) (lf 3375389) (lf 3375389))) (node (node (lf 6715398561535624495238) (lf 1080981571400237142) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5973352521) (lf 95662343880750) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 16376127604) (lf 1941613) (lf 1941613)) (node (lf 3424585) (lf 846766895805202468) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1155085) (lf 10939334672) (lf 127556637229126) (lf 1155085)) (node (lf 1071961176664260774) (lf 119855089664016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158293) (lf 963870381587365942) (lf 64327135158293) (lf 64327135158293)) (node (lf 136355885498596) (lf 7674584201973245181964) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 954848892909928580) (lf 981879287706239020) (lf 8707854095871248138296) (lf 954848892909928580)) (node (lf 66524816023607) (lf 9150539909450900865052) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556701) (lf 8043744299713359953998) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792886373586534460) (lf 1044912086343942156) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 778263) (lf 981891933633462330) (lf 778263) (lf 778263)) (node (lf 864795044787617948) (lf 7895990184446622285868) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16040911047) (lf 1098983322371915796) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 8707809040083765051412) (lf 3211559) (lf 3211559))) (node (node (lf 15637749927) (lf 85766739034128) (lf 15637749927) (lf 15637749927)) (node (lf 663627) (lf 1116988373153153070) (lf 663627) (lf 663627)) (node (lf 7449927759) (lf 1044940129259290680) (lf 7449927759) (lf 7449927759)) (node (lf 3178841) (lf 8707854084876131860516) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1597579) (lf 3441009) (lf 9002857875967457067046) (lf 1597579)) (node (lf 102816082649227) (lf 95661001654288) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912858300559) (lf 981886979388424244) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132188991568) (lf 1044946177043005514) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 11745222795) (lf 107212853116956) (lf 15570108504) (lf 11745222795)) (node (lf 31339638579221) (lf 7895981168451274506268) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106488855) (lf 8855392020763685584954) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 9395961868) (lf 2039929) (lf 2039929))) (node (node (lf 3959660571) (lf 1080959579020197934) (lf 8560226107782356140102) (lf 3959660571)) (node (lf 94902964506261946789871642) (lf 837761893560385576) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925349) (lf 747674510333100044) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 91269397528596) (lf 8658067577) (lf 8658067577))) (node (node (lf 1351717) (lf 113262784528456) (lf 1351717) (lf 1351717)) (node (lf 141300197728441) (lf 837764093523214380) (lf 141300197728441) (lf 141300197728441)) (node (lf 136905372803303) (lf 11409285162) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473719) (lf 8707628904894762926116) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 108863597101106) (lf 11074183301)) (node (lf 59927477723173) (lf 954865381221548048) (lf 59927477723173) (lf 59927477723173)) (node (lf 62127843434513) (lf 136347495497780) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255332403) (lf 127556167467096) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570207763) (lf 1080971123422527516) (lf 7305757427780161077298) (lf 5570207763)) (node (lf 64325524299797) (lf 1080949679992504348) (lf 64325524299797) (lf 64325524299797)) (node (lf 12691900403601495457864) (lf 8855401031261475225664) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905641238713) (lf 8707691942095406694412) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537319477269) (lf 117660831105076) (lf 1044949469739286608) (lf 33537319477269)) (node (lf 9224227824150620029082) (lf 837761894499958824) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852597349) (lf 990896930777956364) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 134150351650836) (lf 3293443) (lf 3293443))) (node (node (lf 30239321546759) (lf 1117005970372755534) (lf 30239321546759) (lf 30239321546759)) (node (lf 127008023109831) (lf 7896161321232462676012) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 13959299135) (lf 7315742763) (lf 7315742763)) (node (lf 3522881) (lf 7305712384087305895972) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2885787659) (lf 94568939094032) (lf 134152767569976) (lf 2885787659)) (node (lf 1062952877763674252) (lf 981897974504865808) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 118211795902611) (lf 1117012562409111604) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867061) (lf 7453151215494289850380) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801187861) (lf 94568939159596) (lf 9002857885863061717048) (lf 46732801187861)) (node (lf 135801968418983) (lf 864776898684125212) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126020867820241098) (lf 981902372551442504) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16846119099) (lf 909804096448970764) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730829) (lf 981891933365026870) (lf 8707908158857985982556) (lf 121508719730829)) (node (lf 68723839311925) (lf 9150539916047970631720) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892455) (lf 909808494965243924) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 846758099712180244) (lf 3522845) (lf 3522845))) (node (node (lf 8486322024707295297670) (lf 1080983770423492698) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101532535098593321030) (lf 1080959575597154350) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 8389500973) (lf 909832140035276850) (lf 8389500973) (lf 8389500973)) (node (lf 3490125) (lf 7748524313849688014884) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1946296333) (lf 116559171977232) (lf 13556711498) (lf 1946296333)) (node (lf 1466419) (lf 6715371533333206204444) (lf 1466419) (lf 1466419)) (node (lf 5973385237) (lf 100063880216630) (lf 5973385237) (lf 5973385237)) (node (lf 136355885383892) (lf 8560027917512914272268) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 1237139) (lf 94568939749420) (lf 8560181066288524214332) (lf 1237139)) (node (lf 66524279119913) (lf 1116978477817331740) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733455517) (lf 8855401042256591503444) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007727) (lf 8707854071681992327180) (lf 1007727) (lf 1007727))) (node (node (lf 1564827) (lf 102265521143866) (lf 1564827) (lf 1564827)) (node (lf 103916332482716) (lf 837764092583641132) (lf 103916332482716) (lf 103916332482716)) (node (lf 15503777959) (lf 860288694903832612) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 1062930883168370708) (lf 3326251) (lf 3326251))) (node (node (lf 15637881001) (lf 774711497837576208) (lf 15637881001) (lf 15637881001)) (node (lf 6241738765) (lf 8855392014166615818286) (lf 6241738765) (lf 6241738765)) (node (lf 16175194343) (lf 945859282216828988) (lf 16175194343) (lf 16175194343)) (node (lf 3359067) (lf 93469628776486) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p31481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x468e0ce91a2a3a30e148e85189832e46228f2c3a923c946361c8918c84ef0e4413b427d872209f20d8c197036106ce0cb81b2844b066c1124229833608a2113c19b044d0fd61d483f487df0ea41f743ed87520fb233fc19d0cfd0b961c782e485d30e3c17442eb871e0baa230c3ab08c10d0e1c68342867b0e3419e433b871a0cea0eec19903b907660cc81d883bf06640ef422b833608aa148c19d05210a560ce829488d30eac23444638756118a0ebc19903ad0f261d383c885c70e3c17142e7871e0b9a59dc38d16750a660ce8298852706741494297833a0a5a116c19b04590f2e1d383ca878f0e9c1e343c3874e0f0a1e2c3a707890fc61d483f087e70ea41f944678756119a1d0c38b074145ae1d4916aa4c70e9c931525f861a497a19fc559067d48ae0cd922aa4f7156c0db51cb833a472a8d5c38f235546160cc9184a4f3154c33b5277809a076a93ac15d019603da3b1c76302f149ce01883ae8ea720243a980e6a4e314a433b477b90761dea925c10524951e7641d879ca2df45bc144526f8c0618b2936c213067549ae0968160a4d319ac1d787c9105d499e05e9252a4cb484441742738e3609cc0c2526380aa15fc1e552618146027c01240938022148c049525f871e1a4408182e6a2e304d48b84f7588fa11cc2438f7488cb0eac232525d823e051a3afc7c10ebd496e09386d5089e133292cc5750b65495e2ff85fd0a7149561c7810305c520e641d88389dcb0fec2068ee4a4a700c40739251a4160eba232c65508c9493e1d58494a49b04ac0428160a49731c491f92498d2e12ca84dcf3f08ea426a232c0d508c9491e1d485d30a710cfe01e82550125083e1c6833e80bf16fc02f851b041e20443bfc7b30efd49160bd8164a487032c2335241a47a48fe02481dca47b15f42bc871aa477084c19e4289832a0a2291cc2431cd548de1d580cb08c948d61d58464a467040c1745231833215d40ec522f813209aa1a0c38d068148b60968166a457174c039822aa4531c7c32f86f084f70e4413d41b9832e156c0dc52278a821662912c2772447182c3038538a4431cc4289521f8e6a0e9290ecc6318be47f46334ee19dc248741fd8efea43b0fe4770cee308123b8290dc70f0e0e1b2a90cc105096108460c980610421485e0cb8251241d1f2640487c8a42b156c33b5213817e00bc1608477232a467a908c8090ea5483e01e81b8a41b155c33b520b8f961d563d98754a413149c29486e0a40f147c29086e098e315fc638520581be051a901c38b0e6a0e82900c735074547fe2fa8389013209a28fec7210da2176427686f30c3647ee4228847103947e62fa85db0c3547de3918398a3eb18f424080bd01ce0a248f9c78d0e9947c639a8512a3df1ae4360871a8f1b20fc3c641b7832e00fc0db51ed81aa11a2167c387059d47ae2aa8092a3d30e9c02780a70795479e1698c708f0b01a41f7475990a21e120dac8470eb1024e0cb81b4811f023c005809283b706640ed51e580d20fc2638c19918e1478e848912b87f641f276dcedb07fa0fec7754edba256103476d51e187160e928efc1710165477609084cea3b717d430e51d98bea06f413551d780d20fca8eac5510b8e17a28e9c387037a17d4135817505a1474636a81270645473e1c686dd0bfa1c6a8e6c5010a1d472e32a80d50529472632285390d1a19ea8e3c2ad090e02f407451c58a8606a21ddc56d00820eea8e1c6030c61470615e823f03551b3601a808a8d931b3438486c8a37f1ce43e151bd8a4614741e351bb88d6039a8dcc18f005609040d54751831e0af411881aa8e7b1f1c39e875101c546de0ac8088a36b0cb40c251b382a602228d8c6eb0cd946be0ad91ad8076022a8d5c69b021e0b9a8d3c065234d46a605f80e6a34f018c8d2c1110309468e32986df052d468623b80bf01d1467e2a682c10355467634d810f0961466e31d80bf08ad46663b7919790321d428cac76f0e7a1d44073519382f220044238762a3231ad435d871aa31f1804318518d8c0609ea8c5c6b10f32214441a51898aaa06ca8c3c0670111460e1d49182a30b15d40fa82d900a2077231ac113030918be317870b0c69460e2e9807307e1031606380c5030945be3c6883f105509e61c882788fb3183421847d5833a45ba3bcc77910121f523e6c83f0fb11ce639c87cca303065c0db477d907e1df2409c10503091fbe39e87ee8e771cec40946658b32146433247cf8e761f3a3bbc8410eed09d61c882748eeb20fc3ba517f832e06e23a3c5670b3117be41187468213042408680248bd717bc28f85ea820f042c0838024a2fb040407f802487470e2c1d1517b813202d28bcc5df0102103a638c05503b92cee1b883a287370e0c1cd467f81920a5233cc67f0a4219e2599cb3305fa0bbc17d8b3a96672ccc63882f116952cce17982ff166545de7438241205945d67358fb704763e4a8b9c2411d4d45be064864b052945ae095812f07e543a61fe840d21d1069e0c781a6a2cf45ac8b791669d573aac73882ab1d9545be8b78fdb053a43128b8c70d0e0e08641a0516ba2d60acc14d82af1f9545a68b482b3055e3ee28b7c2a1056e3ef28b6cfa7055640f28b3d16722d745ac15382bd1f7545ae7ea82a3217945a67d282bd20bd459e7e690b10556437a8b2c04d00a206128b1c03b01ed458611c823f1f25) (ReplayFast.packedGroup 6 0x318c1a28c670e4217649838c3303164ae43de87b70f761d2440c88210c361bfc37984e909e613b462a8c5f025e4a8c03b80b6a60f318c63385d90fbe1cd41ba8b8f0bd60204752930582be143a981c73525c5187e04a81710c3d181e13a827b0c0e08aa980c17125d94bfe0d492fd8ee61f2a97dc7590e854be636a83e3099d4bde08382e8a5eb027420c5239a5761ef43ae818900fe48e2979c6df09cd047608e8146a5df178c29c52e787664b6e34480fd09454ab608182e6a50b17cc95647df8fbe4a1496d83a507014b6e94287311582319c96d87df068a252c4a492e718660dec3918189146a01fc97792f181324bb2977cbe10c064ba40c0817d042609dc0e792ef0bc2178c29c86d904e6193c1a152ef8c0609dc0fb926ea5db0e6c95880b2851f1b64098828f06854b9e3ef83a587160c3c1d25285a5b6319c560834518c61c842ec92850e161cd4619838106f64bac5f0821304f2029c62585f325cd4bae2fa92e6a5d3084c13c5285a50a318a972c08f1d494a1663385d90e422b0427c92db068a4b9461992bb25ce1edc37f9284a5cf4aec953861aa583176439084f902421b441f186f32582133a972c7df25c70c3c8f052e18ffe1d5a3b1c1b50ec54b7e37992dd8ebe213296dca3525b3110c61f4e8b84823a2a96bc14925ab4a2c05952cf824e133a95ac04903b5477e8ef8148a47348e40a447df8fbe1cc463392b50a254af62ba81daa56b4b3c3ef8345089228d4625809b257a30cc391818b25694b4e958839aa57b4b3c3ef8a35187e1124625809b257a2b04398837506e22e3c61185df01021b4c05887451032143c1a284e902be057428086f51d3e39642408c54a57b0d1427c818700fe02bc3a285ef036a1f743dd81490236048408f8c5f18461b7c95e8b8f06de30cc968c72307354af695e9178a59f10cc91087dea59b10cc8f852cb8ab206ca964c12f09c94b1e2f98416a58b15fc1e452c3824213c4597c6d1099d1f7e3ef871d18c62cbc1a2873518ce30cc2ec8a35031611141cd87bb104218642c88c3ea5831ecc42552bf888a28d295bc5f318954a8e0798162a5374a6c30d521d8da6213c2fa820510361d643d392a304d1187e192820304f1186630f86fd0c311f7e61f8b2f18c611042c88c670bb21c8430f88250fbe207440c88270f7e4afc5608345258217ac91c86f30dfe4adc90e52c18e420d141b98c230da648e437952bf98c6319c2ec872108820d1427c86f30d9e1bfc369921d184604e495d8c3306de2e3c041840f257b0eb41f08c5509f6139295dc18925731ca41cd52b789fa429a95ac39b256702d4958c7490f794abe0818118a55b026c20b52ab90421872954c4071d414a9e3df8826a54b00e494052a382e20c92950c035253f496c02d529d84f21834625474b8e96201a94dd24101694a663f08742a52f180c13c52958c1a09e2949c5fb04d54a46025805aa1373dd484d528f816a490430e528d829202dc945c5ef0eb54a263f787c6a50f1b4426651fba3f61bca942c8190de5487e1c5921e8ecb1f243b2477f8efe1d9a941c03f250315548c0527f81de046293ed05d081a3a52936c12f18bd496e02280470309001e0038764a49702cc30d92418e96209a91dc54b24d118ae300862aa47313a428752338da220a2917c09b016906c601c81b0a44b152c7dc5213813e09d28fcc60304ed47de06a8655052d47d601c9180a3bb002400a80f6a38f206437b51c58de215143794273872209ca02fc19300bd46de01d91b68ccb14fc332519f8332492a42bc38f246521561c8922490a706649204851832a47d2427c72123f1211e1c6926c908b141492d4841847e48e241fc389245d20ee1c8923a90670e0c8fb482d831e484a414c50523b90e9639883a4904700bc8cf47518a9a1d42405c18f2389202601891c6900b00d402d439d87060e72134c38904d11f060c5917a85a30e1c16841c78322071a0e4c191039109ae1c4826a86430e1419041a9831e06a20d2c18f034906ae0c781aa85170654145439987060e621cbc383072d0e561c18394899f141426744178a12105a265c50509951d063e087408f7f1f043df47b18f821ec23d1c7c10f451e2e3e0878a8e971f043a54179901605e23aec80b0eb91f7e40587de8fd3202c3f447b3901620123a4c80b0e911dce3d987728f271ecc3c940079012001a3fec8090ff9010e41180429043208c41047e790461f9a3c3c8230f0d1e5e41d87968feb20ec3fa47d790761f5a40cc8471089200642388008fbb211c3ee47a9908e1ea23c0c8470f011da642887688e7f214439f47ff90a21ffa3f0c8510fc11e9e42887a68f3321443cc4811903220b23fdc8190ff51e9640c87a48fb720cc3ed47f990821fe228dc83f0a351cde41f87368fd720fc3f5470590ae1c12407c8530e09203642a87048ed3213c38246439052190a28dc80d0a351d9e408851a8ecb203c28d41798ece05e23b0c76502f11d063b481788e7f1d840bc40438e82010a003c73f000d1cde39b8006a383063c2a291c0863f0e1418f4323870a0c8a192c3850649133628284cc8943141c25044a38a0e128a20ac509082910662848418a47f066491f52478336491a921c3ab2485479e2bf91e6a41f065c90742118b8208423c2c3a90f0947b632a91eca3af0ea48eb51b98a9246e28dec04b2379)) (q (ReplayFast.packedGroup 6 0x171c2f2478b8f161c129f4c38d07224fa2989c38d07224c4a3a9c63d017a1d4c17c93ff81ce4ff6932866aa7f7192c14953f98ab2095490753f7869630929fac06901154fce9ee81a8a7e3154c33d53ef82b6458a9f6c6490cf94fae5598ab1069a2b0a9f4c06704494f9e073919910154f9601793e0a7c71c3438b86caa44f0f442b2922688ab19040618454a7c346540d453df83564f7633588110edd1e4609e837a8ea70a243a98790a7b70e341c78293052214840069180a7a74f4c18b53d98c7a19aa9ebcb2705ea30aa9eac64924854f4e38687170d854f4601c855b23014f3e1c78391279b01240eb53cb8bea186a9e4c44924414f1e1af8832a78b0e143698768a7874f0c613834d182d4f0e1a9835f19194f0639492ed83164bb297ed2fd034d4efe0cd819904ed4ef639585ab0c594cc63299330a7771b4c3795329804a498499453b980fe061c0a453b7820a143c38484b2a76b17d4223861ca66b027499a53b38e121c5431653b187b6489a9d7c1390dbe138a9d6c72d0d8d4eae28093a98e5a143a9d3d2b107394e9608f86d306454e8e34c82eaa7431cb49cfc44b0a254e761ba83a285a31a2407e82d0a72f0c449cb539b89f24b7a407c7a9101d4e662a783aea72f1cbc8f052df86b24b7a9cacfb703d242aa9c9c10909654e4675182411f694e3e74a82411f494e367d890a104823a7a25ac10f09694e2e34286aca71304a40b053879dc20ff42069138a70b034c0678184a26b44d41fe8ef8a70717742ec8bd0a70317648ad537f8e461b44276930ea6fb0e340968184a6f704b41a05379839609f29bbc60d014e10ba9bac2331af14dce7d38e970466409a9a5c0fd26954dc69aa9166a6df019c9b6c5c9045147fe1778a3ca3bf062c8ff87290eb21ed41ce5179830e1c8403f931e8b6f1da48bc45b58b6a14742db40f5830e1d243ae91de81df03bc07a80248ec31d84059536b806a02229b4c45b09614d669ac813305214d9e034894aa6cb09342f5536388964d36306934ca6b3472c9ac8292a6c31cd4287535f8ba208aa9aec6d10de54d6e99d8146a6b3194c27153578e1e468c17351d1850247429aac0c905214d4e08784b2a6a3498413d44e187560ea4270534f850240f29a6c0a704f54d2e34482cea4ff015c02c917d24fe00929a4c721030e176c03e924aa60f4c1c3f253478da61b446525343a5ba052299dc75d0f5d4b7e08f86d325be0522999c03b01114ca610a8278a6431ecc3d7531b839609dc13a871503020ba298cc45b23394b661b7931aa52b084c08ec0a72529036e06d811c946b1cec3e24167946a4b640b3522d8dba086c1a04c67871a4cca631c03724b6009262fd113090e3d7a62ac57b0791312e28f852f0cf506ce2ad81b2986700e42ac917e98471ecc2674be187362e3e0a487df8eba1ef23c2c09b0165059e0b38785171e4d0c61987df20ca0d8c6334ac180ce252e01a808c92934bf41d74847a12208fc7d64785a68628d45608c3302ce1f7c4a5894920ca48b40438c67069a308c62a8be1108e4c6427e80a718be312c3c283e320f931560b38c670e4601dc994931f18c61cc4288815b0a023cd462a8679090e424a98fc5d9264148b661981670fbe41944a5894918ce1c8c1a68c23025a4cec9168be10a0219e484986eb2442059c84887df18c617d430d881b0eb247fc10182590682156436e85e495832b049a18c3302ce1f7c98f9064a6374c6c1d153458e224ba29a1c7df24014d061019317823e4c5a99fc1290256009299ec10509654c5e1ac93168ec317bc3b052b790021f8a8bcc81b0c3541ae2c8928e82cf28d4994906b02ce2e3c95b87310892312c040809b01661d143ee91790a1d4c2e3918363261945e627484fd18be319c1f19178a56f059c6318b8f0fbe48046198c670bd617741b1906e987f1c8c1a692ec908f04b4423931902ca0324930416782ce30fc398906b2616143a94ecea107f23a6a94dc3e324db1f8420b4167a0d628d43ef92011866318c994929b02ce319c39493290fbe49b42ec92b72632308c1a692ed20de026c127929ca56f025405392b7249549b63ef894b12923a5c99d926c82cf28d4994929b18c61f7c9008c3320d6252c4a480772676308c63387290fbe1764369834d261e13a42768166a67704b44238213263205840648259007e498299cc6930e354cde1f193358bf6105a999c6d9041e4cc6327871a84d317ec134532f807e45fa996c59926571cec3b65319825a4c62994c7df03164804619529b97c24a6c633532788160ff484053258ba208b294dcc630fbe480461987290bea28d404c85d925354c8e36e8340a4db0d346114167a4da059a990c0990bea492a835cac1146a41ac6318449189628d404d87df240230cc560807f030e02cc2f787bb18ce4b461b292d0a0d701fc990906b09f2319a990c7df24024c7c6195239a53202ca835c7df240230cc394818725da41ac0b8850b24714c7e1b28c668faf1ccc1d143df8fae0f7a98ec09901654c6e10987070e160d040be92e8a633084c974871106814c5e3698324a62b1cc428853138b92089a988c723261f0e6c37992a390321eda3efd2a30e621f7c287530d8316020497647df987e1f7c985c501075a3152984c0f101da009295fc1cb05d206048c652a398c64afc95153078fea128a951ca350fbe) (ReplayFast.packedGroup 6 0x36ca723c5570cf9389e0ca8191071a0e3c1c88c0d18362f6c1439266827f35e4333817f027e34a468b81610066153c1518d4503561dac3b98e2697db0c6c69080bd071e0e441c58359069631cc5f68287038b06540c8838d07220712713c0bd1b4a389c7238e5106361d9c6904e51832a06441c6839117a6070c39b805d1b291d9e0ca8191071a0e441c5828706962f540e2c1c503861d9c39b85b900ba08b2723cab91a7711fc69d4e27871a0e2c5bf8b8106962a426a2c22f046208fc69093131a8904fe6bc8667027d0c0e16483029c27155c6a7c5c70bd90b2e0d5822f04624fa46ce413f871a04fc6a78d550546306c18d82ca9a9f153c019838d07160aec60d8c2b06920d2c0d58771242203aa09fc13f1aaa11fc6f1413f827e0b2c243847f1a9d37d61a68b809b53155c9f64d4f9b52384c28f852f0cfa391a165cd4f284a39446ae83fb1ae504fe151854f006608c40d587712422354418d838d071e30140ca82cb059202f46d8847f090e0e341c78c05032a0e445e981bd163e0e2c60a831501c2059c09f87270d5a0e7441ec7bf10791e4e3c987669b8b1c9c1ce4da78eaa039a6d2c38d071e0e2c6028c0706962aba6c9c25706f130fe0c58c3e8ccf37d46bc94171bae0e341c782930a42199c90b8d248ccf5084713838f071a0a4c29783910522006c1168dc51aa218dc05c8d932806199c6d38e531b49199e15c85bf0cce1bac6d94667832a06441c7839107162f8c61a8c13038a0bdc28d882b0ccd3716a108d51071a0e3c14882930a4202e49ed8e271b26500c8d89217234237128d8c1f91a55468672981f91bdd394e2438031071a0e2c15f86eb2362309461a882f0696507a713cdd327f234926c9c54b1bea0e341c7854727f6364c6a493f91ca537d62a794211c4e34946a88dcf1bea1a7c8ea94030582121c0198195032246841179429104546860478dc5027a18ec9fe91a09beb500c6fa8475090e505c71d4df5806650bc8eb8df5058206a43b8921127c204f4075542d802602329f0c38d071e489c1484df5a3ae00cc6fa93e1071a0e3c15a942ca3af475c0ca542f871e0e2c0ff83169beb02e46fa542da7f637ea6c4c5511b1147561c6838f23a950a66e28477017e46528d8c4770c7646c2a10c38d071e4d52933c1c5041a146a8ebc1e31b61384e1c683911c2538c62ec924a9c4f0e341c793551aa200cc0ca81e52806475c405877124221f247138487075e0f6c8d48e309c4f0e341c78e2727f63522713c033032a079440587712422389c933838d071e0e44033822d0a5e0a4a933d403071a0e3c6d38dad017e11d432580e9053204f4913c00d0036022a713c033032a07944059403071a0e3c71393fb1c75389e0ca8567071a0e3c05f8475052618dc3258e26a3af0e341c782c123ab0a4c3258dd69c4f06540c8876b0fd6146c22b85bf0b82132472991d71c4d39461c683910b92384a70bc5650b2d36de32492349b2b0e341c88dcc832b36546db81949bef18948ea4df5817e0e341c794030532192c71d4df182b6022a6eec2b70351373613182590b9208b26dbc38f072207dc9184d898c4a16b20cacd951b1206523bfc5c10efe08426c6c5270bd936260f893ce832b06542a0854f1b1906560ca8d949b0f149c2f24d7f8aae19d429785e49a37171c8f2467b8aae19d20cac1950e1a1c5c33d8d1b285a1b2a68dcd1b02ce3634a168d7f0d52361a33dc1951a3619ec6c44da1890e499a6c4d42d0e1a1c5c3628df502cd360635281668cf7065468d8e511b9e36dc6e683d10066155c1c7839103521dc43b687c90e760ebc913846b0d3e19ec29494209afb17946a5c52f0ced346e70b8da11afa346ca168d7e9a370e341c5829f0536352c6c0837b02ba05646c4840b1a353686728838d071e0e441c5803328523684151829d1b9a3774a178379045e069c3b6873b009250b40ef8df71be214a4913869f241950be6f7942d83e64f3a6eecdfb03e650aa6d0ce171ca237b46ee8de71b9a3684019942d034d36861c6838b045e4c4c6d0823106f2376aa16c3d10ee21db43e4873b075e489c235869f0cf150ae1c7838b27a550a670b82ab1b5d509e0af808a9c8725240d44195832a36bc70bc38d071e0e4414982910a5200540ef4ddd871a0e3c6ee93fb1c2d06560ca8dce9c27019c1164da382be096a0cacd791ca200cc0ca8e13279e07cc0f08df9053a202c3b6873b244e1aa4721419587f636eca1281950b7e36720cac3fb1b7606543208da29b9b07849e74da3871e0e4402481df0a4e3714204840d1b9a50246924195806650a40ca838d0ece1dcc9e781e11016069c14e822f046a509c91581f31b4550a61c783910abe5082a13c713071a1c641c78391045e509c29385d503be004c1125427871a0e441178235044e3672a12c38d0722508e2e980730459508602481dea83f4844074541d83de06daa0dc7370ed606a2a0cc52707e1505e1c6838f27f5504629f82ad282150563f787d2a65b150c996880aa827142404e8178a7cf02f415493e6a82318f4a024e51871e0e4471fc57f00aa077a6facdf51ca2391c3528e3e9ca31aa43538e509beb37d46fb86a31bf5475e2e391d6a81f004c04547df8fbe051aa06c9490355502e2b283b4a81313448eb540780960f22a02c6a3090219aaa01c38d071e035432a8298a803))) (q (q (ReplayFast.packedGroup 6 0x74639991e08217042c0e84da78206369a9d2c35927494b460c492d09047063c41151d385f21a1c8e951eb807247aa9b7c24f26dd4f5624693d4a8ef06740cd947586f251ce1c0812d068551c626883f2a8df181c112546d807e51ae0ae80f6a8d3031407b53538d364d4aa33c56f0ae21c6a181c1e3053a0c0aa32c687059d518e27e9314a8c3019c0318278a3d707f48f5545f80a60f12a2ec17b02c543562e185510a71433e2bb83c69f0f013c0c241d183a20ba27b9cf731e960a8c78b4f7385760a947e24f479e8e0aa416090ce9e8f3dcc1558f469ed33e1c15582a91ed13e1e7a282c121953d367c390d505823d327c3c2ab05523e1a952c1fd2549516e91e916503b951660bf9457a6620a5aa2ac28105894ace04d92b2a8a7181429c54518bb61c8430d544f80e213641f9544d80ce08aa6f0c72f1bc1308e27686d126ba4dfc42581691845512e0f79194a89318f4144544787a249caa22c24f0119510e24d8454a88328d49d8543f817a0aa49294701899a1c0439f543d860a0462a1dc64908d150e63258676a7e707c402d53d7a7ae3032000c001075d45be05e863d22de504297fc0c901ed360615c8d80a4d300d4033808a8b1302fc23780e68b0f07c49e845858a2a14642c29269075e161c97f45858a2a14642c2858927e5390e01983db1c8550de0f9923ea86b14bc29085eca86700cc721543180ce08a2a17c15922c550a61698292a8430a541a1541f8ebe1c12a0dc6611a15505e51a83aea80b4fb43e24ce189363382a01c5c904554ff6325848f1c8d105e3f48416a7db1cec2ca53e18c964f6e0648296a64f09248f6530f83f247d2165c54f05954c062ad92c49a93192c6a452c5807245fa1dcc0410ada0ee2955c1f11b4d363628e8d8c87eb01cc2e983f4a53b192c14b526790321bba907c55b241d47ce193837684d3027413451ed807e06e28ebc4c123ab1fe43e251d1a3720e72407c6d5101e47428ddc729072d46e695587baa363032c23151a9875647b28d0c55923e9465612992ca9e670b040d44e5384a639462ac932e9c4f171c1f64e2380960f125f0c4f9088a01fc0c3872106ca4c045f04ded8dbe04e41a04de98a2a0eba6f3c7230da24c3a6f2d3272539378e72c83fd1e6518fe31f86d30515378618991e09bb706640cb82009baf01549624dad8e561b2a6d3c30905d1364e05e863d055a039c8f9828a9aef1aa40f385989ae714fca0247a98f520c8a6b7c573078d35ae35184be9acf172412685ec9ac714a40ee4d5d8b8e0fc26acc2291aaf149c0ed4d558ba60fca6a8d32b034d352619382969a8b0b4c0ee4d3f858239b269bc2d3052934be2ec8cd89a53369c3f84d21a32a46e268bc105095d12d634d84b497db147c28e841b078e1d9e00983f0859700cc0d54209843204d419d420781860a8c14581c1035507161c6838b02ba0dea09fc4d1248503a66bc8667027e11ac019854f038a081c1048d291a2e34bc6a282a9017a06ac3b587710ee61e3490880e902862fb469f828b0912190469b420984120b2c15182a91ab10b2e6d982090a9e00cc23582cb0ee248446a880bd01cd08262a780331aaa376c15d82cb0ee248442358d210286379424491a91bc1081e2a7803308d60e341c7838b040e35243b38ddb04120b2c6f387712422355c6028c07069a304a6abcd571bb60e2c6ae8359069630d26aecd211aa9355e0ca838d07222f4c0de8b1f030634ee0ff81188ecf153c019846b071a0e2c69d8d771c0602f4165876b0ee21dcc90880e90ece30541b28c248ecf04f46d2831b0ece36b269dcd511b6602f431e854f006634ec1654d49840e153c0198d291a2e34bc6a28d49017a06ac31e8d3b8ed61dc43b7878d24222044145880906b219b2690c46b01d507166928d79027e199c6b181c498d31c9c1cc883d0d59081e6ae8d55058237b20e2ce53038a081c6b982a91bd1081e10382a9234107162a78033038a1dc49088207237602f48d08de8840f35ac2048d72838b0e341c58d6f0355070e00d808c83831e343b5413f827e35e433382071a2e34ec3338d290386348405e82a90a9e00cc0ca838d071e0e446068c1b17b60a1c0de81a90ed61dcc0e241bf832206fc0e08006838702f41548d3b032a0e341c78391181a306c0e18bda840f081c6ab848518d1355e1038d5708fe37226abce531ad531a623c8d66841706245f04207840e367412593e8840f081c6d742099aaa37b4160854f006606540f281a90ee21f241d783db1bc5081e6ab8d511aba081c6ab8dd6840f02f42a78033032a06441c683910c7a082c41181a9045e31a40df81c1037a2f9c1038209000d082e05e91948387082c0e14d5d85560aa46bb4d579aae357472983f91ad535be11783789abb01840ca839107f6357415480bd1ade31a45ed81c38a9e00cc0c881bd0386506a634c38d071e0e446348be5040a2e626aec38d0716364c6f44d579aae153c0198ddf1aba0aa46b18e23046a389a6b1c38d0716364a6abcd571ac6374a6b7c54f006608bc7134d6384ae384a6abc235236235546ab876b0fd610246b5815f0a0613242688d63018639426abc54f006606541c7838b0356069c14e81e103ca355c18b86bf1add46c611a854f0066394c8d082a91c4f06ac713876aa34310246f24e53871a0e2c0af837a9ca3190422b413f827e) (ReplayFast.packedGroup 6 0x1c143d187b12adf51949c3c16f06453b86770840b270d55b627e850e882f105c3de50e989f243a2357c83d0d5d55ae0cd819704b12936526836b144d55a602081c699230d7c64853418f4e4d023d4c7a90f350d461a8835315bd4b2627e92c8aacf0daca89556589f213bc27a8d06a2831c7c96f513f8cbe1c7c0c582fd278e20f49c550eda1da1a8c87750eba1d644fc8a055638b861792ab0cc3505e631ca648c3531921557e10094c180ae077a8ffd1ff2982292a8ffd1ff05fa0bdc51151ffa3fe059aa56c68705ee52b21dec0410779557632f866114d9556e280931493fb27f41af836513e527f64fe835d146d5566008801f0115555e96e8148aaab4cf42108512aaa7003c00e808aa81f0024a0755518c92485270bc3d11c2d553e1e88f10aa9b155c2f251c7819a471aaa5c37304bd552610c8074aa8f0b0449c55458b1a3c62882c72707313f2676383fd22093c6e78d82ad1f91550e325829495a32b446188c9106a22b6a7a7c2ab1e9d52b639394acaa830dac664553f8aee0f0a9c9d503272554f61a3835d06be2b52a9dc25d04c60dcc11655398336065c12e4c7d85fa31f265bc7270e5233a2656ccad196e12ec25c8caa994b048408f8ca4aa6f1a146074ba386be2e8aa9ac35d06be2bfaa99c18906ba2e3ca8a553195520d945f14ad195a22afc1a58c2095a30d741a38ad0955b0d741af8aacaa5f172c1f8552d930a22bc1ae8932aa57192c90a54e180ca018c0c246078e3209bc1388606a9bb1c64a7094f523690ca606883290521013e02783c689471a141d994dd094554a62e68228aa4f0a049a5552580de0612a91c7152a464cf265bccb3096e32ea656ccc1195a12f465b55238aee51f2a90d23d03bd106621e809b0831547e14b82ea863f4cec18f551d8b964792a8dc493092e192433b55198cbe197455c55138da213c40909512a9c3173411348ed81065382475c8ed11d614e2a8bc56f0b612f262ff8601179154560c4835d0731484e0c48365106620f49095513828e4b7696e9228952b2a54548834b16fd2a561ae83471529544633b9166a9df13dca7742e583320674172550fa3ee4672a86c56f0b59542e2e185e8a8a71824a29550995460d945e752138e3e19743565107a426441a7bbc46d1eed541e1b58a968df71bec5d98bb909722ec2733c0df00fe399aa82d5030a71043625884ad021a0f1aa81c3ab074e12b27e2c19d0756195429c4bc98e2a53da5dfc2fd16011d2e1568fc48df71bec25d84b717851bee5df84bd17911ace2c685931619117622e9218815f0f8c414874b015d1abe35986fb0d5d540625d83b300fe3b4aa7fc3151b59106625d8418a9fb197437854fb81520612a7cc6610cbe2d82a7bc10528fa12caa7ac06b045153ce6768cdd0cc23102a78d2f9256f4adc99b441981fa1062a77c6f125ba051aa76c66302cd3e263318f88a9d7197c32e8b26a9d3197c32e8bdaa9cf13cc33186f688330ecc3448418a9cb197c591513f8d4a44faa71c65f0cba2e1a41bc8370d59203e282880ea9c30d9c38f865f0bbe13e40a592dd0ded4e7e03f8a989fdf006c7e3c01501513f060ae8f129e9b043c17544a181fa1282407c387101d3d1e0e582009e333d3478c8fc71ff53c4e7a38fef1e260ab47e04fc7855a0b047e353078e164e7a20cd3070831537e0da814a9ed33d941e88f7c906f206441b4f199e9a3c62788cf691e2153760ba84188c0f181c0c254db8e321c5417583330309471e0688184a1d3471c3db4eb7a1d23afc1fd8eb6877b15b41de54d9827204c423354d7821e0ba2a6ac0330351534e78183d11dad462e8c582d0a27744ec1fe8f02a9570344a5554d183120d9441954cfa2b6103477b54cd90021edaa65d38508cd5326090934326b9531e18281dc829b3784552414b829605a40a654c5805e069aa61c3c7014609d2a60ca3905e6289aa5fc15f070152f602881dca9772ce41778b2ca97304540c24fe5855a3c1a788cfe51e220ab47df54b789f64d82a5ac069011952ce095813506fd3fae74083fd1fd552c609c83429fef177c6754fe99fd23fac1fc8ff6a95f01540ed549980a25262a56c399107a1ac2a0dc65f2835181e0be860704e952ae1948296a953116c24854a785025192a52c70b0e2a1b2aa51c71f0cbe1ab2a50d1850309527e7f782a11f815276193944c9f1b0ab47c6549b861e0c4c2da549985b207728d9c5d917751f9603291b287bf0f7c3f2549787f63f72303c32d00de181aa4ac32d0455183e20e91830c1d524e0fc81b0a923057c047548f8e161c54361548d8396369a7f4c3fb08123fa2a45c04b1add52262ec8b109747197c17e90de973b2e741af834717452e765ce83531759521e1fd8ec29ceb10341fd8e74a4270ff4764513da27a0ff4782460f8c1e484c1f85485819a0a52a41c34126f604d40485481961a177c5b7547f8c7a48ea6d0c2ad1b4151f602583c685171e3414552b3888e4aca611c7231845081e32082069a4300ac690475385721d4a994d3bf2651017e11d805e8b0b00cc2c24e438a82390a9f3c02f27cd51ee9c890aaa2f311148bc52eb8e524baa90ec35724394bc60c592f090a74f3c4294851855a214286ac56f21a951660689458a88f1504a23516f855a45baa09c38928254cde04e9336a5f3049c97c51d987124762a3cc4891b51)) (q (ReplayFast.packedGroup 6 0x4632b11c1fb231158862ba81dcac3f09dc13c804d03ea15d4b10830703b941ee0af86cc84e71ccc13991c324de1124b11851f0aa642bcb0f907b09f60fb41fd9086ac471ccc971873304e649bc900921f0c060e2c18996210b664d8413b85270a52519c83d84fb065e1b82139d201243e180c399838b2c4618cc224962504ee09e4026817d0302027c6ae96292c4e09ccb178677272e0774293962d2c634b642f6562f8c8e191438d4273860e0b6c33b864704e558b61c58529247a19f4a5b9208ac4f421cb1382572c570ff475356298aae178cb1456258e66180cb1186330892480412691832c4a155cb14d0872c4f0fe41fe90a929223a9ab12cd672401588e31291f0ac4307d492c507ba402487c3018733238649bc22496232146588483d8ea702be023ca07922704a2092c11793ef1f7209dc79f959d12920aa40fa85751a8a412ab11c6bf0cf1588620690aea0f70f3ca45907aac3f1ccc287561d830e0db403e8148ac37156c33e561983160d8c1cd5617831610f405a5293813a4a4ab0ac5510b59584e346868b0a714ed622387290f8249049da56118be610fc30d56078316581ab07c34524015836081869124be0c3408c93e12759582e1868856ac131a3c3615607a74e02d2b02c3150401580e348948c85070a0c167560188921804affc7310c6557f634783132bf7041499e8119006e4a427f2c7030c3939b672a82ad1cd93e567f28f94abf31a3c25955f78bea02648355023a04645d68ba81e903ce3e2aaecd5d916a157d62bd871aabdf1cd49ce54f9a9f257baaf9d20928cd57969e195e4894712ec251412b81e203b41c89261030a04ac98455f1a77e0094930804904f557be0b38b5f0cc62dc2af6c58d165957ae007801700b557a60c595a4a877125ca1d8492991f0d4c1af8c8eabcf062c1cd55e5996a0d1c64e558783161ca4959839a903f1c94ac347898bf64cd43c4826a8f1714241c485fb0f1609aa251c5f30e4a163430e881f104a1fd425155e3a74e02ca070d19901c1128e3f484a2a5a7062c96980acabc314a42d655b98b1a1ac2aced5b92b39577eaef8b83174a0d7c5dd55dfabbe309c1b18c40abbf0d6c1b48cb4abbb12dc4e655ab8a52013a79cd5ab2152121c79c55db80b60114025842eaaeb10fc9e05023a0b6408c7d24df5833a03fc081957496ff2dfc6fa8b90abb32d7c2c68b5cabaf425c23a8f3aabab061c1b6807d29911ea62e783ec82d717142f3416982d605a43d453878f721ed43ce87a7270e0b3aae9c7110e0e18b2a87d50f23555746383870f0d85573e08182eaab9b09a499a87898fd21e22ae5c72d0a2557262d595c78e5618ca075c54f08ea02fc9f240e581d6000c07255c58aa2149c2e291ef0b5d09be13781daab87121c4a455c187a24182adfc5910c3140ae7518233205556f675195bb87fa420aad4c54f2b3d4bd62fd92f488bb1a4c22e54d78d36535aa57c57f295d41ae223906aa63f111498f5177a0b60f448275175a01e078c7da50cf8842433a811c1e520053e3e81181e903ce3e3a811cff303c6408a76dcedb1f2f10147cb4e698c1a0ea4734952e9deb3bd41fe91309fdb55fc35386a921593b2611c8ec89f3345d4ad4917704663a92775c1e5202139de73b8f991dd608cc7f655b988fa11fc79f55b783d61dec3dc4e8993ae277c22789ca847308e474450398b960fb27fccff920723c0a7cbc40707ee3b8a734c01d244508e61218239047e39a2744cf971ce208d47444f9784823e5a88fc3cf07b60f5c88f55b592923eb27bccf7508fe11b47bc55b39f62427c0f2900aab6315442f441db8092076a271c17b09c50d2e5f38beb06962aaaa06c03328193fc6ad88ff11e3956c623984871e2956be75181e51d0956b67eb906cab5712142418f3ea06f3eb484781e5200d3f5e7d381e520093e6673b90368af312f425d8cfe83b315e40ec4e8b9fae561273bce77046a3a2a73bce7704763e62ad4d175046a45da7cbc23b04863e5a690c0bd1a41569e5a28b0906c22a0aad2cfd7257151fe2c985911a1140ce351947e9faf4a9cac04ec79d8e3f5c1199032800f010400349498596153c01989489ff7152c7fd55a3817e11d492955a18a9a42baacfc5470a823fe20edc57903b548962a79224a47718ec91d4ff188ea3fc2aced0a3090e3cdaacdc63b0cd9566684882352051565e25d84bd13891abe2c786aeab2b164481a55938aa216c28aed02b20da08c47da4fd986963f6281cc2332071454e8ae846d08fa454a8aed15d08e6453aac8c031090e48eaac7cfad04823a72ac6d58d20ef0f6c1e79076ab1b41d41e8909ea57742148dcc3fd1d4940b681691b8a2c345841ec83cd20ed458683983d1211d40b68b0902d04623eda8dcd02720de08d47d350358e5246e495d4fd9823e082a764cec9206a08cc7ec46af8e4e1abc1ce558b8e3256269c284628123003c00e8090ab0f163430e55858e520e72ac1ce9f07fa41faac0c7290c3555fe82b909f0d4a428a30bc7290c2e55f695392b8aaf7035424a4d13842604b41b98340994b329498b83250daa344a653cca7069a0d945694ca795fe0d2c65355558e161c54aaa50e986be43a4a8a55798aae50e2abbc79728a9541622e9504aaeb0a5429a917caae705ec0c0807522f955c62e5841d07d91ea63d494648f630e1434382f30502) (ReplayFast.packedGroup 6 0x475425f47559a3a15642028d46827f32942c18dd91832148428f853b033e00cc2ae8d3f080e0fdc3aa813f057a0b049038dfd84ae37f4a048dfe827f1d5411783f70a7600cc69f85210a3e503423e84871a7a04fc921475587ee14ec0198d3f0a3e17ac30892bb011e04f40ad92430066121c1d787cb0eaa3bda95dc53b006634fc290851f1a7234d4a3884d1003636442338d1908d60b041d785851a7a1f1435193eca40f34e49038d18a487357ca048d64a40f340c69a4ef7890e0b040724eb188fa120c71e4ca59bb230646524e7d8a0a335a6c8c48b248532962028ca4827f11ac23e84831c7a38cc09f8e1a9a07122c09f4ca58a7632940198d3f1a05359e038806d2349340e2018d029a7f11cc69f4d55a5120eba652cca51c9e15646c74d03880e0fdc6814d3f875e4a246794d038a3e34042a88d431c963884a048e369a0339346a38e25281238e2679c5050a0e18ec2284ca58aa215546c84c1998320f64642c3d71c81318601a93f4987701a40124c1f80ce009260cc55107ae10147224b8b8a12141ca054afb83fe016a578c5050a0e02fc2294aef8196009256ac68f24312b4e398862a85131904144446389aa119c231869326791e2604e8788957b00e402493f294ef0e3c348871a94eb17849774a4380e635520fac05503e920a62d2859f0a71070e00681c28d43003c00e808c809f1ccc971804e85b73b4c1e88ef684e702049cf40af9cfa0aac758404f8c061ccc057926f0c66112490f920104e60e2c02792d9049a09dc13c817d014607d4189830528b6077490494b70d4107d62bf83c6809f487c1828733015e49bc30186331b1a112490f9201289658c41398611071658f40fa918d04ee013c6b39403143a14ec2908371064e1c6c90f8117243e0c4c9b0869d09320b6cac695b314ed0b6e16d86a1ab1a53ca16dc4e908d613ec16d958d0d42130478c8f110ff61a8c2b288150b290b6eac68bbb1706197c5dc41f583ba5264051818504f20cb4a0140af8c06487c1c59201015e589c8f8862526c252440fa8f99105228748f7873325c60b6a50ec32f26bd0b6e1c5921f0c064804b1391f10c4a4d84057949103ea3e6441493c923064e3439982db2c4a58c413993bf0daa08ac18c8371065a0cbca509467014616cc2918a1d08d613ec53a8a4314ef2d64a728b5a94eb3e648c1938d09d229d40778a770d43059c6208ab5145230ec35085df2ba929de0d08e751e3529d6235938d148703bc5218027253d290e1e7903f1b263cc250ed38d29e6045c50e8a41879e3c4250ec167097a315c2ef92ba93f7180c8c6962904ed20a604f806f29411b56293851f0b6507d64149361240202bc301921f0e660e2c1bf815709fa528404f81f504ee27ec11541f583ea09b436a49fb8e660e2c293851f0ba247bc97185b290530e2c301921f240202bc9b091f12922589c9e484e90c4a10cc139834506e229048c68277012a460c19791ef148628745c88a0f15222e14a7184fb17161b441f1812113f620a250ec4e90cbe2a9c6808a1c948713a42198167143634045524a41a4020e2c90f918514820cb41368184948315d40fa8603298e09e216dc2db064e0cac13b827928ce07d40518d4485b74cc4a2b94290526006c13b82d70456174438d40af8e664b8c301921f015e147c10b961e815f1ccc9ce8603243e4f24b1293612c620e2c05791850aea290428182db298e061216dc575230a135426d84af0e3647bc16d92590a421a72520d21f230a4e7496c9361071613ec36a821504da061409d80c7270a125236ac575071609e4b0f80a3240e077418fc2db0e3502be30191f1279258ec399939d24024b6490f962726c213a4312843304e60d148c68277012a080cb1c8cf30a42169418f84fb0daa02bc6308c25146e3134561812125f227ee97093b8815f27ec0578a311456289497c9321262d27ee55e8ab1156e1b4469f40af830e01fc6428c1f18321b4405746d58daa197c9a389fb1a022bbc57d8d3f15a527ee53a8a63148227ec97c932119491b5656a8d0114ee290c53286d50242340a56acad515fa2bc436a8d3f824e340e97c9321064934060c3807f1a020b0496a814a9a0339d4740431fa6c213a418f83ad29e50c7e18f8a2d2aba29aa18fc31f18ae306c55c8c85823e4c5c99d93b8863f0c14149831f0cbe320c6508af7050201fc69f935a863f2be46518c85023e0a0418f93b899e7180c9e4963b243e57cc189936124021ccc9ce91f10a06180c13b9639040646340c092d9243e589c9e4962509d218941398345071616cca33857109a612cca798cf31a02045c7ba4d0195f2340c5368d0d2a0233d2679d4ed2a32059c5358ca119e6340457b935b076601fc16094971dad546632f9519189e28b4a808c42a9e753cca768c390cbe336aaf9c73325b2487c9b0838b09f60c4caf985b2a7bf15349ef535b830e047c9ad9316ac4f589cb1154a1a94246327c1cf8307f23dc2b1ec013013e07748c654ed8cba53b2b1dd1832c5a0fc2b1cc24b011d58de09093b8ac6b1944326871aac63487c3018733071658bcb1886bf24f158c61c587330c0658bc90f926f0aae483433e86b726c21c6c27d85c52c621b82b19c257292158b604f8278a897180ca2585591ace09dab14c09f0455531e05194c6ac4f091c2aa961eac4b35bc2b9804f00aa)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac13d54338a9e50caa54d09308fa422aa50c68f0961525e2ba9496a9330be460353cb888a4f2aa4bc1032979494692880e4908321047db823d1d493d3634d8f4ca8cb412c1548f3ea8b71b741a14217842e21526bbc5671aed09ce1398a14a18b122486254598836517a6abc3f32896355a26bc5cf09ae0fcaa2ac41b03e9512e521811d07dd5036036841f07dd502e29485210b594ffe26b87a8a7eb00dc02d50c58c9213442334f4385560af41608f429ea33d4415482bb21893d467b082a31ea14fce348960aa5634ac405853ed8d0a12ecadc53eb86d6197c37b534189f24b7c9ea85d70eae4d0412d53d5823e0d640a4472f89e2532236dc72f0db533c628f8cf0959b4faca9e835115994e7e2a886250bc94e1e26893d4a70714a429085b285334cc414c535fa2ce059a718c7211c614d6e29085e4a68f10fcad25343892e51c424a4aef8c7602fc9ff416d841e1b6433e40b7806e2bba058c0b102da02da7f2c7250f721eec41c88211fca1ac299dc723024213c41055321813655d297dc36f24014bce39983a0a5df0ab47dc42458106177c12252e18a3a14a433e404386a6010a95dd6352995490e112920780d654928dbc83f25f602d28a7c6910d95452626984609eef53ac5984eed9eee3c142028eeca28b3eb42038e6aa0073a9c20390929ff7163c0f5428981860a227bbc407081a4522748c407081a4512737c5c707e516a62d185a90a71380629985250bd9345674082311d21090e1218e6e98471cdca9c47b18a823fea3d5c46d08fa3bca3d1c3e318451e7e9c18bcd0bbe34523cac52b0a4616ba3a7c52d0a4a16ba39bc5330a4a1792321c5310a461792309c5270a3e16b22dfd353295e535a2cbc3910e62180c38d453d85fa0d7c32f82c4861716ac395830b0d95146e99f816088af495c31643238836522a190c5670b2d0b0e1269312832300dca3481512349063e0c78f7f08ea453a0c7c47f1eed05de081838f0e360bac19b945882e70bd40de9002800f0644003416f80ce46da0b4c0bf08ee18ec22b4125809e112a021c2f305021a1c369871f0cbe38043ca88351086515416194a30d561bc4377802f031e11ec29e81690f564e94191832102e205bc0b98123024a16fc11a94650f621e7c3d1856102ee164c0f280e30e9a1d3c3fc84c10a361cdc321849b008505de01781a70ee2484407141698cbe1b4c38f828105e6380442186ef0de213a434388350d564e1c0b488330e861e74a32817502ee1ec43099206a4270c3c08c5207a6c2143428784330e6202d45244ef78e6618b20b4c2f3050205a2700c7990f4e55ba697c281274a037cabb87aa8ec302643b04d118d1e12b23f9c8010fe519c633986710a71182e1c8860b0e35343e2b983c299f700dc07b4133826e04ca61dc035187533e61ba87d699e314bc33e4c8580da0fc2539c739076929c69a186f0827f04fc5394a6f83ee16d2533d2a3220904fe219850d09f604fa532d2a3073504fe6c1813f14c71cb433c4a5d85ee484a3aac1390dbe083a36dc3130741131641e86aa87cf0ea42ab8754827f10cc289843314e6344409f87310a120f9c6788483888a29721f3c5091bb21cb409f8731090611141f3448399f6197467c43e794ca1974531413f8db629cc09f84fb295104fe219813f14e61b6c384950307ce1cc439685ad09050f9e294852d077e0f9a241c13f0e6229cc53394010866376426286db0e161cb42418c851c9e34bc66e4a67886604fc26286db0e161cb43988429077e16b45334483890610a41df85ad1c011b6e28386db1b061cb43988d0f088a29ba36dc4330a26376436d85070e6229c236dca7308661b6c688c4fb0a191b6e21985070a261cc436d4a718d3e197453884451a2139f63fc84c0826704cc012448388fa11cc2418e3309a238f2700c47d1c810f9ea298429085e0f9c0c092490a7137f638586012a2e54340ff86c69b1715cca034d858e12144a642c4c51909360e21985129a9f01fc1054a738866144c398850514e611042228a5494e71414671844314e5353609c92f294cf0fdc71046db94ce111467f46d78dae1b6c29c4d3f8a9634fa538ca710cba29ba680c07107e532962b886930a71131620284c48eab171c29c44c5880e0f646528dd90eaa11cc67987ed0ff2131472247558eaa0fdc712475588060f8471c853f1c9a3404268852f1b2235d401887551c8932966ec853f1a9e0fdc6de84070806329412a80691a9a360c243853f07ee36f412a80691a9a360c23e85c71c7a46bc9214d8384ae09541178d851b16360c7004d8584aa171c11794091bfa36146c1c2bd2819353629f8d3f004e00cc0188d8b1be23532652c3f71b7a35046c18d3908e633cc3f687f9194a34f26c1c53f09a234f423e87551cfa00c42458d189a9f376409f83f71a9e14fc6c187551c35360e01980311b064cbc6af40618a12141403085c107c937fe29385e89bbb1cacb044d6b8e5a582240ac7fb102913163518507098932962838d6a983307a46ee413f9bb2329409f8c19080610147264c19983214ec2ac84031b1600cc71e87558a0e11f43518dff075d04fe203813f1bb2306429d87551dee34fc018840507ee481c2ac8d7523aa3892903cd4d1b0647560ad8c609def04fc3aa851f1dee15646c2940907ee360a77bc4e90a3e10141fb8d009bff) (ReplayFast.packedGroup 6 0x46fc1d747418e1e1c1c36345118ada55a2209c3ab1eea3e0423a9150824f266c09388ab1316104cb2589950c861764b2d80770866049c455924b132213b402f890d075244e41f1898902f2265443a87212cd64f2a209c1271156492c4c884ed074e0ea428893150e16265432184290bb244944c49143082644e2093c87507560ea4093864302f226243a08d4d12da017c486809d09f2061c03f843913191d064c884f900be24341f1923310061f9c99b843910e9049e09e801f00220ea409389950e82022c76d474180be24340bc8989013a13e409e801f00220ea41d5843310ea022c0c3807f130a0f8c4c88d4d131a25b20bcc3a7075218042248428824f017c486917910e9017eb3281271e02218402f804f02f21d0449b8947087e1e5441295ef128e24dc2f988e128a2253a3cac43f01361fa496384fd11d11d0643096650a6a148c00f801109fa1404af7867d0c8602343a0879513a2272c2ed808110e11e563a0864307521e544f486630bbe44f23cac5dd0756454a3a0c6430756240447d88f50bb2454a382cf431ea11b3e2de800682f3013c9818de102f117de08b8f1882f3231c44a88bf113e14d429188c30f2a19dc2c7865f2159024e392809b087e17cc2c7928e80bf049c780809325b22184b32805f0136270c4b88de102f224dc02189be80bf024c96c886109d2017c0bcc18709d214d40118de1052e05e4143896512d224a44a9871f0cbe1b4c1ac807f14e10a1e18281032c120b9a0bcc02307520eac08d8121023e25dc4a984e7060a040c9ab405facca05e496c80190a560ea41d582c7070e017c08d8121023e25dc4c0897109ce378436787070e2224b44be92e307460dac38f868724520bcc32f81dd1092210c13b88390ed2093435585f30b0649bc4bd4179874e0eac28385091a2e26da02fd2d9030e1d046f088f10a6a148c33b83870e7e05e43ab87a10f5e017c4c0892d06d648140a3897301b2493a02fc05f129e27b417994a680bf21341c3966504ca1b4c1ac93d5262e4e941408287126e059c38f86872cce471438285f700bd1d061c392d9030e1d04478c0f901fa25bc6f088f1127e25d402189d892df59844ed48f1874e0eac257409390c2024c03f966511e2026c4808187009e23ec46dc43f0be638c2049c04f012523561d483ab12de35344d44093a606218409e801f0022022404985230a62179c03e88d51cd63a942ed88db0342253a46ac8d51a26251a438c3a91dc60eac77c89c907c626d2430c735009e599443e8523003e14c4008920110e221847c4885b1676057c2f692be9f133e2444952bf845645fc7cc4f89802204f44309201068a222c29a80230a4614c42ed92bf0bce220443480f70cfa037c7c44871a4020d1490f82ed009e222c39a966510fa4e7496c885b10e221a444992bf1102198c697830510d94afe27d92c1110d44ae2ed93ba9e034d8409344df8e0e137a057c0af1e01344e03e81a11cd523a61f18942824f049c301912a824f59944c488750a6a008c291801107520eac895812712da35344c883e325f2261403f8081115623a46898373025a084cb23870f067609dc12c941d23024afc14a52f9a256592c00f80111316022a4c2c3a707523b344c283cf1dbd049e093964b2255049e43a899b024e061c455898b8a02262c1d68984824f13a4b3289890872026c09388ab00fe263696a966c824f13a41c29665131210e404d8509074e0eac925899107c64be40938803100e1d043f380f9082a261425783b3131959b603f93d4a9df037c33194eea25721d4b328995089644ac390899aa49713f4270512bacca26244ca85f3087e026c8959611104a1fa496383e307f20ff44c8924b030e190c45584fd228544ae1d4912aacd72094b34c7490161599e1ac93baaccb18341d383a9014e10c28a5c3ab2295598e3479502a297452c2399158acc30e9c1d58d16acbf07f493d44e1825e1382b2ec4f309d6278ab2dc3a91dc11f6605387d8acb30c349574feb98e24d325dfcb07177e2c3a73ace751fd5595e01a9290aa7b0d9456653f7959a54f49fb56558e660c148f056539bae4d347114fcb801a002c0ab813a9e173c2c15e8f509e173f2c78e82a71e153f2e15282bf1f95594601c9290ac9f155caf944db89b604eab26d63508cd592e398850eac934f24a3e564786e649aa6e6c161025a3732b22c57b0d36501a1efc3df25e9590e1829254ac831c2442b5549826a552259fcb3f00862d6ab1fc2bb01d558f61a693baac774864a0356398e5a1b0c77486caac6315ec3479406ac531744197822cac4f0f6c6e4561f8b86171438d560ba9c253ea6c3c51d1b0d3d2e2a792fc9e2f3e0478b82ab1e95582638491e0abe7488c29c85c904f156e69a6952f2b71352e28f8d4aab73460c13b557785fa2cb2abac2b508fe50caab7c64908cd4bf601992fd075d04ae095811898bf317c23f847d1ec154960388184aa330dac64a550d86f6097aa80c24729253be677c846d1de13bbe3d58eef08e63beaa75c229044a174410754e5845e023260fc19b00960e9c01a8c1e9dd307e49e84e919d223c0c74884051dd1461e0af9186a9c71a4417554c9803602a2a5ec5c9297944a6126936c842f14bc10b4ee79dce44a2501ca0505ee280aa63c26300ce096a773c3f707fa3b9a894d129080e3b7aa5ed403044e)) (q (ReplayFast.packedGroup 6 0x11ac23f846d01ee3d723efc3a707520eac7ee849b1fcd1e3e1d383ab1d82126c76247778fbe579a295c36506ba253a24fc3a707520eac87c849b22050e0e1f19232850f59841c187770a6a008c291828711d227143c789cd0cfa218424f852b058223ea3cdcd4d12e51e3e3bb82872b2e268a143c5350a461e3c34f82870a7b19dc92742878f1e057414388b7073312ec45742878706123c3c78399050e045c29a8023052a0ea429e86a710d114f629a8023052a42f447d82f312b50a1e01180d9068a14d41d483ab060a0a1c14b880313b635344ea9513030e220a1ccc0d9068a13a409382fd0e4e06241cc87b90f7a1e5c3ae853d10e224144f1478f8f1e045c3cd4871831204840a3479b8f1e0bb429a8523249e19dc438925f0f360c4c093890513aa278c4af934b0f321ed4a68850111751e6e3c7924f0cb214d4291867710e2497c17683450626049c451893713b61e6c9a5493789d224b4424884d0f3a1efc9a594d10a0222da451c4e912d224b442685010f7e5344451479b89d21e6c3cc88190f6a24b428088c703120e52496c6d10e461bc2482c3a90756353427f837a90e3493c29a85230cee008c47a478f870614d4011878f052a200c4ec86912cb2123c9d64803874e24142098803125a21c41fe8eb5056a3972438c3a707523d8c15a90e090070ea41d5849b100621c41d483ab056a39841fe8f6a920b0ea41d58905126e126c89783fd1de524de1d383a9223a0ff476c4905874e0ea4482892d056e43841fe8eb4925b0e9c7d4490587520eac24d8803056e21c67f383fd1cf1200e1d483ab21ca0ff475c478f87060e9c1d58871100614ac24788fb056e1e3a47dc3a70756434424d90ca90e30e0c4ec925f12b60ea46f0812705de21a675483fd2169200e1d383ab093e14ac15a878fa166126c85c452b874e0eac7e1849b1f7d127e1d383ab1e92126c7a243838eee13a4401852b02ba0e0c24f47578d4e3ada380c1e32865127eb30893e87070d1429a802307520eac3c7889f052a0a5c6a68943070612ec0b3830d0d224eb21c1c3830242141c06c8869030e21c40a38757093e1cfc24e870087070e0c1c4805f12091c061d383ab1da223ec7ef449f8ffe141c24d849f0e011e3e08b878f074e24b424d8fbf2166432c01986a7247524b61d5904291f701f44a4478f874e0ea41e7878e8a57200c3bb852a912b01f410548038a6a008c29184130cee200c430d6590529200e29a852307520eac33b9663127e200c24d8eaf07fa4332401c3a707521e3e86383fd1d591dde235802300220eac3bb946b1ef11dde23588608a57493c49d4413891e23a2144c54f29a907062a78289038253520f8c2c903e20a2216dc6c902cd07c63c787770a21006600c83a920fd00661fe8018838f04b419d40198032148c0089181038e00640f881f912660b6c90181271006415a16dc523242e3a7a0e3c01903fa0e9cac640eba1fa0f448884019803e00441d584130a56071c00c88fb03c222541e880eb21e23f4475d942711c24364b1f893681d7078400f8011074e0eac0ff811711e20b6c8a68f7d284e03ac15d9110912b0e9c1d591211fc2438c44a811721fa58fc7b24019882624b41e881c7003200441d483fd22662bec87349379eaa07fc7be492d838e14d4011801900220e9c1d591211fc2438c02d811703c20c240ff8f65052a448c23a93e72191071e20983a72b1a14d401183a71f6241d42a7803311f607840fb81a720161dac020856d0eea071c16382c9052a411247dc0190022016a478cfe107a23fca44ac01f00220e9ca138ed288b3141c28284588f5f052c0c392d48a570ea483f83f921391386383850e8827007c1d48fb112a61ebc209852b09c244c41fd91571296095c478910e89c3138444a888709da224a44ac52b09c259749b0850f121a049c384872d125a540c4e689d1227e2712295c4e1128614ac276894e8a5714d4291894908d619f48a544138f5e254c0ad852b0a02104c49d4871813623ec49b9665120914ae3d7895302b63ec429a83a910e20aec4b78f6d0a9e0fec7bf8e4708d614ac97e48718f5e254c0ad815f1f6214d401185231ebe0b0415a82a92226436486188f50ced104e29a852308d619f420947af92a60ea444a87af12ca0574280890d10e11ebe1d4889510ea3ec429a8933057a0aec3d78e47091e3cda3d7c3a90f5d254e1d4895312e2556443a8977074e0eac24a8111095e045c29185310bca4e7c31386c923c2049c49989b1134a26b489f887892ef0ea4773497192a6008c00880f710e125be15e82bb1f01254e29a83a912a65564723887492db1b6c093496587523f224acd53d27ed254e4a986590a6a148c33b955912b121d643a913492b359644ac8de1024d25661d488af126626c44ac872310ea0bbc8744953803e00441d4848f0116225644a8ef4928f4ea433b492d875624a62808490921b14d429189018cfa4eac33b452b83c20aec15780190a4614ac7b9924f1eaa50e46a286bf1e4207947be48fb813221a247ac30d052923c615782bb21ea045c7bd48e980460044a3548e1803e00446f8487587f621d2455c99f07c6492c4d4489587f2102c76f4875881a3b7a438c41313450c2e348830a90c314d4291867c90070bbc17e895927e626b23f3c54f034d1ebe77d83fd226d1e861fd907e8f2b) (ReplayFast.packedGroup 6 0x8c03b801f0022022c09e815f0a02492c28987d71156227c4408433024e0f8c04d83b3031648e420a449f893e26b425c89a2893f12ecaee43a78046007c00883a70a02022a1d3c023003e004404596610732008c09e815b249622ac1d384b7082622ba1d3c643074e272c4e889a30bb20f3c83c441387520eac22783e308fe3daa1ccc023075655640ad8501121a3de44e2428788fa11b4879420782c2017e0bd81188047008c103850100be0a1cb308399116e276c09383651006220a143c05f0a02081c29180112cc21d7c45b89db230245fc4ec82472b964e5c18a890506f6127c22584130b561b2202fc2070a46004402f917f04a60a1a24fc535003e00449278119242a4a940bd8df524360d0a02fc4fb00be127a1ccc52300221cd41d0830f2301017e24c83990a4614c414385e502f21f7c3eb805f024e0d944e140238ec6008c40387ab093e04f41d483ab13a2140c1ac879a8f571d8c10385230a621eaa403c7630932081c291853107321eae143878f84a617b2011c7630932081c3c783990ec612e429a8023111e0a1c03f867b0f55008e09e82070f1e1d8c25b847f0db6008c00880f72a5a21823c7c53500460eaca36961b1ef11d8eb3088068c2b1c8cb03452b84c609741b7822c893b1ca430e42878c2a0e9c1d5878f07fa3bc424d8ed6840f081c295849d110212dc43c42078a5612743ef8763050e13a41d484fb0c86081c73a4615881a0fec45342078752190c7cb8edb0a0e09fc43c888b0896224c44384bb2cca176439081210da2223c432803324be0e242fa886d0d121da4406881b10861ecc30a884f26ba599c2668543040d1f7e29883a7075205e4398851310f221f425b83b3110213ec44383e3114e10341ed878f273e44623b1c85b10f2140425b8880893b14ac24e87630fbe22d445784bb096e110c43895cb113e05e444d489f936a1404459489b89320e641a288ab0896599444f8501118e22fc44d85f523f9227e321849913a20ff444f48af90d222bc4cf8179123226c245ac7631156148c29883ab114e22ec45a83fb10d2267c77c81790bc922ee4538531074e113c24d8869088622ea3efc49d0a5614c41d3807f114e1f7c22188b5093622ee1fd8ecf07b63b5c9cf8ed4916b0e9c1d583cf1da11f7e4cf89b12cca05e4488917913551d8e26484fb249622d403f88a70ec612dc4e889b52cca05e448a917913951d8e03f818709d21d8a24ec52b09d20ea41d587df0992353427d924b116a061c03f88a7093a1d8e46a89a313620d64369966d0f561d7432c83fb10961bd224ec07f030e026c28383a7075612dc1d9897313a23b44698811f2cda12743b148b5915e12dc45a47df887214ac24c82870a6a148c1d5805f073222ac1f187df114e22ec46189a3115e057433e8f7891870e9c1d484b7076622d40ae8f63055224ea45dc411074e0ea4235886909760ecc4389117274210341ed878f0c4a4462455c8bb0a02248a02fc439074e04f403f88a707c626a41d9805f1d9e0fec1ed8ed70c4a3b52453c3a707520eac766849b1db9017e45d89e300be277a295d6610a55017e8bc8be100be2472438c9cd0a02230a434c9a30a0222ba295c52b100f27141d689a48ebf276c38f834509d2140427d88b713aa1b440908883030e01fc538865f127d14ae29589db068a13a428084fb116e27544828121136e0f8c91988070ebe4ee4441452b93b614ac28088b7050e09fc4ec85350a460ea449f867706d6197c755853d87fa4422295c501116e0a1c27486db024e276c13f893f0a56497c4ad452b8e460d941d483ab05020bbc4ba94d11a9a1ef43db89d50eba20643688871055a1bc2143c5350a460a1cb30852b114e22dc455853d11560eac49489db091e196449f84ff13aa1b6cb2c812712b60d7c43448ab915623ec4ed86db024e0d7c49f48fb93b2565c4d248ab938a276c29a8523075622ac4ec86750cba23a6236910c91571b6c09389c51156276c274924b13aa1b441f189b702f2220c4eb818b0bb24c42455c3a9075611b488148a78a56598414383988a7b03cc29e43998732229c4e884b71361229e1cc88a7097212ec4d148a7873214d429188a7139a19d43d5846d29da23a2453c49f073213a41d483ab1156140c36d8d4d024e0d3445348ab893e0ea41d5924b12461b4447d8179126612dc22788ab1dba132c36d87ff081a11f409388430e461bb2499c6db024e0d7c49d48fba496248cae584330c86227c47d9665123222044e589150db61c842ec93cb024e49043e049198c860eac25b89191355248e4e484b7135124662ec890d22a523ee1d583e3136a26f422785d907fa3bc244fc3a907561e3c2ec8e89081a3b723c7c3a707520eac3c743998a020e623c7d12d0936446a1ccc8c7093e1e3c1cc88c28f1f1b6c093835f113d14ae29588fb09761e3c4d8836b12651e3e3c788fbacc20a1c4ed888311f6200e03f83a71d820f3c4d2452bacc20a1c1d4852b13b2200c4e284fb13b6275447d8905136e0f8c761807f11052416b3281791232220c8bc89d691f70dac49f4803827a200c4b6835d127d23a61d483ab11470ff489747ab87561eaa295c78f050e14ac02f812711461b6c49187d713ca45e444748a38db627b23c7c287093f127c1fe878e90d30bbc49b4861874e0eac7ad849b1eb9200e01180110756))) (q (q (ReplayFast.packedGroup 6 0x574233909b1bc64514aa3900291573a1c1188e6a914310ccae5486390c608bc0cb819b1c0240b2449c7bd072921e639195e725a22162426c96710f2228442687bf25a121e64508951110e1d8c4ae4863a40206740cd88fb10c623fc43c88ab06ca0cec096889690f357ac4318879062a14dc29288df0cee24248384879abd6376c2c1819910c623ec0488537033a1494299852d24aa238c42f88eb01324ed447c85ab11fa0bdc29a86f890c723ecaf581970a4a14cc0cd825b10c6376c43c89012ad6480448295531106224a482c537033a065c292951090f357ac47d88632ad6066403b81e10122067400b852d120a413443c829d200a0b24165876b0eea144483083c920d23d344b389570e460f5c978886a90f3065c7d348638a6e1494431894d10f223141ae890920e20c5433b4879929a220c4bf83471215218e9008863110621e41af889290f355ac43188791106065c0cd825b0bae01dc483890b921222648384909833a065c8b64907812224ac4338099031630fc9bf843328c62502431c72305da065cab580771212241c0c48863121625043b193411255242e0cb819b04b606748b687230bae43a2483c909062a227429b85250cee241c460490986be0d9444e49038e62473247dd5eb2402239c47d8903062a2422481c19b032e096c4818909a40224bc4cc85370a4a265c33b89078cbe41c2482c19d2079240e29285331bb624062d585e491f7480447392011332240447d896a920355ac441955291f70d4c49748ab9156239a470c09911bb062c0564879832e066c43c48d58f7a1fa499a48c791be23f402188e49187047ca7748bf833a0664b21483380ee20ca45dc1052bf122de2f38f98916b410418d902891671c8cb0c48af8136581a455c34d11c9104e0c58412914f026c37c489f8602163c298489b90f601fc45848998a6e14944804893925e25341a6892a911f0d14299801d07e214dc010852508ce19f4770815d2136271c4d989cf0be647f2270d2c909fa138243ec6d309da0f8c9674845908a22c446288a90bb2049e0c58126908b01fc0c388450be6026c9908e31133121164e08be1130d105e1a2887d082e01fc0c38845138226e499d898690fb21ec448888525822162422c5f301364c84059898f25361d0a20bc8b1117222a42f9809b07c6062c20b92b88fe70d34af345e98fe62112048c19b0332024413a93bf012a17c48fc934d0a6e065c2928e690bd2554c39b8c231f3223e444b885f11fe01fc0c384451c6117a6385850f0e224b240cb819b0e6e17a47cc8c2311de23dc1f186888bd3065c0cd8da30d41133629985250bd2065c0cd86a11f31024604886a1099a024470044cd812223740a3c19703363e62048c0911216065c0cd84cd113206240a389250e460d9412c886300ee246c3b193411211218e0cb819b04b609642eb80770e5d051e26681469067175ca9c4147924a2264048890306f6051c3b1891a899b1334b25850112260eb448744cd911e0244485892510c622640c48365120620cc3de87b50eba1e9c0a3891b0ec624241bd93a511360364156887c828f0244485818910661edc40c87bd0f661d743dc879d11260d940cc812109e21b444439229028e133449082ad089a4fcc56a89072696245a44dc09112160d940c4811f028a01dcab5486390c6240c449c0911216066417e82ef12424fcc4834863924a247c48180911216224c43193c69127176444189090da60244485834d0e521edc40c86ef0cbe198c49093ab1225218e0c58862911f249432c8091121614dc29289030cee19f41af872d275622640c488330f6e2064443891b111713ec287488789e224b2419c09112160d7c0ce819910660bb41779255120d220e0ce819b06e6071a048c19d03320244b2189068123378404848818e9e408a048c921012224244818043124921e639b825a87331c848954091833a066c1cc88990a6e14944818091067a2494383836b074221e408b887d062619da43ec19d032e3d447ed48799206197c1898920812306740cd839906de23740cb819b012221c67008f988ec704e43b1486d862619e237cc7272c0d1bde39693a909121b0a37ac6f70df21bd2434c57503ee48fa3a9c0310a961d4a432c20f06761744a18486180d246b242dc6210c4e58ba237cfb108de3eba2ccc5670a8607942cc48438a9e15047da473d80621cf2406c1e527cd03861608823005e0382403c68d0b01200e01880bf0e7b1cf41d7456d80221b6436e8828800f15b400347df85564f7a3d5c6012b8d1e6e22495ca8ecb0d6461a4763833a066c36f83428ebf06240c388728d5f00440c080a1014a02dc08c46ad8d5a0d7c1ae8af88d5b315c1b28ab88d133a6c20690848a631ca48e845238aa21792209d2b32b090ea62a583ae8623553c78c4023862216ac100401f8496287200cc689082500460118019045e148c00f853100220ea404685ed10e9190e1b883a08a6b1cc46c144a18d0e0bdc356449fa14e0fec840449186021aba227cee52279104e22784a087571504a2385650ec90e9e7838f2705563ca21ccc371038d05e61ac925c8047598401193a902f20eac01184910a6a148c4a34179893e23ea093c5f3268d008e01183a702f259841cc801f00222384045813d249622ac09388690826267a093d661073212dc1d3873102f2) (ReplayFast.packedGroup 6 0x8e47f88c711c500860a380211376279c44488bd004601e44bc807f030e024404c807b81661d140da84f927a901e60c3886301221d8c1b789dd11f20484278807d2c3a4a2c98e4023928a279c44488bd030e02442fd850910c60d141c4837b13261d8c391887913ba4bc43de87b50f6e1b44278807900f61d743d987e90eb220643b486f10de6036c8e292c325ea4a4c2b586390d9d00860a381970332008449a8867099e15a401195ea8ad302442fd8509113a061c4a68863068a0e241c0837b125e08bc18c87630e464b444a087bd0f6a1edc36884f11bce1ecc3f487590ed22064378854525864bd413485690c721dfa267c867012217ec284889d030e253443183450712059c38f84cf07020dec497822f06321d8c96889410f7a1ed43db86d109e2379c3d987e90eb21da440c86f10a8a4b0c97a82690ad21a0c3bf44cf874a57aa010c021015f149429b86772bd616ac0cb81992c0a57aa010c19d002e065c00e85330a5a133c78983f12aa60f1c78880210c6a3c641e88877135e22b427c807f015d18d6299939f1dc100860cb819d099e005c2968f13078e3c44aa988630a660084281876306fe54e49cf8f1907a221dc4d089af115a198c7334021833a065c27480170a5a0f1c78885370042125427d844d08d206740cb81052bd6484c08c82ed03fe3c641e88983134e26bc4c888ac899f1cc401080170a5a003c07b9553078e143c27484fb09161fcc68b80910132005c29683c701b2007413280a910c60d1426788b111361eba267c863068a024443e933729e21f8c0da88011032133cb1b88c4899f0f8c4318345033a066c3688383099e48a4452811b11820e341a186350e8121f60ce8197134e22e44e9807f07663ab473982ab1db11fce048885910f622444428311a56e0e0a0a3c1470fe61cc41888877075a473443f431190c622641ba819d002e065c29981990a5a21f449788e52a7257ac475939f078e260c1008117062123ae431819d032e3f0498a48e58e624c14431487d8e62218c43e93050a6600741f8953911ca518c47548e5802e14cc296939f078e56344d7487d8122218c1a287232bce1ef43a487c08fe714cc00e8863028e0dd41f88373111226ec4bc89e713261fcc3de87b309c221f44ee4871856e059a0a3c19703361a844388533003a0fc40a3885f07ff23bc47388ff0122218c1a2872325e2579c3de87b70fd2206499b933511ee10041ff8763125223920a3c6a10e6a380444c814711fe237c22791cd0cc623ca4ded21d10dd26e62a9867c936f014c7c349b589e257524d9c07f01e91bbe390865f05fa1bbc95191ba93630bf40c58530935b01f497649ab92f6058a4d4c0730ba608a237ec09b0316020498683e301661bf49368742934b3f6c1568fbc93470294012499f85ee44124cdc343030a09b493b48c38da6230a4cac087010a04224c8c121250e5334a68498d80ce51124c5c52d0a4a16ca2f4c5a50ada1b5c09d433186620dea2cec7150e161b122cdc48b246d15de2ce85150b3504ae2bb95f4803317a400c4011802204aa4c4c0112be5261e008964e930b00449a842178022085a05bc011016d16a600885a88ce300443384981802230ea36bc0110dad25fe0088ca488af004422b4133802204ca28dc0110a3525f600895f092f7004499f49778022584a4bac01125ed20a6008882892e7004453a4971802255ca4b7c01128a525b600890d492d70044994496980224c22077c01101dd259e008922292cb0044631495f802249fa4aec01124ad2156008885492b700448e441078022041a4acc01122f904260088108804b00440124539802214e24a9c36529a24a8c37a4951a306512c81c962c929f39b47414947802246442e8867090a30a2c3c681970332408c7dc95b309022142145c28b0e99214608b8f088e9b065c0cc902310a2045c3a64851832e066481181171e3d0a2e0cb81992b6623f43c68091033a0a2c0de8851033a065c7da8fa322de3ee2428c02f03ca411c42890ac851702440ce81970332066c7c5900f20023ffc809802f0c7a02f4a0886a30fbe20ac102828a91fb03643c6819d032e251c78c81e5109b4bbc7d1478d832e066431f90228e9b3c240f28f3a8c7f149429b867711fa19f423582ed0cb202441868de1022e18fc0de8899109918fe4318345033a065c0cc819b1ffe40047c5900f1e3e02f401785430552039c497894d0e9a465c391878d0ede0e5c31f81ab0f6e08d4933484d92aa218c1a2837b063221323efc63d0fbd251e0ce81970332251c7c882a9202d251e0ce819703320b047c649438d1e36b249fc17f0e3524060ce8199062e240448e493ba9e63ee249bc19d0332538a499c721263d1fce39187f2910f0d94443439986ae0e621c1c4ed070524a6391963c893b17d424e492587262562491c3451e1524861b2933a923f1c949f642838a86306207dc0fb0505241e04d96168c0f181c483491da8ee218a3f3c0330fcd246e32891488f63153c3d849198316561200fc067003d04fe09f8d60922f04fc6e14915827e38b2489c13f1c5d244609f8e28921f0044132809124c1243639190e892170bb47f64909aaaa548a483c5cd29b91dfe0c9877e86a30d1c1a849058b5653fa480c70f05d523f629b85250d7e19da47dd5991f5923ae43185370042065c98a955b1132)) (q (ReplayFast.packedGroup 6 0x578433a463f96662c740b382f7164118e638f94fc8c6b517408c45f992ee1b1a2fbc9b7078d15a602481f7257914de0de87888a6714a429085b08a4b14842d744e18a963682266cc2d076630a222ac5570515105e00d822a859b0f5424d82cd282a11521ddc5750b610c960189250863b0e8c18b42cd89360eea145c5c9049a179a133c02b27bd083601a942d00b50636009805a828f0024a1641238d1a1a2c38a8973277903e609085050136464c1c140db92ce2612060cf1b05823d3a05ace6505823a02044c06f2971008605080a501dd00762a986bf2871003e0cd81990a6614940cb8091001e007401088df0112249c0de8fff1f1608d42f690108113008400e81e1033a066492f88bf24aa040c4804021801e008404488bf124d02260078021003a066404881bd129a078431a8de1202653b44c5828a804308bc007894d003a024406d809903c200844318345033224bc0c587232bce1ed43ac808906f624ac09e80b5058e05cc8ec83170f36251205ac7a7001e253404880db033a06644938f4d127a141c05a80c104ce4f1434095ce8183003c4a686d3003a218c1a2819703363e4c19281e30246409431f8117205e038479240b5833206744938f4d127a141c3ac894d012202641c485370a4a06340cd8fff200220fc106831d0bf21cfc07c80c1126e059c33b90130c7a512432d879281131d8c44189410112227200ec00f129a003c43380b5028e105c35084cd003a15a422282cc803b3804431801d0a663b6c1f9876328c60df2266ce0100421334399918e899b3804350800f032e066c2b484451cee237a20bc00f082e110c49844178042003c0a384170c0257244988167075a24e438f83a5125e218c1a2809125e201fcaad889c882f105c2228944882f251427085f6828f008421980db0892003c0a38944873701fc39192f0828f003c0488147082e18e41cd88df243a24aa166c0910bea218c1a284cd059a239a1cdc86306e20e6a31cc00f1139051e00784e1028d17de04891791139138643183750735036e0078866816b232c007c00f27920082057c2c11e8101e634786c6804708ec7fe400f815e003c4448023111a01e405a885d0e9e138205ac079001e2224011888d015e06740cb80b5022e551443b40b583fe01e600780230a4a14b403c85ad1bb501e60cb819911022172011c00f015e02440ce925f10d601e401181bd0c720c5442e400f833a0664341800f016a258c92a830911ae1d3c47e874c816b036c34180af10c60d14048819d033202d492a82ed06121d3c2fb88cf11a6062c1ca85f50f7623444108447103d17de0ce828b10a2045c330946489c306740cb858f0bed02d606d80af0d0602d427040dba60657aa011c079033a065c3af400f81b60b1c34180af001e1b3c040807f0046308c44b402390c60dd41b88022801f218c00e800f0d420dd404540db815e0b1c0488079037a036a367c19d032e39ac74982ab1d4d138618b8b330c71036e0578079016a234406d844711a502d6341852d0a4a16b40488099015e218c1a28265033a065caaf82ed022e3c64270818b072a1ef43a480b5015a10cc03b85130e0e308c48e4683815e06740cb81991bc2497c03c8683062a581431c85830d9e1d7e164904b056e3e8a367c09112aa25849da89568d0702bc6f08079033a497c45080db8122026443183450d9e06f44aa896103161a0c2fa80db23be3a2c9e0823b11c51b3e048809910c60d1446788d303161a0c2fa80db23be3a2c9e0823b119101e60ce8197033201e2341c2fb05de233231cc19d032e09ae82f8fa5055640ea057c0af04d518d63c68de1131515ae224918e84d7226429285370cee218c6f0826a8ad3133447c44e1932e260c2c6899287ff13c44c8426baaa6308c1c04079a0023e2c1559012804301e4010843908862672049c18709f259b2044c4f110c60d1449088331bcd01e643d8021086a21da010c0890122024c04c802100f217d4431834504d622a446295e92782175c2ed80772a72225a135c0890042024c1358091013217d443183451382266439495e92782579c20088d484d714cc010801d07e2218c13580890122024c2fa834501b647f4270898e873702442fa8863068a253449782cd8bb257a2135c0890042024c1ff86110999022601080790c22007443185250a661cd404483750bce0fc435091cd09c2223a044c6110112051eaa98c22811318440cb8525003a14cc0cd800f011222dc44b409380f2008442c88910126218c048837506e226f442f409390e61c8404885f510ce024c3dd88210bb25602049c863068a06740cc839705da0bbc92a886a80f3024401085f500f2024c43d886f013a224439081470122219c45f886b0502010c9d2888d0f5a4e5c3c391d910b9051e08f8091013a14244318345033a06643af887307361ef43da94130eb24f1407c826b0d020b34175886a81b7024404c85f510c60d1406d4093812200840a3809322f22702049c187082e4c0c6f088d9012627aa267cf3f1e560aac7844417a2f202420a3c021027a218c1a2884481b757a441993c080f304f401088630ec601e406d88ff01b622440c380910ec601f498e87430fc2270499b89e081b700843b1809101b645e43908863068a0244442885f0da213c42ed91fb109d036e0108763027a218c03cc36f082d) (q (ReplayFast.packedGroup 6 0x39262499385287538c655a8c2706ca3102717cba517720bf45c14e2d97722e9417b8b9696230d7c5884a1b9436535a6facc33040120fe41f871a9bb72e446fa8b8096ff2e745bf484d81b221325d6cddb2a0e2eb2715c2ff1c022eaa714c32b0525318e9a98316879b318c1eb83cd20e92e6603883ee82e72e645d3817316e9387e78481e51e3d382e195945692fb04bc4be478b8d0e027638f809d037a1b4c3c54e05837a2df2700c2fb0602059a5e8caa506ca2f426fac365152125f60bf893f025a25f26f8cbbb06ca2a626edc35f06ba2a9a6e1c7ad295649526d0c5270a5e1a748e74d8397762e9454c892117690fde83283f720c5041e0bd8075020d35864f48ab306c62b0a11bc34906c22ac2098c3410262216419e4137826e04d437042319d8e08dc74682311cf508de11b823d1f3534c604e878a9a2b0a54a3a4d13a13630e2672c7271fb132961eb83db1c55076e30181da993b3ee4119902e993756bc7354c7792ee2142631d073079e422a62acfad200e078c8294b33871a061231fcb330c7d29fe5458a7f05ee2a0261fc23504823a3a61dcec91a2a08dc11e8f9e985b0adca1940c592b200940628118984708f475f4c19847e09047594afba09a3e9411f905c95bf1034a434a7596462d141778b3494e339fc11d8f9c94bb34946e982411af128fe1c7810f0d36061419c871a94773d3450dc1f526a518fe31f8167060252621aac3551599284e50990688ae315c434e435586c20db41aa8c949427284c65a83571919284e1b183491939284675183d11d3127b679782c120e127ae6ce82311af127a61ad836706d22b7a455d373115608f411b8f9287b30f6484f49e5845e4c4c4f249e790823e9c74b824120dd27966ce93751a49278e20383f71d3527862ef87a293bf00c478449dd99362fdc67294f119a1276e2a495a093b31a6417349d78d324ab2305c1810231007e2b88575003e182a4ead1eb01d1007e00f91f893a706048c2827a93a31cac35c885106f1273e0c080a327ea04624e6c06f29290bae34c82ea9397129438d49c98baa14e24e3c06f0455271649789a505ae0d0a4e1d2592745153e2a5854f0a8e3ff2230c3430db211824e0c5532c5e19da4dfc47f1f0926f6b179635092926ee2aa9216935f1c5438586c68dbb1b6436e85a8934f15cc92449a5871a1c6c495d1cf1255267636c8342931f1c3c4c74999a36a490a4cbce4907f2387a4c9ce0b07f238124c8c9770d850c2e1008049040236b438b830a931f175434c498b819a21624c1c6df296125f6b0f86e092f3156c36441df8d1a077a4b1c55710b619f24b0c5571a96179a4abd62f24192556b1a9234929b32d4613865f196525164db83c8928345940eb493d8d0e297249cc6990e3524de02681dc918b004c46249359faa3eec1568f0c91e73f4c4798f56926348f40ee492f8b8a24ae36c8538918b0024462483fa6721a5c29c474b9e2e20fc3a58ff4925314bc115492787b60f3c7f1491d94da28b45358a3b008628fa230c6dd0a710a3e14783430dbe1182480d385246923fe1fe8f7091fb39941fd8e5e91f304ac1e346998d321a5429c48c784ca02441c8821f065a231a47bc5cf0e3523ce15490ba91df1adc35e871a91d7472c68b48e7806a2632472c5c90a71203e2f9880e91c71c6c1a193310d390dde1968376895731ac1798cb280a7014c25548df80d602a2468c8d111be4454353911091bf1a94354911291b30f3c1ed90fe91af020c04089f691ab01f456b48d3a94a4ef2468d0df21b61a8c86c48cfac3e17b2466d1831db5232e0338865044923260dd819526620b7cb0f8538918f25640c248c5802a25f245ec8c5117a2b5a462c36306c22baa460c155030922fe86f82c11ea522f61b68cb491730454a7048b785823b2a044c06b011122c615c8fda915b1caca528632861716ac395921b06165482454d4e1011922966d686c90aae25da44ec5570bd9226e4bd818491330324012487782421b44538484d90ee213244bc2b505723ee2448c2b51f59223e4ac8118911b3ee48b990ae91130bdc0b348859426284417b8a1a9107563c84848819f5a3a7411e906490ff1c2438a863090fb04ec0c2487b817a410a43cc25d065a098a43bc2c128c921ce2a6802f1e6521be9c7905c82130424257486b8ff612fa086c68f0219219e33885f890bf0bdc63b47af8d0e1eba42ece9d1f5a08cc81440b5816a3c1242cd331052917a642b93f30ae216ca00bc015002e004c2cf85e889bb137449f44e58dae1392428c38d0ada1c6a427cfb11e6e0aa4822484585760af479f483f9e2e0b0415490d2906704d440fc13100492026363868b052920063009516895712ac62a477f80760444a70877f0116053c92d47f38aa250023f4d1e30fc710141fb90848f5f06f417c918a8f5b0e3c08181848f2751cc19e478d862a1cb434893f303ee1b2a382c705134a3c3a3c4c97f27251e1e19391f68eff003ca70803b12d2022a3b4c4a509a6135438d89b7219d18e627b86388ec7041408c4747921e09f206ac0d50caa34da29fc53f0e8d1d7e2a7943e8e9f152c939474d890e202490583a88e7f123c9f746cf813617cc8354371825a0dc40b046838d0646cc5db46a18582570a341c5dd1fed1a0609c8341041e460c7e28d4c8cb719d432d86450c8e188c314871a8cb7) (ReplayFast.packedGroup 6 0x3a023d0c7a121413ef6034821d0ba9329e7de8b4516460bf45ac4359994e0d62806c5911799400ea448b0c90e31a9c4384ffd810602044fc4ff7940e2d145a7812716ad3fd61fc90849fe7281c03e8a829fdb174437044a9895224027f3c62524413f8e0ad808e9f4307d47d04fe181364c2a7e7cfcf216d2d1e7598166966f2cdc5a382ef164d014e0298430928f066c4a34a039406282a4a2c57312893ef67008cb305fe309a715ce011c562e02759d1691d663ef48384947928e3f627efc68b248d3f4e34c82e89f43535c1e1945f0af60ba2741c083010227ba611c60d1845324e34783c89847029c13e4c19a64614e2011ce8300463e82435c5cd0ba24642121c2431926308c7e9466f8f8e1a8c43542439926306412146698cde145c3344fdd8bb61c844da4fdb8f7620847e14fcfa1de0aac7e74fd98d7658bc4dc4fd18b1a427a7e1c5db0c313f061508fa2917f22fc7e64fbd856e3e9a7cdd1c7052d3ace8b4904c99273acc7e6824121b925d62ee948086b33e6c649835919911ab63568975185529067de8cb506d62b5a1d3c3a714820aa4160903092471af4b1789229f7f32cc2c78cb09f7b0d7c1ae8aea9f2f3e5c1e44fbba78657946204fb3995633741b28ae0890710dc2414f9fac3e148a61dd549004908e611c8c3a92471b8447742678c7a099a382c9230e093e764be81609f37329c56e4f97a41204aa7cac17b02c13e460ab818488d3125c23484949f1b171ca274f898266139a7c3c2bb05953e160a981849f03225c7bfc90b02cd263e38a898e9eaf14749384b3f9e5e41c4156903c966b3d5c78445818bfe1602493cb35167e2d62478c92711e13df6396914e9e271a443614a419f2a3e823a5ca410e953b6676c8f1291ff2c245dc858f176d23f647e840d11fd3dee2ab961f0bcd3d1612e8f4504c53de6b0f954c9e6323dc1f644dd89ba4aea14fcf31053e40fa7bad5430c962cce06880cd16660a4a7b9c2c11f61225e44b8fa51e5a0b0482f4f7182ce3dc4591858f18793dc62c995ec88d313542344f1b9d9e1a8cade4f0191ee0fca752d2412c21072615d8f0080833c6c7c58fa90082072243ec38b06de21f20e4c56703913a86750840908163a92750d0a7081a3a827b6d1830d113dae7cc832713cd3c06154903c8d133c043444f659e963e9a1ecc64b0cf90f5e1eb83d892f300e4940897923e93d8e82b847f1e593d7e7d28f2d055240ea47bc5cb11ed3bce1178ef29ebb00c40168e589eb7352caa64897912e3c247acc2b71e7d3d5e15f8fb89aa316642a18d509123224479a4f199e323ed27aaccf12a993d4e7d690930d423cd27a8c1e520253d3e53b89309e8b084c1bd4f438fbe40021ebc3d71e830f6c84749ed93da3e9a799c36d06c230d2794c0c92af53c9e63e82969e4b3cd416090929e4317442e688ee9e37079478f82a920013c6679d82c1215934be1c786912c3d213635e8d2e899f21342674f178b62148a76cc5931db23312789ced916913c4637f93109be337c45d24f0b88365064a3e4f07ac3e179249cc38f12713c1673583fd1f553c061fd91b89df748d484d47538a0646a424a41e783ce42b479d8753208d3be608e922b0fb13b7e0198ede83cf079c8008f1f0ea6404a2d8c5270a3e16c2775ceeb1f6d3bd6521875528453bce4d48f988a4b14a42924ef19e3e11d48044ee79e5a11d482a446f88de3c22772d00d214a07947d9490b921655fc82d86a320bd3b8e38483a2847b3a8c7da823d20d93b7e0168e6a9dbb1c3c38885809db316442c68b4a8e9b1d347d14dff8a3a37fa172c69905c93b5e297935a9da7125c24a84fb08d13b4679d8fb50552411a767d62b210d3b362a09405075d34be35b961f0ce12eb682883fd1d2921463958850935b0d844d646fd88721bf2461c1032a3d0d4e1a988c2900711d44014989801e26224c3c00f130d2a563318d2e8a37218c28d4237846e2a524f4c9e9175908de1ad82369317092c8c349858306262a3a6c0310e99128639384a08ea7121c3a944a3a77e261210bc51f042d09161b68244887710ec2514855801e2152747c03f1d1d38a63298e289d9300cc9cc4ec7887e4a123bbc1870eed2bbe23b8aee82db04b40b64dfd8e2a37f2697c3591a5d22561b088949d8b1c7c9f5446381a6118a2e1c5c32b89278e4f1907d07fa3a72761d1ab03aa3f12760c2bb057a3d6275dcbd117553ae67848f3d048239624dfc479137d3ad6926888e92bb003c4ae49bf88fa26fa757cf371f621a848514ead892a125c27f84689d57003494f4ea9a142103474f418d8016063274dc86312d205824ecc9d903320b8a4e1c9c30b653a66aa08adc9d1f4f6c2909180880b3a3c75284051d393a3e203840d21213a26744905298fb0974193826292eb32f41b58ad88cab1954a6c91f68b373574713801b23451396273859b09c90b961728974895712ac1778c7c9d1b30a499a8bd49d13101482e4e81ac6a12c273fc1231b5939ee6e98e79881a349273bc72b0d8d39ce5418b5b06ca2d1209ac01b026a5082362c72b0d8939b656e82f9158939a680281e720d92b1e55a8ac715d1399e38f865f0d5539961ed90469cc301dc07447658eca30521a8c3512a310e0e61a8383185d397e29785d1139315c438d495d92ba2722567c24d24dd2b1e5678aeb00862b1a72ec06f0459)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38aa85ad0eb21da1a9c3549146a10324bc1a042b9857242027b0c2b5055e0adc7b044d38916134a843d40112e128e618082f914710a9e826905f054e40ea15cc2b91e7e0ac483842b985660ae47975081a09a417c15f8f2c9e3f471c14847658eca059a757c293071e0b5cb0f442b885a10ac30483c89d1701fc75141d998e21f640ec496f934625bc2164b179e3e0b047c54a6184da075a0e6c1cd12d524ee065810888bf117c0ff8f1688bf29841c590b508be563449d8a61060a2c5c1b791a10626045c1178e8a9d570ca475582909d173b5c1498de2962f4804530ca611d163abc58b4f65a1020c5a757c00f21713a2e22f958c962f24ec0c68a612342045c1768e8b162e096403b80e921692c5e2eb8b17269a084c7dd95ad1fed3a2e49d8a61279e42d246cc38f27a503ae46c80ea94c324ec22f822f1eca095c1268a609a8b34dc2948d4494c346843d881170bae0bb46c38ed7210e2984ac6959d1d5e3d7474584cf1e320ebc3e387fb21a22d4466c858f098d434624a8f2923964d4c7695087822e012495a923f1a8a0474186844b22c2378a7b2c93b031a468408b845f045e0bb46c38ed721a23d94ac69087162e096403b8035011603a402d929f002a04b414b4b178406093c2e4822d162e591c52095ac9ecb08bc9a68a610896084c8b08fbb18be56b47b250d1822e012491f8d45061a3a66ac68de294c34d345304d7dab3a1ec44a490d0927724ec2ab83151af924ee22f958d03e607e4b0281f903c208bc08b83091bc6567474c8f4b127529869838276886b110421a844314c143461928f08a19f09dc13d824f2085421e382959d12923c247d184e11f710cae16b832b0e3540be4d1842e9bc756746f14f73871a0a426f1cde31d5d3b3e02590ce88bf117cae5804b1d9e48347ab867908ba0f22767cecf1e8315649874ecf88be08bc0258d870792126476783d787ae3d02767c1172b3a489475784c10ff61f1c76489df075d378e267851b02ce1a8c4a48fb88a373cec85684e1208d117e22f83132c620c540c69291234200d428d4d9586f60e3486849ab9ee63cda28dc00f0e5a1b0c85c8d95210d117e08b804b1b0e3b5c22583c9241a108c20d845f2522468400680350a36133c8f382951bc64374831451b9ee256f222fc44b0836108c08a8117001e012c0f081f900b20c3c22f807701d2204ca70897b0d99117e007845f0a360dec4d585011f22436440fd4f31d9d146e1c69549103e204a22fc00f045e096428d959d21c2438c24a845f004a4364037902ea1c71ab483150e194823d9286ec38f1e9a043ca558184a1b733642c78cda9c1f0f6c1e78e0ea1b337241ed8dce9e833d0484550d590aa38fa869c6872a6d43460c283310e35215608e885503ea1474a6150cd8c26148a865cf4b1af109d64878274a193460c12c50c7951601fc50550bda3ba51a4a6480f689a758d426950bba3d209ea85cced7210e3d54906838d27560dea831ce9707fa418a745c9cb1d1542de3968990a16b1cdc8434f078a163c1a859cc4109f22ad2851cc5f0e0a30e2451c8a31f91427608e8a430fb12c5e5a28b57140e477c58b42a5854a07247d150879dae361c5668f54a10b2f6c1a38be6a1031a6476542d9a2ca0b64a7d4855823a07d442a95ab04e9378e6f182bf1d9d100e20192a92119100e20584031d3940ce7ae9071167e41b483490332079410e0be81609d3355e48e58494927f243c13c4337a4321c5c82142d585aa0b5c19b893f03092b36426920c924b32c4675836515cd1d96a9a8e9886a31d94566892506a10766a5781d703b201342184765924a1d9456650578faa472c24949a38142268a777d1c705313b2eae7831695c72ba425c8ae2949b513c5264e8b97ae30f45148e8b184d228e777846d08fa228a29ec53d1d9505460a88184939730f42228a2889a7364426989cb20ad38ee23e846d1c753a2e0c58e8aa0fb4d5433f865326f50cde0c283371f3541ae52d844519d5416600a8d44a0af58d491b4afd89ea13cc54644eb89e613d42758afc991f323c65e834719451de63bc9584a0ab2b548ce8316a087041425887618e121d82745c5f51d1540fe2c791da8ec31c3c38a883e87130e243b04767830e1d9a81cc07f01611de695386188a231de42884e2b8e1e1c5438b883e994b32946e44d018b8e3402599cb3305292efe7158bbe89cf1b5c2734f77a9f23ddc0b340078c82001a564cac9181a0bf41778c82a0632ec46558a5119ba3f846654e6daac23322564cc0d18da0bcc65d4a7f94fe39b418082f515913fce7f98b08998323449af4c0d82ce30ac17b8c0c8cdb177c3364c87990e0bbc66049b7936e06142fb80a1004940be4db818500d60092814c69910ad409631f8db09ddb53cc7765017871a25546a644ab8956059c60482f7184d30666338c189fdb53d44cc4e81a9c24cca6f8c18b26fd1d9e03f914087870f0c1e285270ecd235e74a840b20b122f645e8df084e7235c1394e3191ee01d2649c72725e12c463468c92949b107c0c249fd9d022c045888b0691ab23545224335866a3fb24fac9fd149a27d2520ca411c613afe50289ef06ca2832083c181020d3af603681849d033a045a6835b166137b66f6840b081a43da6f6cebf08123af23d4d37b1bda1ea2740c36906c62c824d3d4e1011525fe4d3853912fe) (ReplayFast.packedGroup 6 0xecc5498a9f0b7f0c142df4ce7954e2a8c2da85eb2701321e7df891899070f8c7634c0da2f62a3a57dc4490c55275e550887526fd246e39085d92c2123a622189f090bf17ac34447578cbe2a423a5c45f0bd5105e7cc8f6b082e0a4237dcb731c0a2c022e1c5c32b611a06abe849c8caf0974a63821906f5153e39186f289cf4e1486241fb83f613f427383ad19a60f8c67344e799ea0f8c68341fb95f20eb457541a583fe07ec2d592210e62143c31283a5001e169c2d081fd09ce069429c82870a9e057408881f700b24bfc17186570d02297471d4681959237e42068d2a8caf368472f825d06f9153e2d3800f0b4214e42d5811902f606040c180ff008e040c02c80250d3a397c7184287a46a48dc0678118834b48840fd87310a1e188c0d29635030634ec02c9274834b139c2d5922103fa07ec398850f0c4618941d293c90b4e069438b8713030634ec02c8a5d02ba4bfc32b41a58a5e18dc656800f03c258bc99889d70d02069414384ab02ce12dc64341a58a9e320c87486fb04ba460c75b8e75089e0bbc9ee81a48d0332b4340891b05fa21bc37d825d23061d5a340c4b9050e12f442f44e78b5648840fe81fb0e62143c31193c91a1e003c2d385a100ee139c29c868101d258bcb1a933121361d2c267891a8e97059c3a58cda8d031cc4287815f244e50ba273c15f244e50bc913852f246a003c08c817b18c2139c28141fb8b5648843128731001e169c2d086810a7207ec0fe88e915f601dc0338e7101d204640818e5e83f7169c00785a10d0214e42d592210c4a1cc40fd830911d22bec0338e5f1ce23982340c1ff0d012bee12d902d0df51a0600785ab0e62168491086250b4e400c297850f0c464f2468783a503c207f434088e900ee056c15880e902ce58d484d891b987212ec62748e984c6279c37d46818a061a0436b835112722e740b38def123623a457d82871f9a435c1e78f4a91d3059c35388e9181937be70186a71bdd400e2d586789e3f3d5cb0a4f0d94b201f4574400d801a005402d4ef5808a02a2766c9bd1da50efe1df84b2901b402c406909e8b0b3a9c7358ea31d3e1a8c2c28ecc824f33646558ccb024e2942738d1af0a1d396e2188f0d1de925d64ba9002863f4d34306831e978725247da4af38fd6114a4e4cbc10b1a2f0a45bce5b116e39c248dd6351236272256ec4ed2aca2bca465cf1f166604b436c88cb068105960b28cc906da2b72806c92117952eae7ca92431f2a4df25bdcb7b17562f34552879f25d53cdea848ba8866b4cc419a871a8c9b12942bd864d0d393c8e4b481189bb7314c2ec8c568a4b14949f84b0b9882176461e48d9897a24f22dec38b1dd223620b9c1731615001e805907f208a41d484a8f372142151c2de80bd000d370e83083cf20d1139627285029ac34edc2318d16825704ac1e443cb9e9a4e8c1e54d29a8164fc2644ca4303b10bc69eb82fb05e231b25dacf2308ea40825d9d5d928fe436a465d431119614bc5994b9f9a52466a5cbc86321012e5617d82f1172924a6037833312523e6a00ccb9f17622e5c5d980191769213eb29909c853f3d7c42783cf053d27a6182925510ae1c243278dc3074121d64f4887496133cbc7d3875f207923fe17782fd191122264448c1090eb35846ed475790ea1d5c227487190ea3adc22788711ce91ace58488ff0d6640327fcd39520b93f9626c8b989ef7117c12e4f039bae09f4611953e9dfb2b7c8834bd197a23c0c2048efc97a31034205915e95ff1c3c3838f7a8467388ca3e8697243105965e8836306c22bfa0a9d37d02a605940bf8f9a82a7054c3d68292816b08cc11a80b493b7276cacf4fbf8b1a3f9261fced91f7d2c2658786b3161129c67fc8a71187e3fe2406cfb1208a203479b419b82f60e041bd8343033608644ac50efa8663eda876d40d1732204a875d491074543a67b68f98a1cf0454872c035134d3ef67de821d04bd3dbe20483fb1edd4326864908aa05740ac7da48eba6a623aa7b9cb1706423c62151c2a31e553cce0e5934c8e9b133c3a64f299e5221626b0cf331ac1072679781c91f4d21667b988588e9b50cc3a68fb8a1c74a5c49b8276a1c3155ca1a8676a1bb018c054474da8661d3478450c988fe3cd285cd4a92b69232646490289fab423c7d681e920a53d867d6906505763cd2166d005059a418278ac46d1e293c768f290c8815b062c9d380ac9e1f242c15c8166919323244eb4ebd84da237a362c9770d8932565ce8c9522ce0e349984c778b4a31da715ce2b2a092e769b882b08f53460c3d4428f8e0e0a3a069c46501a50d3e1a78b9c94c301345304a5d891e19e24f2c9e514b9085e00782168b9b173475e4899833a2262472c19b11c9238e1c688e289cb1b5c272430b8b560c2a4cdc38d13353b0e0c392d69cbf173472f4c778e5631da43bc4f110ed23260ce88c88d031b7c340465b8aa6196a07cc18701f11bbe1af86ee9cd339a48264e0b9d86535a147c7111c15034e069828e992b0ac433f9166925f041c7e94369925e4dea1a7c35b069e0da464a4f0da13a1d5477c4b17962e404a760d4db1f353af613894f49a03340475e8e6e9b9b4f6c33f810326f9259e0e594d6917f243c45ac96704f122c645a9064857f49346e642b1857e3d8415888b11e1d0ac615982b11e390afe45f8ec11faa0afc7864e2b8e12)) (q (ReplayFast.packedGroup 6 0x4b4595816313120d0c0c684d70d112cd603686889657285408a937d071a043250ac209062a04b41c69647010e4a7a4c4c00f131214bc290864b216d262618a82092cb2251600682948413045c10493a88adb003c4b2420982ba15b41044809825a41f419d456d81e203b4096838d001e4fcc3d69165121e268c46f856924364dea104c15d01e203b4096838d001e15b44d1937d102625644c4820f038e0824388921b128a396a2b6c00f025a05749d0872b0ada083c3ea88088adb15b490d49898faa0a5432793ac915f1cac7ef89a491533dd41a146438626190a41dc5c9240e08aa170c18506820b8438d47a38562059a3c9c199238e1e4c61d8f9a8f2706648e382dd2a4a00921bed09b092a336a1b0ca0108861ccc598804f239a52dc5898a7d27922cac1888b2485af1c2416b885886ab4d1441d4205a43652947a741fb830227c2086c181006a22a2069d221116e17b42e394351fce2cd4069867b021a2ec45dc8f1b1fc65672086d4350cf622dc6c688e5089210cc08690312b3a3f8c0fd932f115507ee0ae8380821b50d433d88b70bda171c9009491103d034e6f088af244236340868731116e17b46978b350b8e50d44728aa70892188421984e92062034c6548a4501022d1c5f481fb191a53c41028caf1d0e4b24a488355204d07ee39888b70bda34bca1a8d8d11ca2a9c3108fe7071a2cdc47787930cfe5672069c5ed0b8e50d46c688e5154e10cc0698a4f19a602041b1930b0e464bc404a898917dd034e21985d703f6296c1b187a314aa4b24047906306fa3534069901683f740c4274818b01364c2c04080b30e8a06d43ee840f08fe07ec1b0814a915f488459a943508922ebc6f088af174904362248fe7021a51e46ee48af97761c8c50a843317da0bb44574bed9fce2cda5a3cfe7153a0c5459bce470d912cd66c6922108923f9ca3e907696432944665843920611d86a3e9160895b1d842564aa78b8a17b24c7c24d219d1d1e00d800b043e1d1a083c107131e0ba23a7c4870e9d2a963648d8092c311ec0a180e482d7155c0b5950b11de2582551c1f715430124402479186321e4254fc4d1148527b623f8f87233203923f2c0350fca4a7a089c15902263a0241fc83f06d60d94590483f94fa0d7c540412b907e04aa422c9ed108a2cd254ec5270b92438a54dd2b11231265643189951f292a663258dcc952f256446042f185e22cda549c7270d550b6616c8940914f2efc5c28167141e229c5c047d99e061f62548cf6f1f05173650e85cd0e3502ae0b880ab0291014e0c0805294f70c145994a1783221d8a4f8c037023112a6254818485c30b8477748e38e2a591421848b785aa17aa2c2cedf0b090b562a8855901a20b543138557116e00dc90f88e30a1e057475989d78d923dfa471c6c925fe0e0443a8cc0916f0b5407985510ab203442ab86c9116e4bcc43a88d1168d22de06881d107011c1643a88d085ab15442ac80d10aae05de3648f8081a3045c06885510aae15640bb8705116e567416a48b782ee1f5c06886270c4215642ab852108d6125424b88b700ee070c047894b00c603a47568155102522de2ab85510a42147445b95df10ea56347ce84a5280d22de836906907b640ca0bbc0d10aa2155c2ac88b7092e524424a846b0c2214742678f5d0b0a05dc5c18a0f21b2563403f91bd280e129c0a684231f2105de308846b1eba16140bb8a7a916f03442a885570ab2567426782d5987205deac68449237903462a885570ab21884313817703e6148428e89d70cfe0a548e58f290526006c00a80d121360e341d2831505aa22dc714832723f2238c054842311d522de0e1938910ea22dc7fe8e96916f2e1c50b814d00fe22da4ebc5510aae15643108627061205de3088521041a045c4eb89f113a2003414a8297071e595416b81770656058443a95ac93e3045c10686111eba5674267858513e22a3e53d8b8293e31474ac689f117da56f253dc081145127c6ac68593280e37740b345859d463a7c1ed858493af045c10689d72b3a133c5808a0101023a4c7518e5927ce39aa4ebc9d1022e148429d8f5d2b3a275cac690d9237a108c16ac2d51665275e59194171ee52746290851d20b234da4d8c47f1e2923a601c81fd25211d5e8e593af26b116fe00789d08a6f4d34b1244cb9f363fbc14b44158a1a143c398844a87bf240c225414d829a2a741d68a98829b27c420a8aa3088a2a4429b83df154a132c0a68a97082a2a8c2df858d153116fe17e905a8a6f0f7c552814d152e105455189f10316160c54882fd1362561438187b91072399c55343df8a6e0f7c53d8415154622840a68a970e5227c40c58a9105de21d454995e72c061ef43a48c0c8a6f0534265838110ea4132265c4cb13e2053454b818b082a2a8c2878aa709f617644eb44cb85da132c3968aa4899727c40a68a970316105455195850f7620845538a99088e16342ec8618882b14d44f8814d152e062c39893c9154e2a642878a9b09d213ec04d922f15421d0c36883e30fc21ffc2658415089a0ec41d98d17153d0f7e0a68a9705f62a420a6c14d26061a7c53d8a990b264d84a5b88e9154e13a4550871f0da20f7c25d8a9f0a6e2a8c2ec95bf103a20643ab86ec8a6f29ec9e4804f15362a3c1f185370b7e2a4a1efca9914f6339c9e4804f15362a3c1f183df0a6e) (ReplayFast.packedGroup 6 0xe2c3f2862303a21f5cb1182c31bc20e949c183610daa1cccb2a838b1f32089c197871b0ae204140278fec86c3378416a81672caa2df43438b910e3e0e94161938324f2013c91886fb16e6404c80886e3279234c45c24227844e08ac4e9920685ab4a940e881170e66488431183a52caa1c346f0838b0e66488431189c1099d0b0e7f383610d8207443eb83a5232a37843999655071618443198957022e045400688590c86059c33387e52b3a161438c8b3b05aa0b0c9e687170b2610a45c142d585aa1d9a38cc611232a56742c282d506fe20ec09e87190ecf2a742f64719ab3a4f3440687170b261a8c64e8d7c8e2f40ac37d900e8ccf0744b2a87d7074a0d8436087331bc20e2c4ab8117001a2164321836f19f2199a321d195099d0d8636083a51bc21ccc3eb96550716255c1b08b2316b22d6c36c865f16760dbc0478ff31d4d0d861b08de10d820e2c399895703a21f5c1d291952caa190c386c00d10b10d866f086c107161ccc4ab83a503a2045cace8361164d1b664938b228d831884910467f9d06053403f89fe8ccf59546f0866702ce175c5638a29182e310485987668ccf1f5c1bf83a5031a37840b382570b260f5cac68f0b2b79190e08b84ce8bcf20fc5a68b3106ba2a32161c5c9049a0b0c7f645c3959a391a1e3c4b1095e15ec1e3452d806a0c5402d4429945201f455a43c188d63bea0b6c609085215cc0b695ff1b0d05b676d8609085200d421680a10d9a15cc1eb83c10a5a009405c897b00ee04f42b995a912b225a4074818502da109c3f145b9a8121344297940d299513fe034800f006a2a5c63044d7853a412a1f2c41b1a350d5e0478e968693523cae3405183760654a07804d00a22302173c18105ce24da16dc4091fe90a8681e907105424132159c2b305b50c0e2588ee320a90a9e153829b0566412a0c1c34106921b6433f41598efe017602e8d79030647540ac8fe30305056612a835680bb0c0c0cf80770cce056402e838d0e1a0e3c38b8dc90a1e056c0478e71298e117c5ce83e5275a059c3538db086070c0c386850f04ae47541ab43e59c06412c0ca8dfb059236920c1c70d0a1d056638c870d02b218b40c18117032a06ec10082551ca1060e0ac805d28561c341c7871707161b0c81241598e1a060c0ac803b1fce0234034835682b307f47f3815906af36ec1fd8dd282b32184a12815904b5017602e92a521b20174774838f07164f8c2558db080bb017438681838a1e06348d7405d830601749f4838f0faa06541c683031b6236746d78db306360b244f58b92830707fc0c14303871605641c04183832a06ec08b820080bb0784117805d091e0d5c6e483db030632947078997038b01a47854183845e078402e8dc906ae0f3c246848f03061c5c25880f31b1631844c9405d822e06540dd82010e1a143c2a981e1045e35e43f3876f0f4a1dac3e6838f0faa06540e2815b23aa135c93491af04b601747f3844b0bca35fc28184110b721a7c26483e51be60c0c6ef44d78e1a144a1abc46b21950d3e0b38c1305ee30d21a4c33b245a0a3414fc53903a7074c814422381ca49949ec4221862a07f43644209a89a271c0b0416da1921cf479a4047869e011c0b641a9800e0de20b6cc3517220d24612404796fe0d5c1b18c14800f0e3409682092cb2011c003816d26fa046469d925b0d721b040d492a5025a0e34006929f031a14cc2d88035052a0584b2384d70b863e64ace84cf170e4d0c34441a9801e21443008603031a02a20b6c209000e596409681150e8226bc0b683430e5a26120b6c209000e04544d79659008e21a43a68181001e2b040b6800b00b206a47f3859f0b4a22bc34441a98b6209ec114416d8412001c08a874d158226bc023800f12b201cc1118c772b621a22003c04704121afc08c874d23d604146c5965910d203fc0c086bb0c86154c2c1812d071a003c34f8f75275633c4970816d1b6e19f42308fd9158208840f080590b563d744ac88c70bce01740398007053e3b9c2378ef1031e26242a481a90ede1e94181847f1e550a7e27f829f18a628b461593b517b513fe5d88c39195631d4177886e844314cc0c686030451011e1049659071a05ac08c94a50d92486c0c08047020a08843a68ac109fe0dc4103872b1b5a0c9cb17868d133a0164a0381dd11e619cc472862c91e7046498080ff020a391c6db89a922ee3b9c5d88c3919ba177c47949a985e20eb453a8f8f1362078c0f48bb4933b08240b581192cb21b2490d818104421d34a5284ff0e56003c4ac8223114a18b24c4c9b1056a0a742368f488e9b003c1b99647249a021c4ac44ff841259640b586c9243604640c082211582081c22a9301068a51741b88105294a1d3402c88a904f6594c91f958d25c21a0c27f905d272a213c7fb48a993521a223a6c20902d60464b2c86c9243606041108ac1040e1154007895900e61a22110c12d115105ae3968a15062a05ac09689892ba20d0c08a937d133a0824b2c8a6100d606c409e800f0d862cac4ed95cb0aba25dc1108ef50846133cace958d0e9a146c1928e1e965704b41a19365041d2676a47872b0d861a3434595c727660344472416b942a2624104811526fa04b41c6800f0d6e1af4595816109ae0d0c4ce945b02d62cdc3388d8d2ba52cde72395d289af01ac2e6416b871a082450a816b062a))) (q (q (ReplayFast.packedGroup 6 0xb5c3c3832705220a3c258830d060a594c1ac8f19162e07947dc8fa91f5e1a8c6704359986e28a40b38c270136165c4e586f8863b065464d9023022e133c18e8359045e085c12681952046045c0078de30aba42da1acca2903ce06548118115022e2e0c30394bd00fa276cace8324863b084c54741e7832a408c08b8e1f1e7506560f0819503ce0ae6987852103623ba401c800d0d8209d438a870b291e540410988c3063908661fd905083cf078401c81950362487c948800d04ea091c1098e692b1a3eea0cac1e10362120c1ba819504a2094c0f386c90432495493e81e1243e18fa10cc05d03c206dc290825304a252ac06491a5166a15b20f3c1e100720864219819509060dd40f391810a421b24485959d057229ac600809906b20a5c07f811886b30dbc65d8d0d1c02185215cd29121a108660ca825304a210120cac48306ea1b0c1ba81e11cd2120c01c821924061b2448583590a363a3c0ca421983c20dd424186c912160ae410c8195832a059a10cc05d0192468412f833304310ae6241837505711b0e0ac82b98572275a28dc00f1d69120e0f093d083cf07840f3905f1e5a40ec27092912b190df602e8689149a10121bac05d261e14840f081171dd256740d891a1022a0bb401c800f031a4a44006805b253e5634022837d0906378453d851b1766125c24a846909aa4e4c1ba8ee2890701740f08039253e0034948930f0a423ba4176848308d24d4c45d8316890700e40cf81e119b229445f88cab03160264ac287290f72581c3bd8433090607b4aed948f17650df6ac6959d003e4ecc317933d086611a4528923517e232ac04c96070df21c74361837c8e67171c38cca4d1ab91c5e09e873c8b7b25dc2cec01f062d07be0f789d12301065e2369432830701742a98fe72a9a558c2e291911eb5042e71f919d24c500fe93d864b0faa00fc0858691242900fe32593db24f647b401f855b032e20cc0c1456581921cfa2a7c05d124619e21c8c6250fe50b0e02e82c2871f0e3c1c88c0706ca304a1c8c36b06ba31ca1c7cac5155e0d7c565438d89e21b4409081890f7a1edc3ae87b31032052459784010a9d0e2e544807d16190d564b6859c8643084c19d817d06a90a9e02b805910650a86a6386cd04c5065615382a081d3423c2b2907280bb01746d8838d0b060e3c1c585bd27c612aa02ec38d0b060e440ca89e501d2184402e85eb1cf5065603b871680bb08bc02e8e7b08be1844074c195071a15042c183911af207943f3876d0e764364190405d871a160c03b805d072203a22ded62707190e460fc85bc871b373c3bf878b0e660e341c88d2507fa36eca11871904b11e2e3c58dcf0f32349402e89d48f330ff42038dbb1bee37023c5ce7b00ee017438c80e88eff01dc02e92a501d11d9e02b805900491cce3998dcf0efe01dc2038e7b1b8218943b3477f9a4a26ec07447339b9e017469287331ba63f9c3b3c3fd0fe636ea399c05d1cf11c669528dce8e2f01740744713a8ce1b2a386c6290c46270237dc0bf173d1b8e24389bf090a456224dd443093639f43f643a7817200921b0d29101d508ee39983608183410c5d540b590361d643cc91d280470e9c05a8023129e08ec06046c1918a016a358c4332b96059a26ec5490fe21fac3b9882b09ba06aa336c0c925fe4f6c0ae87a913463732333c15b244e1cfa26ec5df2b3511de1fd908282d30b042a2863b08ee05a43f887eb0ee620ac336882282ff05fc26e46439fce2292089c05d022503462f180d08c67150470b460f814e1f622fdc05d234d15ae398856a85af1c5416b40538e2a014a1dfc697077d01360268ebc851f1c4c14741dd8bc6117a0ebc1dd0a52066428e88b503ad0dd61ba887c8b27172c307458590c63062098c38d026115c600788be8a5714bc75742a5868a0a92288c511077110a62228439199d106627d93a8870b1a3436541df8e5a1b2c7be81de86c318cc7f386308247048c4824219843215b216ac2ed255e12aa161d2070451022e1318874803f07443eb82c3003e3bdc399926f022a0e94300808b031a0276a97868881170e2ca7080351dea3e14045401f86c233e4214801f071601ee08290e4803f59543eb8733074a378416a836106de33e42c284290496007c0b382c3068a0e2c2b593830daa15c404e850700f617c4318871b0866489c37094b722c6255484d8c57070a306a04ed0d31652307462d8c0f17ba0274622401f8c06007c871407bacaa0b546f0816721a60d8467c87d706de160c16181d105da0e94399804f0ad614ac20c8593165230746078a2f188a10f403d45938e3e12ec3588835278a2c7c60287af17a510666098a3718b610646264585874a4e0c93c4429885210cc1b08cf90fae0dbc6f082d5068a0e94b2a804f089248c42c9838515862cc46098a370b0a2f8a2c9cbd3163e2ac46028a250b0b06f403f8e84870b059c38f83850da616145928a01163a29f4589850901261a1c2fd941e8b0b161403d8a23155e026c03f811f09f23b0a2c2ca2b156e2f6427c809900fe047c761407b8b0a287c554809b030e01fc03d45858f16059a295cb231882302461b8c170f162f5a214c3a505861ccc31885fd0bfe470c1b08de103a20e2c2d9855504ba0224295436185860e9439987d703a20e2cb118361085218c43f28f99022a181a214c7d7074a) (ReplayFast.packedGroup 6 0x304020803503c2003413a9291032a02fc42195b307b6079c01883af0f961dcc3e187390efa56b404681931f0e3e2c7d483b90822346c7d585c104220eac18c831b0c6e132c7d140c180ba07840ca9023006a4a7c05f88b900823bac12d936b0812055477240bf80ba065481188b9006a079cad98115001e210c1ed80bf027a3e1439e8045074d02fe02e819521ce408a046cfff03ca3e4a020c05d032a0784060808d00823f5c12587e480830174020816b032a408cad9808d0d46030401a81e7090202fc08a898d1dd61bac334882f24220c74072408d818200d40ca808d2b5a050c4c690aa811b01740ca80c1006a408c044808c8287079c0ca8fb5005e01040b580bf047e09948e040c180ba079c0ca8c9b0052408cad9804102d6120404480c1028606ac894824d051e500c18c8d931cc906ae0ca90232b66079c020816b090202fc4ed81ab1f6a42ac6909046835700a42408eeb0d46059c18981ab1f46088c3c88d92835707941208f4282d706547dc8f512159050e0ca8c9b03ce56b40a080bf0082408cad981170f62567419280e507b6465c8568fb5047a1dbc41140d7ab1a35f2060c195193602fc02081e703c2408cad9917501ae56b40a0816b028603020b5c05d022e472c8fb830d060a0ccc9358167156652e44f98727012a581c21983d71569050e0a08115022e0c0c0a1926b15762ad425b84951571050e02e85c90112500c116800d05ae0a5c329859708bd035e02e8195204602243c3832701820934a0140c183ce065464d8029017e0104ad989db01ae0304856909728f620b2060c1e52026030480440d79f6a3ee47d780c18d462bba05fc05d0082065481180892b66045c78c8845162e133c0f283db064e02fc64d828f2252508c77584011f5502fe01a808d84960232020c1e1032a408c0f380412b5a035c0b580bf054a192c0608143006a06aa18ec13d134d06ae02e800d253e0ccc14b4143aaf2098a060c05d01120c7205fc1e7018200bc05f40c180ba05ac06b8195008256b4811808903ce56cc08b8fb503560d649b683db0286326c0608141108205321acc19502d63ed40d5804103c256cc1ac8263006a050c1ea92911f51050e0ca95ad00ba00d40f09291253e079c0ca95b308fe0c94ad181431f5e3b94244846286b3065406b816b1f6a06ac02095ad03ce56cc9b78c9b028211fc1ed83248357162c0b340bf80ba02fc06b8195008256b4811808903ca0d6442181aa86b308bc11f936d215506ae0ca80412b5a06ac132c77124221f240f381952b6611fc4f68ec901ce0504ac680b9183e326a05fc05d02d6035c0ca80412b5a408c04481e72b663e2c807802f0a860aec1ac81ab0ee248444b082651dca02fc80484890cf10d66117823f26da4042132c1e7032a3e2c15d802f06b256ca0b5c05d01ae065402095ad03c2408c04481e72b6604549f983131e420b0c116822f02d60c8415282651f16403c800802f0a8606ac05e877124220d6623f80e68643192c4a24265854a0e3c0de8153aa622f5206bd34d01ae054c30193a082a701740f081952046035c18993f30d7a0104ad6808904f62314b17817d001a14b474d829506a20c8443a40d7832a0104ad681e703c2408cad9884308fe054c28e855701ae0a940b39201062e3b2c7a6870f0e2a4ecc85d827b2b1a05f49298325041e02f409e8ad10b1e411a06bc1530a4214740ca81e1204656cc0f3804101ae11fc42195ad04ca0c144a24265822a0c5c132867909120c0c85d958d06b2084caef4359a53a0d4405c871684cb01741388ec082a750e40ca80412046078400792011a963d9206bc04104ca06540f090232b66079c772847b2b5a050c0068843006a045408b800f183e243c25180d72b1a1c2c290832507460a940a98a4084cb065424140db8816326a06bc4a301b61c54385864b07463b2a020c19503c2099406b824b06fa4d341098041001a4a742498ee5032a078481181152b1a012c1e58359062d124e33c8489046656321bec05d032a035c125824d2046099404481150926352c116887929720df477a4493832a035c12584839936102c77240d780ba09940ca90230112035c18ecd4b0451035e1328d4b00ba09940ca902303c20224115832701ae120c384839f1d95035e02e8265032a408c33c808904560c9c9a68115063a05f430381170912035c251803504665634020448380ba07840ca9023022a181c0448a1d0e360c7413281170cf2124c241838126d60c14020864d2b19120e02e817d0fca058a18ec05d0c0e09ec4cc426580ba06548118089022a1af435b8f2104ca0b0c30385cd04f5099602e819520460c4c13294b9065a0dec0ab93a884cb01740ca902301121af41328ef52c5223bc212851284cb017435e8f210626084c138962f11de1b84ab6837a80830a3c18e81951936408c08b8041003e11541328ed106eb1034775426584ca06540f3867906b23b9424488432b4621ec929435989d24d82132c46b0cf1010602e828f063a065464d81e7005209940f090232b66045408b800f062e3b2c1638f4d27461c2438a86950b8642ec316884308fe0ebc3e18775008251ec7688bc2808307840208f70863b0654811864b064e0a4c14b830d060a02e40f3867706f619e429d813d08d61cf2147d34d032a078481195b3022a045c8ba800d063a)) (q (ReplayFast.packedGroup 6 0x2c46f08beb18061c8c510818b01222fc458c80b101ca160c1a5839d0f721ef45ed877b0e9207b40f58907033e06ec5fc93f307320efc006829504d50efe299868b1ced0e6635a89b90aa61aec3238801068d0d2e0488beb077e2c62072c09117b62fac58c8bf101620bec0728dad17fe164482d40e5ac6245da048c09116ea02c45108c032b9610cc0728bff074a4f245f58fe117f1039605893a909d2572c219872d16ea2fc451086110bb60394555808f00fa0db407a834b104a160c7e1434b8d9617acb1894d281cb02c49d484e92b9610cc510800717ce0e640409669109502460588091069603945ff434b944202c46f08beb03161cb49d484e906962aac003956d1056300c5fe85d91bcd0d2e0588de117d60d2c601443d820a27c40c943bf85f62f6a1a5cbe1144104ce3f180b681630d2c60080b10266007c225434b980202c45f5872714422fe404d8bf1087a203cb03413397e247c49108beb101e200a058cbf11802288440993c917fe1c94223858d01622fac0c581330a1a13a460185d917c21864555881d104e13f440c87bf17fa0e7436886a70dd904ce6008bf110264f2425d8bfb020a0efc0998b190b6a4ad4020413398022fc440984bb17f628840588beb03164f245ff858d088e1c9409982ed123214c45ed87b90e0620e47338c02826720b45f581052aaa2884048811900b2015c06c84af084606140c9811b054e04cc555834b17fa13bc3bb44af820a12bc3578430816330045f88813279212ec5fd8105012247c49b0882d01620c3c90987b1006e028421186af021102c66008bf117fe16345108447163216d423b95bf104a1d24add80b0905b041420d841f1ac20612415d08517d5204e4098823a7922ffa409cbf110262fac98186110b6a3f44600481394422fc42238c01190e203e17e8bda8053160c01446558caa06121afc35f06b60d8c62b435f978a0d7c5c3457d8e424e6a265c4cb0af90c0e629941b1a110aae1818166815f24d4a3282ab015d200e5f58bff17f2104c51047f1987231d466d8cab1996335c66c8c970d0e1c9c40741e5ab0e2c9203dce571caa0794731405d80ba01ea2dcc05d0b71089e02e82268e270174389470d80ba1c323f2c05d29710b8602e82e089ff017427f479380ba1e4a3f1c05d1acd12a602e84a8821b0174086412b80ba04aa3ecc05d25410b6602e82d8895b0174256420580ba08123ebc05d0fc91ec602e8a1689cf017427347af80ba3b3218fc05d063d1ea602e88ca8f4b0174494433580ba0cd23ccc05d21d90cae02e832a8f230174680478b80ba3aaa3c3c05d1e0d134e02e84d282a301740a8477f80ba42f23bec05d1ddd1dd602e8a4c8edb01744bf476980ba230239fc05d136d1cf602e8f968e6701747cf471d80ba251a38dc05d10d51c6602e8f008e2f01747c846fb80ba2bfa375c05d12011b1e02e8f848d87017447b46bd80ba3de2334c05d1e61196e02e92ba8c9b0174724460780ba21322fbc05d12c5031602e80c48b9b01744de45c380ba27022e0c05d12ad162e02e88f88afb0174498456d80ba23ba29dc05d1281138e02e8768899701748b244b180ba233a251c05d0cb5125602e85f681130174044449380ba216a241c05d2c1511ee02e961e88c70174b26429980ba0a620c8c05d0321118602e958888230174a2b440780ba53821eac05d2c690f2e02e962e8787017494f43b980ba51a21d5c05d10250e9e02e91a487470174998437d80ba496a1bac05d23dd0d6602e9190868f017438d418580ba0612199d36908b6138a193c16717062e345c2843b1711008e53880231ee10c764e48bb086372edc03e8ae68607314c627843b18850b5e8168b07160a2c045818347269d0a3e02e81f7001a0a5ca2b81db0a650a3601b92fe835306a41c0427587b655d2132d25f061a1a4439693a92c1a59643638f7d051a123c4dc423fa0de103474b423da2f22f8458a422d987e3b645a242238e1e24aa108c05d12c9079e02e90e6839f0c3c6f0801f0b6905ae005801b02d507362f085e30c06003c10992e923f205f40e78539134a193c23041ab8b92065645b85ec8327017444d416b839a128a0a1c731111505062be86ca81cb16ac73f40db8bc617843958fe7001e264205fc41b0785023602e8199127216f438d40518082078404690832b7a0fe48528051100902367da804103c2023485580bf26ce384c75190ad081642940728f3b1e32036a072c05d0b8e04446b3871881b73ed40198487031a171c737947109921bec84b40bf80ba01242e38199045e0634a2a800d00b635744c08037083e3a8c79d840b214a3e34a3894b92bae563482d82b512910236421804103c210342048ea3214a014403491d51aae3cec268909700d21b34785813d2b1a200a020c05d032a408c014808d215610342048c9b1dca22e483d8040811b06540f0818d0082023477280db00ba095c3f2408d80ba06540f09023031a0104b198c9b0052045420395bd0e6640da020c1952b66079c0148fb5008256b48ae82bb13da04f40a086cd193500a60f381952b66023464d8029017e210c1ed83af0f8e1fec07283db098d03960f08195204656cc0468c9b06ea003c34f86a302d6155ca1c8d4b1eca030600f874a817f079c0ca847f2b6502360f381952b6611fc02e8195204622e401a94e500ba) (q (ReplayFast.packedGroup 6 0x388c07f844b0556144c8b88c8e81ff003c12f82591fce17842f18abd22ee24bc56440678cf2388c77e8fc9114614f40338fe701d653ca033cadf1dfa112c6c39615223e049a013c00f02464e8200cc01303020464007804512d21f8c071815d240603c402d84fd01da14048d8815b0142009c00c95df00ce572c9d085ab0d9217dc77e40678cf2228a00cc0130302046402280e302ba480c078805b01da14040508e23003219e403380471b85019e009804503020464078805b01c6057400780110142237c0be937b10124c8c0e3870f0e0e194c6d392ab0a260a7c2b488b70ab9009e0718013030204640ae9203008a03c402d815b001e004405088df01da388c2808b210032370c023835f26f620246568ba70e1e4aac1184019800e4e842d5804701d5004e0718013025204640bd801902c203fc3a6802700b6487c07681011c46040c27e850108c2003c0338151024619e416a94f320bd05461a280e309fa14049d087f10cf2426a07fc0e3002604a408c801902a2009c02d921f01da0404711810309fa140423080671642426c77381b901fe0c2c9d040ff989638b444e90e880cf0f34ac6844b034a1894754401982a2038c009802700b604a408c80ff001e009490f80ed0202388c08184fd0a021184274815f09fe021403381630866142c22581731fce363406988b706d25634509801882e71e840b981a5164218b4ae994a52bae3b9ca4186a913b905ce3d081a52b19058e91085eb0fd105460718013004e04a408c80ff001e0094080815100ce518494b930682a3040407184fd12a2004c094811901fe003c0138025020625c410a81510a16112c0d58603231a21a431641518202038c27e8951004e003c0098129023225c40bd816124424d94466402781c6040400981290232040c0bd84fd0016016401a83ef02c2009c4f1850b0896463494b886910a62b3c50e402781c6004c094811902f600d40b08345020213f400583ef00720164013921f01da388c081850108c24f340a8922102c618943444163ab1a408c5a88b4f16a62d145aa8a072b7a560c2378ef109721bf46a8415181c613f400583ef006a112c4f1410181c6004c0948119020605ec27e850101da11849e481010016016401a803902c2213c0a88a4326ca58a4029842b0a160d1c302953b2a51054627e884f243e14040a880530856142c42f825d1eaa1ccc0bb4151a79a0fcc7378ef30a4e16c412e8173280e56340b14101a792038c00980ed0202144c215870b09fe10bca038d87080904beac68683031e428483c904909364262080c0e30a16004c094811901fe003c01293c909fa14040768101000e1cf40ba812f23c205440bfca430d11058e341818e82a3038c0098129023203fc00780252792142c080800709fa03b439e850102ea04bc4b883eb02f6058402d837904ba003c9528221035e256c365412f82be02141d0804720de370c341410181c6142c0098129023203fc0078025020605ec27e850101da118407d909b0202057c27f808500ce0e843078ac90f522194023904c8203038c28591e101c6004c094811902f6058427e850101da118407d909b2792040c0078ac9020225c49b28eb682034f240718013025213f428080ed08c203ec84d811902062b24285957124fa361c76b85eb0e9a1a740bf4013801e0024009810102a2223a071c00f0a1e4d849d484150e121c2c07180a102c60024009804b0202015c024837d111e10c442b814f025e1e4431f8dec82c7105407180a10a1e1c2c3839361001e10f409481190c6a040c07f9245006a26040128431010a019ca0385291a2904a600780f10222064a050c00f030201140508f2281c710549d4850d2c9604f40078117025205f402280a1083e058c01a87d9021a00940f081f903fe117c11780b92b523fa4548802f298a1dbc8cb80e308d619e43714129822a045c28684152752592c3f28129025e068c20d916b0f22290c9db851f0a5e184c326930f0cea0f040f58bb3037e2f420f5c00f00b2015c0c941bf841a1b1c12d41a3822a1434287870b082a592c21881a3006a1d2c77041a3801e108c025819282ff0d1c38c83eb0dc105d67aa8ed706aa1b243f9843081db13f4280800f020a1d8c07680f1032201144d183c71b2214a434994f681f7140433c40e5830e21da06ec5f7132102c67ed88b2812f19646b540918162288404882ed06262fac5ed818b012e0e541a2835b01ba2dd204bcbf1144202c4048831516322f6c1868be506262fac17687bd0e92241c5fc88230f7620843dc879d0ef6111c2c887290c32581c30e81ed03d615240ba80970e0616ec0d182cf01f60a140df40dd944202c4048831317d6062c5ed831516320bb45f880e5000e2aac1ae83950f7a1d244838bf901ba17c43008bff088e565206ecbf1144202c4048831317d60c5458c818b05da2f6c072800715560d741ca87bd0e92241c5fc830d279a05fc06e86b9008105fe18a837d078614b43cd803908be098a06ec0b101222f6c1898beb01ca001c555835d022e3cbc08a872d02722ff40be80b1000e2aac0488bdb01ba28841898beb03160bb41ae83950f6e20643dc879d06320c345f2817f2942300c5fd88871b264d2a072ca21016202441898beb03162f6c1868be505da2f9c8428281072a1ee43ce934b17f62b548fb903c8123) (ReplayFast.packedGroup 6 0x4e1c0548d1700d902a60548916817f349c0168e391bd6391472780c308da4a240ab406d8a12141c67783ad1999002e48b80690faa02fc0058069270e1424283806d233a3332036c069270e1414283841f083612d466f84d90f59002e48b80690faa4f8405f85050a0e002c9d7806d033a337a005c0690faa4f8407f800a8327349c206840b1c9903fe03485050a0e123c24693af233a337a05fc0690faa245c6938193034612348ce80bf01fd068e034803727c24bfc003867880db14242828507233a33da005c1a3001601b454c92fe8347192c3ea92370d36043c0d1841b0965068e1f88a630d85067620d84b48327192c0ce848f006e19b20c7c48d1b5106062068d2682ff1c1c1994175883602a602580a882e7155ca0041698a0a13ec572807f14a9058e2568d111895057628a8a730fed030e32080c308b1055e1ed8541075d05461ed85411aaa2bc2091c54107b6475c1d7410187a20402071c5570c4a558c07141018202511a071c6250946148c06bc5c506b101a60718dd91d620574071815100d205646b6406981ae038c72689171bb200c41fd8e1d00d23c2c70681231c962a8c6cc81610e721f0c3a783cf1c79054648b80d702c600c420481511c9e39140ab8e1506460fe471241519bb200c420480d702a239120b1c15d02b2354a0aec0e302ba035c6a384091a8104b62848507079e13043fb87fb0e721f1c09640e381c6049c6de80d707f63752093c00918c103b60ac8d6881c7245c0ae80d71bb2351c0718d190062121c1fd8d351a7a03b46a1812709a22a7cab8940d1a460c8c0b18d331a3a0f3c11a86a082c715540ae850511d207f49878d33157a17a41e78d1f04fa31e45aa81bd17e5049e0ae8dd91a3200c42438d3d01da350c06b8d470a0a34e469f8169079e34744748d3281c705740938d1d1a7a05746ec847d02c634e406b8d470a8a045c69686a7056e05cc3e3881107f619ac0718d3482e705746ec803308fa03b46a180d71a8e245c1fd8ec91a6a0f3c1918d3282c700cc0ae80d71a8e37642398cf309ba0adc08b8d2c824f05740b18d3902ba37649528d431a7a11cc67987ed0ff2141c093416382ba05cc0b18d3482e7245c2688d032ae2142c1ea416382ba035c1fd8d4682bb10340ae41618a12141c1de415d81ae37520abcdd908fa141c1e791d70751054623e80ec825f17242f6412d80020eda094c6212a1503b628380ec824f1a8c1ed84be81ff102c71e83cf1c19035e06b8dd91a4e03fc6e5412387a20ea4080d1bf171503fe48b8507005a11f41fe8dbd07223744076c3db0cde0ea2071c6371a05035e07682551af6376412b8db5057a245c4738d9f045e038c06b8dd1059615443b587cd00c250046de40fb8e5a01e2078c1590ec503b62f580e391ce376448b86251b3e374406b80e18012023a06bc25504ae35ec6da80330ea21dac39c87cd00c236f41f28db901730f445c540a9a7fe142c2c540a1880e02842318fc70cb5028627e84d5281e120a033d219267a1cb49d484e32b95008e10d82608027279c560902c8023062caf1400980ce004c0048011022e038c27e85012926008c9e4801f008e0de405080fb19e24b8413283150d7e0824a1b93fb00820b5a050d49318be21145c38c5718a2310c4f08c2a80470044004949300ce004c08a811701c61404050815f0e2e0de48f883132936484c4368305089606343c580a7084608940118e9881430044004949300ce004c08b80e309fa140490080470142298c07d8cf10a26099435f93a10a9e4fecaaa84250842562c09740a198be21140544067802600240088115022e038c27e8501000e04b49be810d02c20dc41a294930cf2019c05081ff2b3a02a42678f191ed60c72054cc2b18ae31445168ddb1be102862da959d176651ec78c8b8680cf0434910940d0d11004e0048011022e038c280800f1b1a17aca1a964924421cc4310862501a2007c2fb8c330bda12c455388e5002604b41a189c511d6001c34e4013808e0de429580eb21450026008811701c613f4280800f045e004c00680672c8e028400480390152117c0ee92210e62007c31085e10c4a118c208854f1322415439e8e988153038c05080390026019c12e80e30026019c27e817e8143004408b80e30026019cb23805b078601240ab80a1261e147c8d092a50572397412f40a181c6004c1e1815700b6011402480670022045c050845f231a0afa050c0e300260f0c0ab826300cf00d40aa83c2802708bc0088115022e038c27e8501027a003c18a81f900b207fc0f5867900264f244d1845f01720064521806702be1fa4422842301ad019e47e8e7501c2113a00ccda304b9004e071850100220c5433c811503d60c240f981ff00ae07e4117811709fa004c0af8373003202a446f801b04ba3dec14892210e62188423183c71c463a6200cc951003247e47bd401984e2263c013844b1db5004e008811503d6025402b800f00b225ec0718501062a0c2418781f303f2045c0b084830026084c00c40278e6218b200cc679108a19e41768019123a30e462b8c2b0886185200ccc5f075a3eea009c25b23f2117a008c0e309fa140400780ed0026060402280a10232004446f80f102b605744b491b100b6480c3f18019004e019c07f83ad0cf2207a07fc679240603fc66d8c3919562e8c66e40ffa406))))) (q (q (q (ReplayFast.packedGroup 6 0x68e395862d21c617243388990833b0e0445e819384e60d5a0c0ce290652132a0bfc63d055a56420b9d06d20ce40f4166906882d3006431741638dba486a0b0c6ff2b49057e13f875482bb3fec0dd804082b7560c7138ea882a301fc008414f88ca535c8e54147820650f20a0c6a3005e0b04439932d0ede14644088d72816f003c08292190232012c0c680b6827f11ac375909a824f1a242c9840482130194005801911a60c5403241018012079a050c50326c101960c68064810f01142184085842e0b9200cc13f020200640428731239a489c2d585c302b21eba042c13f0e6200648e6805c8033049c09f8fe70e62169c080856b01c2592c0fe85a1034a0174007815502be056c00c8995010e021424a87690eda04240268217014104feb2587310b563f9c2d0856b080a1a243118fe527fe0d1c09f84fb07da503429787ad07561a7209fc127034a04fc2688798824f3f9c3d081271d5104fe2d081a52c92345a080cfe70e16188c3008100825b1cc427d86688253003c1bc822328e9048e20f8ef4821b0ad47ac41018c6254743f440ffa0923edc1548f3c800300041c440ed800216da071c03313bd036e0e482a505463c2205ccbbf017209945ca8b0705de2c0a067c4cf05a6225a05ccb8116022efc17a826516f902a69958632814726b40b8889480d30f1c1e2400b9fce002c03488ac801701a403085570d7e028c12782572b8e1eac2ff8d1b0ec248042ff800f00160fda051c0610e561adc23d889c80db11b4833406980d2188403084930e5601b435b81e712fa1f62036c159003e01844738069067e189431084930aae1cac007806d006a4a440518041100e4fcc4b9808f03862a9c003810d2b1a1df42fb89fd1a2a11ac58440a380d218943958141256901b6395827923f2028c1024069801e01a42f083150c8501a69fc81c3028e188401a88e7127e14b4185406181b6018431281470a5a1b22030cfe70691002e7dd83691481000e2a983cb0a7100066e5806d0002000c48a400180c201b4005800100d207140018d8f0152483a001c00308fe00c4283812281530184036800b1b1e388412a83fb1c9d0186036800308fe01841ed8dd080db00040058035000603649488d8b020a34ea000c0011b71019600486cc8007002c03480030c92354c246923700ca002c01d8069091a003c06580bf0049000e2828507019e359423680a91ae20f6c03684c100062bcc3fb40a9827e00046ad85730646362c6af8ad507f636246ba40618a0e0182036c50708da130428285070fee1fec3f587c708a2145c1d74061a3ae3b22000c001019e354a002c6a903d24ec2000c06d0002002c0548e331222390405c81010fa211ac24287db000a0fec0308e4511ce36aa054c5090a0e0f3c23f84c102ba04b2036c06900da02a432480e312263f9c06bc73701ad038e03480a90c92002c0718fe701da095c43180d79b0e25b42a9961501ae14e2076c553025237fc37d83592c29038e0368e45079e002c2838aa31b3605843e987fb019e35d423f84c0819f056400540a98002371a036c001001601b41fd81271c3101b6036800b076201a432480a901c636dc0678d3b0019038e00580e300cb018c03283aa81c7003c005803500d2154c1d893930f121a3c62540a9801e00d491b85fb016e46b40a79393008a12a2036c00b15460004034846b0912151c204806d1c7a366401883cf0f2a0582036c06d00d235942448d6c80db01a4247848d1c6900160058e3d0b72386a000c5090a0a141c036846d079e0004229845100060012000c5090a0e1fb43f787cf0f8e0ed41db8515000101b6005806900da11d42388d690cce38f2036c06d15e203b4005406d8fda1f3c0b080b90016365c5518e408017349c48b800b00da054407180a901fe35a423a81011c8210341c88e4481ff02a40a880e31a4e00b428485050a0e11b41e780ff08a61144002c0050a2e1e541db40ff82a2038c1e780a908da349c01685090a0e1fb43f787cf0f8e37a41da40a982a2038c034891700da02a40b1800b1aca38cc23f8101079e03fc71b4151922e01b40ba80a881c701a448b806d0152058c0058d27005a356c70480e31c0e11fc0a88e1082c71344a0684e681c7002c6ad847f01c601a407fc553122e02a42858d270a0a03fc66b91cd02d103fe054806d00d2141c27d84d11342058c66a40e380da245c05483db02ea38446938069081a060c70a40a9832601a448b80a900db03fc6e58d2707fa349c0b9891700da05fc27d80690a1206040718cca8303245c0348557001611243a5878700a7014c08c417f922e349c03485050a0e06041fe840d1c4a155c0bf8cfd0bee35fc347878682ff349c0ce83fd081a38940348501030605fc0b4419d9a4e0ff470d41819a4e0ff4036c00b00da357a0bfc3db1c4101b623f8e1a8017349c2848505001205fc0058a5f00fe2bb2005c069001606740bf818100d90676247848d09be222a0bfc00b00d205fc24780fe830319e4033c68f00cd05fe48b84490016349c03483fd081a3d547124173881a389207fcd2707fa102c70e40e387b6038c71040bf80124772005c00b017e064a061c88b0e1205fa05fc00b122e01a4054c5c70a1e155c31385e48017245c03480a9089206040b98069122e02a420e850b07964e1c247800b137202fa054c069091e) (ReplayFast.packedGroup 6 0x426074803b1e6a00fc7d682c12116120432c943304620f340ff80edacae10147f38f1681d300fc7d6803b1e6a422c240905303c61a9c0748873185a1dc41e687fd1b16126426140e9807600fc0f181e118aa15a400185751546564c202403f80763cd48458481006200e4952908f07ae1a8c0ab817f0f8a410439d823503de401c020853e807700ec848840d02b23a7201dc005254a422c01d9093211e1a8c0028e5320ca00fc1599052807f3d04002403b800a394c993803b01d23ba41eb800520ca414c01f904111620a6c60b816724360cf2074d65f000900ee34f803b211e3f9c78f403b800a422c3548ee920a5001608481b9029e3eb41eb8f4b045e001442388fb110605bc8324005807642340a78fad02120f5c76487c50e761f1c40880330372423c8458dbf0bae0014849822b0d4615842b186650aee1b9c37280ec800b045c2ab814f1f5a04241eb81b928663b243e2873b0066423c2a1908b20a608843548005053a0abc0c78037200e15dc2af80e9208241940cc86110192192c22a83e7021500ee0a78fad02120f5c0dc94331d921f2c3b98033211e00ec08b905305060a7484993fd208106e608b8fd4807704241eb814f1f5a3d2c42388fb1106419401d898a829f422ca54847908da4234844825b2952422c236908908f251e48464109a116053c844846d029e42247d6908b0372423408b905303820424849863b0a9a1a9c335882f106200dc3e487731d920a241e681e1252104267d6814f2112422c2a9824f2082089483985731b162b54084424f837242349fe85650809070615b829d212641042a9848f07b106e6274824e829f06e4846814f081242420a7c117029d063e616818f2125053e84581b9211a11e47f385511f5a070412f814f030609e20a7d053185a50cc849829d091a053c820425f8aa23f9c0fb83ba838307841dd8c5483733eb4845848b0372424c12f85511fce52a408b9053056e1a9c13c90b919b609c411781c084f3003c1e6804b291637f43578133085909c684990531f5a0adc85c88810516217212fc7e923aa10120dcc25b0c92122c33d8fe70371096e9c387e884af1924b0d4231a11e3cd48498f2504624584a19424f82b2100a0f1cfd503c63cd211ad0530cb2160c552422b8cb2422ca54822b02ad08c62c1823103e6479c1eb84e1208108c62c18041200e159c1eb908b0e9e08ae3519440844f007482041f18ae604220f1d0531f5a423c13a908a8383002c2f541978382430c86090bf202a0f3c0f18196838307c487d901903c60b240e041f183e2442c80d83cf0e0107c6112901d03c607c2112c3cf28864a24764422187b635dc51a815684371f8c077420d82065212085c96f0ae2042a104c07f01020532102c619248240e20fdc01b0e8e0a5a0f6c551021107ae33c94ed1e7d079e02483bb00064af206bced701ad07660fb949683a713e412289b30f05030e27d80c28393149c28f810880d3108c03441c78886110453c41c5995210e452241c38e622bea0dfc2b709ad05960b28eba83470ac43828166825b280c51c81be821316cc00c85ac81a309cc6c140039fce027c00180d1254a042430188c512d600d4015801927063c9c12e8213068a007c08b89d305da160c18b89c30aa604b40dd826d0fca133cace8167034611a498c8fcb092d068e6158b270e4e56dc1cb412d9fce000c95281090c0623144b58035269a3db412e410980320032068c0030032180c7f386c1006a00e41314003a44203446c5809f00324624015801f0c06231408b8fe7001e10cc314818d100a1b54084812d045627ec77c8f990aea229c00180ce825b027c08484330056006400f8117025a068c22488a68347068c04f81090032180c4628805031a18a48c48fe713ce3e6450e831f2305068e00c8603118a20147f38688825b006431491890c061c34267832b1089042601580190b3a027a068c09f003200ac00f80d10daa318c31480190c0623146b7832310aa14dc05381d9147e089a068c09f0032180c4e98fe710fe12cc94880350809027e00c8603013e00dc360409f80be182c8c687ad10d100ae301800f0e56027c00c859f0b4a04b4015886701a21a4453b88510ba24a5c8fc828f05cd00ae027809f0b3e1694007860306ea1b5c35c88510d7e04b42358fe702120064395869f034646242df804713ce3a5c8388fa7038600ac3ef8203207a47e41d194288387279c74b90711f4e409c01587df066a40f20d1c09f001e180c1ba86b910a204b47f3810900321cac0d1950d0ba220a41bd8263250617320d1d3ab025b027c7f381090b4a167c00c8603001e04b41ba86d70346438c434934d07ea1a220d1c30d025b027c2d2872b0c0603443488a771cee191c33e40d1813e006430188690d8207ec13d409f8e56180c93781c3025a180c007872b24de03443648dad079619cc4c38691013e257c0d140d1825a180cae3872b24de003c06886071e260c540d1415b87b641a2096c12d0e56143a096c72b24de003c2938643062a007c28e89910d1a157c235800b0d3e51e482a96531116427409693d10c22563442195bd02b6165440a84c68387037429385c91a5e438c18a872b24de180c06e8cf10d91037600795c70e56190c06880dc837f282c52582f5147906e635d86b50e6506ae007851d0a4e074a0d2cfc513b1)) (q (ReplayFast.packedGroup 6 0x6cc9098147233e16d40208b0c836728640c380d92ace2e320a7d361020a57f456a848b242501ee082814f0e6a4d8403d95fd15aa22ec909890909a501ee004814d171a037c0a7808f08d628645e68661243e0c3c1828b0d04863cfc8cf85250366082403d4243829e057e08b921e829f002450c8ba9029e2f349d495cb04ca10cc5cd8b8d09d205340c381f105de0e543de820901e9053e5d48a19001205340c38bcf1e6e13dc968865d0f72053c3cb8bcb04862e341c080df05fa057c1624243829a2f3c5d4872303122e841a98b8c82f33f3c0bc949e8473061c03f8128846b0c042c7889f073a1c0c262400b8bd6002c8704161801208e42748235151a13b40b08a86846b08e427c84ef046a2daa11ccafd150a13e45b0423589d208d45468161a6c227bc540818b2752050c286804f151210cc2ec8a8114fa20fc0b086ee846b132427484f9141a08d40c38b3126c22d342f393a90286013c5b782fd220a1ee441c891f16b508de182921e846b2dac0618b6484634b44a6692c2845713e4a688365171d08466488210844f108c2254225803624ea111c0410443242c027421b804616d2108cc31069a3082105c34f1cda0bbc17e8c8a83e30d741ad814c83df1c9481f41e78e0e088a0f1c1e904e9071e34687128383110c21441bf82fa1e920dcc48d04ad06ae18481aa82cb05945bd41b78f262cca0ccc22f082d05fe2238c868157061c05540bb838e41aa030c5e10bc6018400b86c481070474644934c809f2dc40048a8b141606dc587804f16da17745ac844101060db427c8721033203d45af884b29ce059a027c1b7161e0024545808316b205fc0278a0b1636061c221931d01321d140da878110322dc42ef836d09f209141d686f502963b0c2a582c101764f920dbcb7102fe002400f8a0b15162db40c3872102ce0dac0cc8b5f06a64bec5a141998e4200245458a0b030e05fc39a888b16d21764863872e832f1764279818f9e2256920bfc17f00122a2a0bfcb4b16e213e409e90c706ca1c8c505820b02e24b4a09fc449006104ee2758add15f104a62ec857c821b1224ab740f38a820882076c5f5088a026449980b30e92209424e861d0e4a332205fc0bf18de30c41798cc4817f23fc44440b98312062c4f940af880a03b4344408b84d606fc7e08fb880f3008cae5403f868a022a011c72d002e14cc0068433254a002405789b900460bb408b830d062600fc14a84cf145a314c55c8c2b00fe2a6a011c00f002e14cc05789b9031a00343a089af00f229dc011817d0422182a011c0170a660a1c9d489b9032204fc9d48191001a14cc14a89b900124a946f08023145a314c6158ab917c2315a057c017111616c40c683f31e2e1a2201fc3c121363ce445d84e308cd008e057810d1fe20bc200bc019002e0c4c2d2930f061a3f9c0c6800d001e00ac45080230c4600c2011c6b90b4a167c3958375134a2164992825d0252011c11f4017a54a00640118265002e0634006800f1bc200ac01f802b1fce16942cf872b10b222a4094403f8b4a167c39587110bfa26bca94886707b251d2011c0230c46572a011cfe704ba16942cf872b001e1c742fc85d30d11005e7f392a504c6008c00c801700be182c0c6800d04ca21a4395802b28de54a4a758c670529008e9528019002e063401f805f1fce003411c826104ca21a48fc80190db616942cf872b2b96112421986230b0a0a6406d80b9141e2e0411b817e802f045c00c8017135e1694007872b0bf21d0401b805b06fa3f9c0c6800d017e03cc01195cb0892050c5cc813b065a1752011c019022e005c2d281b7017e03cc235803700b601249f989af001a1cac42c800f0bf23f9c948869f0db632540118e97031e4ea424581971f4d008e43a802306a1063e86f8fcd2162090c13340bf806e02fc02d4017803200dc02d837d1fce045c2d2859f0e561ad40c7852f0e361b0c4ae801701e633c20c7c5a50b3e1cac0078867017d05e60df8fce82db1a342cf8580804b268c012817908590296052842702da0f220bfc18b072a1ef43a4922f0f822f620bcc071030905be0018568829f1c8c532892c82171c7c41b86f082131b4c96e817881db460c2e9877481cf039c83440e980ae086a073d04d0d5241b206ac8d10d921e8a05ec3150019021e0258086807f218c1038035111d00ee010860a806303a47d6803f212603542a9803b1e6a00c4864908b0212414c44880ed232e039c2c480bd211241048e5810b079a59146c584a705d207dc0f3410b80763cd4864803101d20424829889101aa00fc84985531f5a03b48cb80e7017a410484585892112472ca1981e118aa15d42b48265000616ba084c0e91f5a035401f90930aa600ec8648f350d7e04243af8226821307c41e640ed8ede0a240f081e718a903a695280d580763cd401890c9007e424c845908f0a8203542ad930f20a608842c3900681ab0f5c01d90c91e6a3eb406a875f2081035601d81e31f5a43248458f350062423c0ab87c50e761f2c3b983d7007e424c32580d5200e01042cc880b1e961a7c7b0822f241a23ec4418d4b293903560f9800d1a6d00fe08480e9007e3eb42a6803b1e6a0b0407683d700821384ad1904101aa4222076c03f1f5a153401d8f350582422c240865901da3d4c192822f027a023c1398e9c81db04240f080ed0799) (ReplayFast.packedGroup 6 0x549c64f8163038e3364a03803b22ed03860048af501c22b542268d0b07fe019c68240e181c20024078c00f020a01640848225019603446c2921881c3342406e87bd0e921ee441c872714d2314c3b181f3061233644848c8106061a1c68584a10d56010c1ee8c9f0f820244109827681bb1c9c0048af52a2a314a060c36718a5017668482fd18a5013603f822a8057002408b81b3009a0c54015404d809a03040ee951b00560c243a58627009a18842e080c108d608bc00c8f2900ba07e40f98de3099e2034ac6816702ea3c6a02ec74b0c4e18842e092270b9a017476940c1836603043a585f72b3903063a581b30c4201342f0802b003203743a581b30c4e10cc17685d7018203c407e80e119ba2b8465594f3121903f653689f9148e29acaae890c81c306cc219874b0c4e0304078804d0d5a17dc31085e103ba00ac00c814b09d203f4b00800f01c21d5c49c91a30b36489c6f2414b836610cc3a58627018203c402686ad00560bb42eb815b029a066c03f819302ca0854048890d0295066e57c8ad90dea062c53341938d5a01fc649816585da32f41848ec518da2124343883929460f6c733415b8e96013401585d715ee32ec686818700fe1c8c96f92f119420734048414d8e960134015865f197a2be4393807f25e20854048814b823e073465140f18e960134356802b05da175c0b38c2b18ae28b455c8727017213e403f92f112a64b7ca7481cd18350136015830f0e9600ac00c838110ea58046c6947d20da57040c9402b8056117c2f5802b803e00ac026808d80120e02015c08d001e07740268fe72442188439885e101e21c3cb00800906620dec0c689a505b200ac0ea859c811b003c0ee804d1fce488431087310bc203c4b00824d23f20024198818d1dea1f92026cfe7244201340a58449001207d4047958d04e622f474b404d82961cc40ee85e1244218842248009011a4684550818d001a045412c850f009a061419c84da829748840a680090082179c03284490bc2468478e80410c4209640a585f701ba3ddc29e414b822a045c2f081dd0e62003c0a185cd029625cc2ce816d2c621bdc119414d80820024047867f1d3e3a5c75183db2b4d052e34c833505d504d60ad906c80e710fc917406b80d601cc21840f1927216f41a340e1967e094c26740d1a3ba0ee407b80cb00d102bea578c711bae382c8ce407185b6127a01dc0af0202056401d8071001203c43058c611b1610c49d081c901a101c6388870b0e2a4a940578101243e2a8c0ac803500ee01c401d800901e2046430588570a1e1b3491382a124d213a406b93ad2b3a225ca058167026a3b4c60d8ab919ca30aa06bcf750335034622591e50fd102be038803b029607f40fb80d1015e15bc09340d181a20972057c14b00e200ec0fe825d00b207fc00780d712b2003c12e930300ae016400480e1015e143206bc07300d601bc06b40e18cae031420f868880e3038403881ff029701e42da407180e21c2c01d85130896107434440d788620eac6c540d188962332038c0d10012023c01d807126c609dc9a688cc81a321a41328a6e80e30024047921f23d600ec0078583080a3aa493e8ea10d1210cc10d844b0a16107c779805900ae03140a680010fc60fa403883eb0ec6140c06887ad0b9a16a44428165041212ec5bb403b80761544ab1403b8012035c78b81ff0aa2148c6c38ed7280207249d6963101f6003c9d495cb089610c40be860b00761392084c00919f5036606c8009151103661218b630296013c342810916ba12e45048187165a198406c8b4906ba0bf4634414b81b22d240a582652975052e9d48b2d01b22d241ae810916ba037c2748a0900fe052c0da8b6f0f6e5342121c10916ba03645a48b6f09ee0d94121868f2bf60bb4a688b2d0f7a037c331875d12a610340a5424381b22d2402795770486282406c8b4916de04245ae84f706ca53443de875d00fe052a121c10916ba037c59642158e4e0bf4a99410980122a2406c821516ce13ec5b780d9042a04245b3421594122d245b7836502420852084cb2d01862d8c50480d916924ea4027913f09762d5a06cc13d14120364000838b1bc2013c0848b6f0e3e023c2f5897502c226d477f84fb16cd04265ae8de1009e03640008b6f165a037c47640d9a4021cd45048187068a0dbc5b78b2d16823784027804316720c14081850f023213a406c8108842b2d2439181611a9d08260c3807f01d905be1f88688802708bc009401d8d7e49e4322801d003e00640b78eca836748843a5406d80da41a2022c1b3008a07e490f4045957a00e402d804513d2012c6f092a5008248040f4c36f2b1a1b620d9d493243d021698d82150109053e2da853311e9051e0f4804e82771b2402740fdaaca04ea03dc3411dba2e5a000c00100120532000ca19000204f40478209178201ec5e38bb7096e3a7a000c0fd00022ea45e78009029a2864219850d041213ec80640fd94322f3c0a78bcd0e3e00240008f371752579c3de814d01f313e44d94001829e2f3450c8009029a061c5e7807b178e47c4a5b843304122f2c09081b3028e2e6c1c380fd01f200045de884f16f1053e50c8009029a2f3c9d484fb179608244908de1175101ee50c8009029a01ec5e080c3179e2f2c0a78ba9041224820a7c07b1782030c5e58bcf00120534082814f179a))) (q (q (ReplayFast.packedGroup 6 0x34405980ae81a333ac671873501a24e7457340d199d2295c61e871f06d6197c03f80e4816701fc52b40af815e047c97d8c98815f295c0c394b700ba02bc5fa92d9243e326467582ed187a0d4c54a871f18f60c1c67440af94ae0264a5b805d2c1e061c61e80df028a1d6c2f792cd016502a690f81210da213e452b8187062630f4674836b2aad028e52b813d063617ac34192e4812b12ac0e582ed291a495438a869503f600244af8057014622f404a8e2e814712ac0e582ed24aa259c232948d0e2a1a540fd8075034202140bc8d29112e344a04ac2ed0956259c00480570152072c92a948d0e2a078403a822f014602bc0699379012a035417e80d119a103565228cb115ae32a421f85f3269232d2069c22f09560bb492a8075058e47cc80290610a22034446a835681a30bf452c8ce91e1a4c82057c0a7184606fc3d640a3801201d45148c2718722ad403d8cb709ea028a055c01924dd01d603a80ab0016329c00c873124de2fa45fb82fd17ad01d603a8a4481570bb4255800b194e00240238099003205a421993b3004e215c2f881bb236d02a66eb83c90af6215a03dc07b0152296203dc07b0e4e002421980af14b627dc1b292d1031213e43db881901a202ac52b85d90de61bd437f86a50c2d03462198a4f086e018452b40af85fa10cc4e5800b00321cc421c862b186d02ae005801915a501ee004807b01520c045ad8a831ce64b443de875d0e9213e403f80ab11b902a6676800915d210cc5f0843919d233440058731231d01ee503830114b101d652c82fd14510186005816880ab32a40e2933725320592005c5350015011e0c3818b15ad002e09f803100c222dc9628061116e189c3108fe7001e00ac0ad84b10e1e0154473808f129652447f1815521d6363403182e10016011c06a405582b6018445b807501a201547f3916080eb00ac90f85ed0b8e560c06983df0339018602a802b0062189403a80a922ee02a43108627157a018401585e30bc200e40578625008209541248253243e015400780090256015c03d80ea825701541b08ebf01cf29fc03f8a10815318843138abd00c200ac2f185e1015e095490f84ab0151018602a800f005605b403083cb12e502be00790288153189402080550c2200ac82d904f1d2a1504319802d102e2eb43e48d5d0fc63d8c1d740758062189411780550c2200ac03a81e101ce02bc82d8fa5209e02a43f340e78bc2003c0158642815f039c03a802b0062487c31386210bc2178c00780af095503be04c809b17dd039e01880d18c4a0154ac640af805606ac4644075831a357401585e1001e190c01880650c4a560c78295bd175a1aa40a3405580aa05dc7f3802b00ea4b2c948965725e600dc10381951286068c33c845d241901d603a81f51fce580203acfe7005637d402ad2210c4e18842f085e3001e01d42bf80551bae25cc0958651066d01d631386210bc2178c007804b02561c3c03a85290ca258ea03ac02b015e3f9c1008249001e095402c816312e2178431085e30c4e012c0958855205205dc004807501ce03bc0684075801e25c4025801b026e216403a833b084601a430586e11c46116c3bf4163883605d40b140e78056182c06240af8056003c2f0864302ee4bcc2f18fe7015e010402780090bce039a0bbd22102ee06567f396011c4505de0bb86271fce073423d81c7157a06948ce81bd0329071e0e39218839b1a5c007869312e606542e4802b1fce1a6c86a8df482ef3f9c015804b02ee2c446d641778c4e18849488039006e17047f3802b02ed071e91084a50c4e11ec0158fe7040215643c741a5894a129c7f3800f005615fc02a81f50c02071c11d81a50d5e10f41c041a58056178c0de85e10349071e300800f0c4e0f5423d8973032906f60158201049a435203dc83300f5011e1a2804703ce083a0d9c1d106f506b6325820d023102160d681af039602120d0c4ab03963d1c0818217035e3f4a021cc2718d6010c6594153955a054a0cdd57d0c3102d605a81ee821f467451d810f0ca905067db90af2156050479e419388ee44ea0bcc0371131059621c878481d70dec1a880ea82c7112c0adc6270a1d05361098982829700dc08b800f0fc6107c06240fd8d9242d40bc816681c31b2411140a18d0e028206ec67706a2191c107401d803a00ea060c9b311250286549883d1b8901f6752807280bb01746f0807c80bb314c02e80d900fa002457a8a690142000496681a10182074c68540a19a1201f46298d0b060619e405092d9193e010c11b8c808143314c03e805d01b20bfc050830520bd0286048800915ea314c1b580a100fa017406c8c81008606f464f836f027214ec80f40a180fa0024050407d94d2002457a8cb900ba314c1ae80d905f6342c391807d030e0e543de87490eba01fc81c80ab015901f600484f915e9017606e800915ea29a402e800100fa061c62983672752572c274843301ea1ef407e8cb901c20e5207ed39701b9038606e82ef04ca320206ec0dd1a16002457a84f91a1629a402e800111661ef43ae8d0900122bd41b6871f00fa03d405592d280bb017406ed3031971017606e805d0f1a32041778c5281bb03f468480e101ba15e466c40dd81fa342406e87b910721c9c0708cff06064e2a07ecc53062a038467f800915ea003c68594d10f721e34396879d1902) (ReplayFast.packedGroup 6 0x112c015850f01be535c17480e5239a13ec3a987910042238a072c02b01bb002406e40df8056034c7be957881bb0a3408c40d38056034c34881832759034e00590cc81a3002c28787870a25029621180a4818b002c01d40bd805a080205bcde1035100561488293002a358a057c1c1086e293a056c47f2141027e22184411465021623b915a801f003c0424099801e02da048c00f0ecd020600780e8804b003c0124075801e20ca036c00f1f1101a6007902e80c3003c4d14055801e1cfa010c00f0041011600786ae807b003c4af40278016009a01ccf69079e0f6c7b3402d805a011402a8061007a4a94a5286c9260201a42ad921b0c1600e400780b72c7204644bb8fbd043a4fe4843406980164ef2030c02d008a00e401e80612602146c2ad805500ae480c02f92a5157a003caa886791a963d5ca95846b1c560f2406e817280c300f4022802d254a3c3a02ac045157a4a94020897900a9011655e92a5005a00e40fc8ee9261e0184b28800d0a420f0c022804100d20c5a01ec039007a4a9403086c9243600b43058de1157a4fcc036800901ad01b601e92a500c200b408c4061957a0104016803903f23ba49878115017a594429083c32bf2018201ec02d00722af401e949303f23ba498792a52ca200342908041078601a40f4831680d34d4c030c3c108d256345a84055a7a2088201ed21f001200f41238380807b487c0048381005a046401e800f007225c402f860b254a487c1d587ad04a60154a2c958d095649f202ac3d709563a22016c02d00aa49ec0304055805a018402a95cb14ba143202ac02d0072015c55e80690fc656e402a40699ca605643444055822e003c3f18123018900b6952811724060024088800f00aa06e493d8057005a0d4452082a707ae563403483a680ab2af4020811700aa242c09d406182be045c952890b157a0104364804f00ae394c0048159022200e4007838106f606bc1238833074e49f403084ab05c6041c3f1889880c34a9408b83d72b1a000c11340558012045c9018057005a07f4364890b0ec900b60ac8e97005a41a408b904d157a401401c800f00b607f483680f300da04cc8314043891a032c084401180f6027c021801119da296c393805480231cc4008888b2c9613a400480430e4601544fb80ad14a90156005801903864eccae980990b2e10cc04f8043072601d407796068023002c00c80092766574c2cb80990866010c1c9801119ba02445288fb307362b82008c00b0032009c5e4800901324eccae98597038610cc04f8043072601d402a8ced14b61c9c0084055801600640138bc9001202649d995d30b2e070c219809f00860e4c03a8723002227dc529818906ca296432e8685097231a2008c0ef002201dc03f8ae31d51010e1d28a450086011e00480468087002c0b4809f00c219e41d28cab001600640e18ca9129a309c65a8a4509e6010c657805515ae290403f80af01a9015627e90a880870e94219800b0e6202ac5f48019038632a40218cb5148a0c441f1805515ae573403b80810406552c5d24061874a002c39880ab17d200640e18ca9196a01842198143195e0c444818ad680870e9465a809f191a010c7dd8075061200240d9904c815f1d1406f94de813f241400c800b276501ee03d8de100f6572c219800915ce295c6588ceb013e028e96880f90f7901ee0048ae700f6487c05780a3062632c2051c0a3015e0024573872d068a0bb40c483950f7a144c9d48a57086613a44d940af814601c402e8ce9187a19846758679015e002457380df03d6295c089831b1d4d02be0048ae7015e01ee03d8cb08147028c0048ae6814730f4051836b19d502ce1828320814701c402e8c3d01be04f4797803701ee032c036407199d6028c658800915ce01c467180a989e202b2051c0a900e2338c06880a30a0233ac2f5868309da429a051c0a900e203440518ae6815301c467193ab15ce4ea42748ceb015a32c405980a8815b0624490823106ca10046f3407189f64ea4a5b800900e232c204fc3450db62492038c07b15cd00f6128949127f200f4011d4b500e1007e117949313cd000e910921f0e62002c00f800300324ecc3168dad1d9e563403a4003803e487c03280ad004618fc224806500464e0c0c6809f1dea15a4004800b0bd249543d685530aaa52ac1508002815b00240568065003e487c398800b276618b46d681db10ae01d4073812c816f016402b80c4803f02dc00c801e816f1124398800b0c5a17f482e840d1d2a479410c401f80ca002c93e400380ca007c00140ad88925924711857b016d007e00b86c8800706c4005844900ca10cc001855d001e1cc400f852f08ad007e0c6800926d606c400583f110e1000e9c181c90362063400f80ad0006229c44b808b006e52ac1e140038362002c7cc8003045102b600589e71d66229a04cc00b0c5d025600585ea80f701ec1ae8c3c80f701ec65b8a5700fe4bc49768bf501360254667407b99d2295c03f8189072601ec0e08dc5012a1ef45fa874911c1025604c80d90726003c04a8a5700fe32dc0c480ad02e20392056ca5700fe02b204cca57196e33a41c981e106020264053811f02e2046c06987ad1fd5047e52b807f031203961158cea81ab01fc0b240d3a6ee10cc0a8409999d232c465b8cb10602295c03f8a5717ea02640568cb0815f)) (q (ReplayFast.packedGroup 6 0x2dc016822f000a00e400e81171d72005c9c88f990cf2352c23589cd007e090400f81150fca010413682c2807f005c2068e6a807308bc90f808c80370294ae5801b00860044ac68011062a019408a802d062600acae5872d00121084b1884231b2a00fc09a401b80061cb400d800d00ce023c0168009014a017c3ec807922ee23c45088039056a28dc03f8ac28037006c00180c880374e5c396808b0036019ca03805904ca002405280030232182c04d80110d92486ca5280eb01ae01ac0984067a752019c08280c6814b032c65a80a5019a099463f82ef188103360658cb5014a33b417e8c40814b02940658cb514b601ec48c87bd0e92002481c8aea819701ec9818b5b243e0c4c676858f039e00245758a5b00fe040475140c781f60434a50409f8bb2005a005c00b013d01ee005807a80bb002c02e40c58016036205fc00b042100060058000817b002c05f40bb80162c2a059c00b1ef502be0058326815b002c11640ab80161aca052c00b017502760058f708137002c9d04099801616d2049c00b157d02460058c10810f002c5ef408580163122040c00b149101c60058a3280df002c56d406d80163162034c00b1989018e0058cc280ab002c6324053801632fa021c00b089500be0058cc68043002c62e4019805610143448ea1022a00842e585cf0031007e74f8ee91cd600bc9f38e9302ae1f2c3b987e71dd200ac117801f1ed600241bf403b80160152018c03100164a94267889703fe00340a74031806200b478c83db135500c601680308067001400b4031912e00ac00b840d02023a9a00acc7d0029009e06784cf108a0c5c1cf8180802b0b4c00a4017a142005c01390af006211b402190988063002c01d805320ba009c857802d1f6e00cc00b803721563fe407983db1c8640447a582af053a0124117906f20922264018806329660e9a029c117002d009e00b8027022e4172013c00b00a6404423e802d1f6e00cc013405388fa005c01b804900a60f6c02d81f72155014e005802d1f6e005c08b905d00a630b2013c0f3004d00c67b593e0802f42840058017005a00c4029c03b1ff100c600580171e7a00ec23f81e1001a00b47db90ab00820f6c024875f1a8a412200bc02d1f6e3cf4850847f0062417400890ab1c860f6c15d80ff02823d2c8378017045e1f5c0598f6b06f100c600581e3004f00ec85540179f6e3cf400b8ec921de3d2c3e282b5057603fc117873b20ba41bc0ff81f3215640442cc869f0cf2352c08a92130612415ca5f8198802f02b479e40118076002e00b801127920634018800b013a009a00bd221001600440c68031002e0724224816e8063004403240198ada352a008c0190c22004401396010bfe00c2025d4cf18c20212018d47d2b19009611780948043513c3ba8c850309000e01283a702b20014001850d082a107c7704003806e00941e183a706fa045c001803b005a04440ac8009004233ec07880dd019600c4052804b14c6144c20f8a5d243601b4281404b800a1b24038841f22c23bb2018c44b00a64e8433c80fc804300dc01283c3074e045c001802d02b2008424793a1010201c2012c117000600ec0ac803700120094289850f089600c402d80490096123c070404b80b6012401d850309b2021ca528609024e02bc0704031804a143c28981170006112c0be803b005a056404c80570fc601bc05e811d03be03342478070804b031c0be81170222056401b87090e161cd43968031004a142c02584310fc6052c048804910ae18fc46b404b806e0444063870b022e00c4012850b02b2106c6f2402580d2012c01240318006112c0298030811f501c2b9857b0d95022e2d1838480ef30d451380091566061c03b8093186201fc04d4077812630c4513844500ee309c049872d0116222c04740779852289c0048ab3030e024c6188167184e163403b808b00fe0314053934d0156076460a8139030903160498c31144e03b45ea407780122acc0498c3102ce163403b40ab80122acc0498c31144e08e461a4077944e00c403b8e8a8127309c0048ab3144e4f2461480c50e861ffc1c18143011f0eb4615408b8116289c6188c35011e0024559917904720342047cc2f186230d45c08a271fba0024559408b944e30c46178c2919061f8440d891b186901de0458c31027a023c513818700ee024c61a8239182a026c94a8c288137026c46d40939862289c5ea91791869022e09e808f281e289c0c3843300ee30d42248c2902ca1d0c3a287590fc21ffc0da8383012630540458bd51d1a437497a826907c2080c6a689832396309c26680c3021d022e36f87310c06084c2cb80ab0116053413b82df2c41034660a929517a903360bd817d03220462064c60b013103160c380d4815f002c6bf40ab801649ba045c00b015501c6002887080c30d941c64055845e1e7a029c435015e01ea002c0c500a60014015802d0116014c01589d680a7002c7ad800b0aae3d5439686bd28021cb4005802b0a1e4e842478052800b00b40028055052a193c294954300564eb40f68061017a088a030c00500aa0a54294864f0a420a4491f94c10122016410f893f0e16034202ac0c9019a00ac08c400581be0b7401580d30016012408c80dd02b2032401b80951b0e3b5c0db817d00c20154225916100e202bc00240df80565904081800b0a26) (q (ReplayFast.packedGroup 6 0x3c0248009003e001c0cf800d00b600dc00082fb1e5a0aec82688971a923d7a007c0050016012400481e1002600740cf825d002e00440078265279a273c0eb400f8042003a004c00b003a067c0128023003e000408a81e104de045c00a8009004d00560158014804f00ac13184cf06f621e4197899b0ada3d5a012c04903c2008c0448117003e067c6ac8009000209b43f28377037e036a011c1e1003e001c00e819f0166000400481f1070200ac11f401f83c2067c011801f0051008e0088de10002067c020921f022e0c1478c8f57286d007e00f921e80430784055401f822e37841828001286e3d5c013401d83c2019200dc5d90149003e2068ea2800f007c00780070026006c00e85830b2229140528047174a1c842ec807d1952008c9d58ad700fe40e48bc823909f20082011c007001e00742c880a50bb22914390801f008e01f46548013174a160c00d8cab09e6002456b807f207245e411c80218e8a1d245f48c8d0fba20644128213081e186c1f086ff0c1e025c376401d801e008452280a500460072010c01100ca00240028020803f02b40078009003e29140528ad70047006c2ec82048043012c5e881931d220f3c0ba9127081a3b5200fc02d015a0264003805107ad00760048ad6803711042228a44801f003c02e83ad00f5003e007806300f600bc27d80c300a6006c0348099015a12ec004806f09f2455200dc00f0832018a007c07b0102110c004806f010201fc090802f09e2061c946836b0001002e0088040800f00240b08b4d018a002c5028a81088a001c000400b809e2d3450280091502061c0628013160e026c03f823d0252029c30692e91679001e1b589b30bb2212c76240018002003c0048093000e01dc03f8de10022487c1878101013a3a8a000c005013e000400380771bc2059c39a800f00aa315c392921f00122b0c0c3800b16620294afb86cf17c6313444583050105002e003930300ed000600380772606001c03b8de102ce002c25e80010b1a026484f400b800e01dc90f8de108d619e4a799303039e02748564001800e01dc00580132bde0002005c09300aa001c03b8de129da11ac33c800f243e040403f8ea6800f001c005801b02cd001e002809f000d002e007800703160074011800b186e002455a92d10f7a1d24039400b80460074003800b0726003c004801f004220fc0f2401f8726003c00f84132b0e0bdc1c7401f806600942c6800f003e062c6058ab705ee2364050836525a21de462186e90f7a030c07a8c47080208c2019c00f097610ec0bf82f7181500860048007003e008c007858d0162007434f818b06120084057802508762adc1b292d10d0240d43db8bd90dfe17c440c816b0c7200f46214025801e311455d83652b0d008e00e869f001e001c00583931662029462684130876082c0108c5a803b1a7c007800707260074052858d00122b0c011887506a24a5410481528047007400380a50b1a003c003818b003e066c2ee80070e52003caf387b50f4e007c0048ac3206a17c437f818b0d022f8c5c8929500fe309430f93c0803b001c007801f03160074011858d0bb2066a011c0bb006500761b2801d00122ad200ec00f000e0e4c2c6800910ea0d4494a93b502a5001e003800b018a01ec00e830900690086184919d1436543c02b804500b201d43d6401d80aa0024049836502ce1c8c007818b0726024405e899f0f7a1edc3ae87b31032236402e801d00da030c01092c309e204849ae840102910076007818b00aa0d944cf87bd0e921ee43ce87f509764b6c16892e7295a0f4c0dd80850f824d34043400780aa003c34f80090d62001c05180928017008c03d800b004a003c0c580092752001c00e809309d20bd406040258016003c02a818b02ce380437c8171001201340494023801e07840c5802302ce02647008dc50f721dec0ae4023801e008c48c87bb1042002400d801f001e2f842ec95bf1569008e00782f50012099400d8be1155d00761328090801f008c516800f1bc200244fa8077003a01c400f8197146d008e0078de1001227cc03b8a370832008a007ca37001e002427c89f2801f009400783050075009601f8a0102ce01c400f8a23004a02d450f4025801e4804007921f02ce00fc5008a2305f21a1c01c800f146e00941b78a29039e289402086d318e2010c51694ed097a042a021c735111647c484e8124807f003c187803ba43e003a01cd60f001d00960098a0e801f01c400f8a3700ee003c50785db06c600740c7400f80ee059c51b800913e602e40128a2d0cf253b401c800f0612288c49e84bd1451003e0b38a3729da003a01cc07700e228dc390801f046a2802007c077017227d44f98071003e28dc0028a29097a1634248893d0d0228045118a1f1e66259c007931b1e8a28ac7d08a2f04960ecc8804025801201dc4f98167004a0bb48ff80358206000c08c402580e228dca6887b900c220e451880c3145e247c5144007872601541b280bf000e024a011c0a91461007e222800b1451007600480b8802708bc00e8095006a007c01680250025007e117949100450076117801f004a02dc00b803b005a00e401f801d111a4e3400b86a7039e4e3a01fc02d003a22349c6801727221a8c01d4039803e08bc046401f805a00144f3401d805a08bc00e89e71156155c097401d845e) (ReplayFast.packedGroup 2 0x168011000a000c00083db000d00060008fb4800f00047d8400380f6006c00b40018006045c080819f0002001400b85490026001c07181a70ee21f2400c80e3006256741d740038006002400181ad0002067c44b40098002067c7af829d056a3caa003c1e10016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31481 : (runProg 6 (evenMask 217) (s31481,get4 s31481 0) p31481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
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
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h34 h38 h68 h72 h76 h88 h90 h100 h102 h108 h112 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u98 := (R u34 Z1712 34)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s31481 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R (R Z7307 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R Z1018 u88 88),(R (R Z4770 u72 72) u90 90),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u38 Z1934 38),Z5492,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2840 127),Z6519,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4024 u72 72),(R (R Z7542 u24 24) u88 88),(R u38 Z263 38)⟩,⟨Z1236,Z5062,Z1236,Z1236⟩,⟨Z2152,Z5635,Z2152,Z2152⟩,⟨Z3018,Z6915,Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4312 u126 126),Z7704,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1412,(R Z5194 u90 90),Z1412,Z1412⟩,⟨(R u112 Z2387 112),Z5841,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u63 Z3240 63),Z7033,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4512 u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1552 u90 90) u126 126),(R Z5329 u90 90),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨Z2645,Z6190,Z2645,Z2645⟩,⟨Z3528,(R Z7166 u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,Z7385,(R u65 Z31 65)⟩,⟨Z1064,(R Z4806 u72 72),Z1064,Z1064⟩,⟨Z2009,(R Z5529 u90 90),Z2009,Z2009⟩,⟨Z2888,Z6619,Z2888,Z2888⟩⟩,⟨⟨(R u79 Z341 79),Z4138,(R (R (R Z7559 u24 24) u88 88) u108 108),(R u79 Z341 79)⟩,⟨Z1292,Z5083,Z1292,Z1292⟩,⟨Z2212,Z5691,Z2212,Z2212⟩,⟨Z3083,(R (R Z6955 u24 24) u88 88),Z3083,Z3083⟩⟩,⟨⟨(R u15 Z622 15),Z4362,(R Z7782 u108 108),(R u15 Z622 15)⟩,⟨Z1469,(R Z5224 u90 90),Z1469,Z1469⟩,⟨(R u113 Z2527 113),Z6042,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R Z7063 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z875,(R Z4562 u100 100),Z875,Z875⟩,⟨(R Z1655 u80 80),Z5360,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2680,Z6298,Z2680,Z2680⟩,⟨Z3578,Z7201,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R (R Z7494 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1095,(R Z4847 u72 72),Z1095,Z1095⟩,⟨(R u38 Z2042 38),(R (R (R Z5550 u90 90) u100 100) u126 126),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u49 Z2932 49),(R Z6679 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4182,Z7582,(R u1 Z420 1)⟩,⟨Z1308,(R Z5113 u90 90),Z1308,Z1308⟩,⟨(R (R Z2264 u12 12) u48 48),Z5741,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3115,Z6983,Z3115,Z3115⟩⟩,⟨⟨Z688,(R Z4402 u90 90),(R Z7826 u108 108),Z688⟩,⟨Z1497,Z5255,Z1497,Z1497⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6087,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3345,Z7095,Z3345,Z3345⟩⟩,⟨⟨Z926,(R Z4646 u126 126),Z926,Z926⟩,⟨Z1810,Z5400,Z1810,Z1810⟩,⟨(R u49 Z2719 49),(R (R Z6374 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,Z7220,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3988 u72 72),(R (R Z7513 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1127,(R Z4880 u72 72),Z1127,Z1127⟩,⟨Z2130,(R (R Z5580 u90 90) u126 126),Z2130,Z2130⟩,⟨Z2981,Z6895,Z2981,Z2981⟩⟩,⟨⟨(R Z480 u12 12),(R Z4260 u90 90),Z7652,(R Z480 u12 12)⟩,⟨Z1383,(R Z5150 u100 100),Z1383,Z1383⟩,⟨(R Z2343 u111 111),(R Z5777 u100 100),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R Z3175 u126 126),Z7012,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R Z718 u80 80),Z4458,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1514,(R Z5297 u126 126),Z1514,Z1514⟩,⟨(R u49 Z2595 49),Z6143,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3460,Z7127,Z3460,Z3460⟩⟩,⟨⟨Z970,(R Z4706 u126 126),Z970,Z970⟩,⟨Z1871,(R Z5429 u90 90),Z1871,Z1871⟩,⟨Z2783,Z6426,Z2783,Z2783⟩,⟨Z3680,(R Z7260 u108 108),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R (R Z7314 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z1032,(R Z4781 u72 72),Z1032,Z1032⟩,⟨(R u38 (R u34 Z1941 34) 38),(R (R Z5511 u90 90) u100 100),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u127 Z2849 127),(R Z6583 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4038 u72 72),(R (R Z7546 u24 24) u88 88),(R Z294 u72 72)⟩,⟨Z1259,Z5070,Z1259,Z1259⟩,⟨Z2168,Z5650,Z2168,Z2168⟩,⟨(R u63 Z3037 63),Z6935,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4322,Z7711,(R u79 Z551 79)⟩,⟨(R u76 Z1428 76),(R Z5198 u100 100),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5850,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z7039 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4524,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5334 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2657,Z6218,Z2657,Z2657⟩,⟨Z3542,Z7172,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3841,(R (R Z7404 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z1072,(R (R (R Z4816 u72 72) u90 90) u100 100),Z1072,Z1072⟩,⟨(R Z2024 u111 111),(R Z5534 u90 90),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2902,(R Z6635 u108 108),Z2902,Z2902⟩⟩,⟨⟨(R Z349 u72 72),Z4146,(R (R Z7563 u24 24) u88 88),(R Z349 u72 72)⟩,⟨Z1296,(R Z5088 u90 90),Z1296,Z1296⟩,⟨Z2231,(R Z5709 u100 100),Z2231,Z2231⟩,⟨Z3091,Z6959,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z645 79),(R Z4372 u90 90),(R Z7798 u108 108),(R u79 Z645 79)⟩,⟨Z1479,(R Z5229 u90 90),Z1479,Z1479⟩,⟨(R u113 Z2531 113),Z6050,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3273 63),Z7081,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z888,(R Z4572 u100 100),Z888,Z888⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5370,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2688,(R Z6330 u108 108),Z2688,Z2688⟩,⟨Z3591,(R (R Z7206 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3876,(R (R Z7499 u24 24) u88 88),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1109,(R Z4856 u72 72),Z1109,Z1109⟩,⟨(R u112 Z2064 112),(R Z5563 u90 90),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2946 113),Z6690,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4190,(R Z7600 u108 108),(R u65 Z440 65)⟩,⟨Z1343,Z5125,Z1343,Z1343⟩,⟨Z2295,(R Z5752 u126 126),Z2295,Z2295⟩,⟨(R Z3121 u108 108),Z6990,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z695,(R Z4414 u90 90),Z7832,Z695⟩,⟨Z1502,Z5265,Z1502,Z1502⟩,⟨(R u49 Z2548 49),Z6098,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3397,Z7101,Z3397,Z3397⟩⟩,⟨⟨Z943,Z4656,Z943,Z943⟩,⟨(R Z1815 u100 100),Z5406,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2733 113),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3639,Z7225,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z3996 u72 72) u90 90),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u65 Z227 65)⟩,⟨(R Z1153 u24 24),(R Z4886 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2135,Z5591,Z2135,Z2135⟩,⟨Z2988,Z6902,Z2988,Z2988⟩⟩,⟨⟨Z484,Z4272,Z7665,Z484⟩,⟨Z1392,(R Z5155 u100 100),Z1392,Z1392⟩,⟨Z2348,(R Z5786 u100 100),Z2348,Z2348⟩,⟨Z3194,Z7019,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z726 15),(R Z4468 u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1518,Z5305,Z1518,Z1518⟩,⟨(R u49 Z2608 49),(R Z6151 u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3467,Z7144,Z3467,Z3467⟩⟩,⟨⟨Z985,(R Z4728 u126 126),Z985,Z985⟩,⟨Z1912,(R Z5454 u100 100),Z1912,Z1912⟩,⟨(R Z2802 u102 102),Z6442,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3686,Z7268,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R (R Z7318 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z1048,(R Z4786 u72 72),Z1048,Z1048⟩,⟨Z1977,(R Z5518 u90 90),Z1977,Z1977⟩,⟨Z2859,Z6591,Z2859,Z2859⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4046 u72 72) u126 126),(R (R Z7550 u24 24) u88 88),(R Z298 u102 102)⟩,⟨(R Z1282 u90 90),(R Z5074 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2183 u98 98) u108 108),Z5660,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u127 Z3051 127),Z6944,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z4332 u100 100),(R Z7724 u108 108),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1438,(R Z5207 u126 126),Z1438,Z1438⟩,⟨(R u112 (R (R Z2504 u80 80) u111 111) 112),(R Z5861 u126 126),(R u112 (R (R Z2504 u80 80) u111 111) 112),(R u112 (R (R Z2504 u80 80) u111 111) 112)⟩,⟨(R u127 Z3254 127),Z7044,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4536,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5339 u90 90) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2666,Z6227,Z2666,Z2666⟩,⟨Z3560,Z7187,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3849,Z7422,(R u34 (R u1 Z44 1) 34)⟩,⟨Z1081,(R (R Z4821 u72 72) u90 90),Z1081,Z1081⟩,⟨(R Z2029 u111 111),(R Z5539 u90 90),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2909 u88 88),(R Z6654 u108 108),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),Z4158,Z7567,(R (R Z376 u4 4) u24 24)⟩,⟨Z1300,(R Z5103 u90 90),Z1300,Z1300⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z5714 u100 100),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3096,Z6967,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4382 u90 90) u100 100),(R Z7808 u108 108),(R u79 Z656 79)⟩,⟨Z1483,(R (R Z5234 u90 90) u126 126),Z1483,Z1483⟩,⟨(R u113 Z2535 113),Z6065,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R Z7086 u24 24) u88 88),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4588 u100 100) u126 126),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1765,(R Z5375 u100 100),Z1765,Z1765⟩,⟨(R Z2696 u100 100),(R (R Z6354 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3596,(R (R (R Z7210 u24 24) u88 88) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R (R Z7504 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1119,(R (R Z4861 u72 72) u100 100),Z1119,Z1119⟩,⟨(R Z2104 u33 33),(R Z5567 u90 90),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u113 Z2955 113),Z6706,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4214 u100 100),Z7622,(R u65 Z449 65)⟩,⟨Z1366,Z5135,Z1366,Z1366⟩,⟨Z2326,(R Z5766 u100 100),Z2326,Z2326⟩,⟨(R u63 Z3127 63),Z7003,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z704,Z4422,(R Z7836 u108 108),Z704⟩,⟨Z1506,(R Z5270 u100 100),Z1506,Z1506⟩,⟨(R u113 Z2568 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3417,Z7106,Z3417,Z3417⟩⟩,⟨⟨Z951,(R Z4672 u126 126),Z951,Z951⟩,⟨(R u34 Z1821 34),(R Z5417 u126 126),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2744 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3645,(R Z7233 u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4004 u72 72),(R (R Z7521 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z1171,(R (R Z4893 u72 72) u126 126),Z1171,Z1171⟩,⟨(R u34 Z2141 34),Z5606,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2994,Z6906,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z496 76),Z4284,(R Z7673 u108 108),(R u76 Z496 76)⟩,⟨Z1396,(R Z5171 u126 126),Z1396,Z1396⟩,⟨Z2358,Z5820,Z2358,Z2358⟩,⟨Z3200,Z7025,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z732 15),Z4484,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1529,(R Z5312 u126 126),Z1529,Z1529⟩,⟨(R u113 Z2622 113),Z6159,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3495,Z7150,Z3495,Z3495⟩⟩,⟨⟨(R u68 Z999 68),(R Z4752 u72 72),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1920 u102 102),(R Z5466 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2806,Z6458,Z2806,Z2806⟩,⟨Z3706,Z7282,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,Z7344,(R u65 Z27 65)⟩,⟨Z1057,(R Z4796 u72 72),Z1057,Z1057⟩,⟨Z2002,(R Z5524 u90 90),Z2002,Z2002⟩,⟨(R Z2882 u24 24),Z6607,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u15 Z308 15),Z4130,(R (R Z7555 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1287,(R Z5078 u100 100),Z1287,Z1287⟩,⟨Z2189,(R Z5669 u100 100),Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R (R Z6950 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z4348,Z7773,(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1447,Z5215,Z1447,Z1447⟩,⟨(R u49 Z2515 49),Z6031,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),Z7050,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4550 u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1629,Z5345,Z1629,Z1629⟩,⟨Z2671,Z6279,Z2671,Z2671⟩,⟨Z3572,Z7195,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3860,Z7486,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1085,(R Z4827 u72 72),Z1085,Z1085⟩,⟨(R u38 Z2034 38),(R (R Z5544 u90 90) u100 100),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u49 Z2914 49),Z6667,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z406,Z4170,Z7572,Z406⟩,⟨Z1304,(R Z5108 u90 90),Z1304,Z1304⟩,⟨Z2245,Z5735,Z2245,Z2245⟩,⟨Z3106,Z6976,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z660 79),(R Z4394 u90 90),Z7813,(R u79 Z660 79)⟩,⟨Z1493,Z5244,Z1493,Z1493⟩,⟨(R u113 Z2540 113),Z6079,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,(R (R Z7091 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z915 u90 90),Z4630,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1788 u33 33),(R Z5380 u100 100),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2700,(R (R Z6367 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3616,(R (R Z7214 u24 24) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),(R Z3978 u72 72),(R (R Z7508 u24 24) u88 88),(R u76 (R u68 Z181 68) 76)⟩,⟨(R Z1123 u88 88),(R (R Z4866 u72 72) u100 100),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2109 u33 33),(R Z5574 u90 90),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2965,(R (R Z6887 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z459,(R Z4250 u126 126),(R Z7638 u108 108),Z459⟩,⟨Z1375,Z5141,Z1375,Z1375⟩,⟨Z2330,(R Z5771 u100 100),Z2330,Z2330⟩,⟨(R u127 Z3163 127),Z7008,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z714,(R Z4432 u100 100),(R Z7845 u108 108),Z714⟩,⟨Z1510,(R Z5275 u100 100),Z1510,Z1510⟩,⟨(R u113 Z2574 113),Z6126,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3452,Z7117,Z3452,Z3452⟩⟩,⟨⟨Z965,Z4688,Z965,Z965⟩,⟨(R u34 Z1830 34),(R Z5423 u90 90),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u38 Z2767 38),(R (R Z6399 u24 24) u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3661,Z7246,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z249,(R (R Z4012 u72 72) u100 100),(R (R Z7537 u24 24) u88 88),Z249⟩,⟨(R Z1179 u88 88),(R (R Z4902 u72 72) u126 126),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u34 Z2147 34),(R Z5612 u100 100),(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R (R Z3014 u90 90) u126 126),Z6911,(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨Z512,Z4302,Z7697,Z512⟩,⟨Z1403,(R Z5177 u126 126),Z1403,Z1403⟩,⟨(R u38 Z2368 38),Z5835,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3232 63),(R Z7029 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4502,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1548 u90 90) u126 126),Z5324,(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u113 Z2633 113),(R (R Z6178 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3505,Z7162,Z3505,Z3505⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4761 u72 72),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u38 (R u34 Z1929 34) 38),Z5481,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R u63 Z2824 63),Z6486,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3726,Z7290,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,(R (R Z7308 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z1023,(R Z4771 u72 72),Z1023,Z1023⟩,⟨(R u38 (R u34 Z1935 34) 38),(R Z5493 u126 126),(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨(R u127 Z2841 127),Z6530,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4028 u72 72),(R (R Z7543 u24 24) u88 88),(R u38 Z267 38)⟩,⟨Z1238,(R Z5063 u100 100),Z1238,Z1238⟩,⟨(R u34 Z2153 34),Z5636,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u63 Z3019 63),Z6916,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4314 u90 90),Z7706,(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1418 u12 12),Z5195,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R (R Z2399 u102 102) u126 126),(R Z5842 u126 126),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨(R u63 Z3241 63),Z7034,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4514 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5330 u90 90) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2647,Z6203,Z2647,Z2647⟩,⟨Z3533,Z7168,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R Z7389 u108 108),(R u65 Z32 65)⟩,⟨Z1069,(R (R Z4813 u72 72) u90 90),Z1069,Z1069⟩,⟨Z2010,(R Z5530 u90 90),Z2010,Z2010⟩,⟨Z2891,Z6622,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z343 79),Z4140,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u79 Z343 79)⟩,⟨Z1293,Z5085,Z1293,Z1293⟩,⟨Z2214,(R Z5692 u126 126),Z2214,Z2214⟩,⟨Z3085,(R (R Z6956 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z630 15),Z4364,(R Z7788 u108 108),(R u15 Z630 15)⟩,⟨Z1470,(R (R Z5225 u90 90) u100 100),Z1470,Z1470⟩,⟨(R u113 Z2528 113),Z6043,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),Z7065,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z878,(R Z4564 u100 100),Z878,Z878⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5362 u126 126),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2682,Z6302,Z2682,Z2682⟩,⟨Z3579,(R (R Z7202 u24 24) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3873,(R (R Z7495 u24 24) u88 88),(R Z113 u4 4)⟩,⟨Z1096,(R (R Z4848 u72 72) u126 126),Z1096,Z1096⟩,⟨(R u38 Z2043 38),(R Z5559 u90 90),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2935,(R Z6682 u108 108),Z2935,Z2935⟩⟩,⟨⟨(R u1 Z426 1),Z4184,(R Z7583 u108 108),(R u1 Z426 1)⟩,⟨Z1310,(R (R Z5114 u90 90) u126 126),Z1310,Z1310⟩,⟨(R (R Z2265 u12 12) u48 48),Z5744,(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨(R Z3118 u108 108),Z6984,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z690,(R Z4404 u90 90),Z7828,Z690⟩,⟨Z1499,Z5256,Z1499,Z1499⟩,⟨(R u49 Z2545 49),Z6091,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3392,Z7096,Z3392,Z3392⟩⟩,⟨⟨Z934,(R Z4648 u126 126),Z934,Z934⟩,⟨(R Z1812 u100 100),Z5401,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2727 113),(R (R Z6375 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3632,Z7221,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3990 u72 72),(R (R Z7514 u24 24) u88 88),(R u65 Z221 65)⟩,⟨(R Z1128 u88 88),(R Z4881 u72 72),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2131,(R Z5584 u90 90),Z2131,Z2131⟩,⟨Z2984,Z6898,Z2984,Z2984⟩⟩,⟨⟨(R Z481 u12 12),Z4262,(R Z7655 u108 108),(R Z481 u12 12)⟩,⟨Z1388,(R Z5151 u100 100),Z1388,Z1388⟩,⟨(R Z2344 u111 111),(R Z5780 u100 100),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3182,Z7014,Z3182,Z3182⟩⟩,⟨⟨(R Z719 u80 80),Z4462,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1515,Z5300,Z1515,Z1515⟩,⟨(R u49 Z2596 49),Z6146,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3462,Z7137,Z3462,Z3462⟩⟩,⟨⟨Z972,(R Z4708 u126 126),Z972,Z972⟩,⟨(R u38 Z1873 38),(R (R Z5430 u90 90) u126 126),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2792,(R Z6430 u108 108),Z2792,Z2792⟩,⟨Z3682,Z7262,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R (R (R Z7315 u24 24) u88 88) u108 108),(R u65 Z20 65)⟩,⟨Z1037,(R Z4782 u72 72),Z1037,Z1037⟩,⟨(R u38 (R u34 Z1942 34) 38),(R Z5513 u90 90),(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R u127 Z2850 127),Z6586,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4040 u72 72),(R (R (R Z7547 u24 24) u88 88) u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨Z1260,Z5071,Z1260,Z1260⟩,⟨Z2169,(R Z5652 u126 126),Z2169,Z2169⟩,⟨(R u127 Z3045 127),Z6939,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4326,(R Z7718 u108 108),(R u79 Z555 79)⟩,⟨Z1429,Z5201,Z1429,Z1429⟩,⟨(R u112 Z2494 112),(R Z5851 u126 126),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨(R u127 Z3250 127),Z7040,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4528,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5335 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2662,Z6219,Z2662,Z2662⟩,⟨Z3543,(R (R Z7174 u24 24) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3842,(R (R Z7408 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z1074,(R (R Z4818 u72 72) u90 90),Z1074,Z1074⟩,⟨(R Z2025 u111 111),(R Z5535 u90 90),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2906,Z6642,Z2906,Z2906⟩⟩,⟨⟨Z357,Z4148,(R (R Z7564 u24 24) u88 88),Z357⟩,⟨Z1297,Z5095,Z1297,Z1297⟩,⟨Z2235,(R Z5710 u100 100),Z2235,Z2235⟩,⟨Z3093,Z6960,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z646 79),(R Z4374 u90 90),Z7801,(R u79 Z646 79)⟩,⟨Z1480,(R Z5230 u90 90),Z1480,Z1480⟩,⟨(R u113 Z2532 113),Z6054,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3295 127),(R (R Z7082 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z889,(R Z4580 u100 100),Z889,Z889⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5371,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2691,(R Z6331 u108 108),Z2691,Z2691⟩,⟨Z3593,(R (R Z7207 u24 24) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3878,(R (R Z7500 u24 24) u88 88),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1110,(R Z4857 u72 72),Z1110,Z1110⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z5564 u90 90),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u113 Z2947 113),Z6691,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4198 u90 90),Z7604,(R u65 Z441 65)⟩,⟨Z1356,(R Z5126 u126 126),Z1356,Z1356⟩,⟨Z2316,(R Z5761 u100 100),Z2316,Z2316⟩,⟨(R Z3122 u108 108),Z6991,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z696,(R Z4416 u90 90),(R Z7833 u108 108),Z696⟩,⟨Z1503,Z5266,Z1503,Z1503⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6102,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3399,(R Z7102 u108 108),Z3399,Z3399⟩⟩,⟨⟨Z948,Z4664,Z948,Z948⟩,⟨Z1817,Z5409,Z1817,Z1817⟩,⟨(R u113 Z2738 113),(R (R (R Z6383 u24 24) u88 88) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3641,Z7226,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3998 u72 72),(R (R Z7518 u24 24) u88 88),(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),(R Z4887 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2136,(R Z5598 u100 100),Z2136,Z2136⟩,⟨Z2989,(R (R Z6903 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R Z485 u12 12),(R Z4274 u100 100),(R Z7668 u108 108),(R Z485 u12 12)⟩,⟨Z1393,(R (R Z5156 u100 100) u126 126),Z1393,Z1393⟩,⟨(R u38 Z2353 38),(R (R Z5787 u100 100) u126 126),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3195,Z7020,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z727 15),Z4470,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1519,(R Z5306 u126 126),Z1519,Z1519⟩,⟨(R u49 Z2609 49),Z6154,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3488,Z7146,Z3488,Z3488⟩⟩,⟨⟨(R (R Z995 u4 4) u24 24),(R Z4730 u126 126),(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨Z1913,Z5457,Z1913,Z1913⟩,⟨(R (R Z2803 u102 102) u126 126),Z6443,(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩,⟨Z3697,Z7270,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R (R Z7319 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z1051,(R Z4788 u72 72),Z1051,Z1051⟩,⟨Z1978,(R (R Z5520 u90 90) u126 126),Z1978,Z1978⟩,⟨Z2860,Z6594,Z2860,Z2860⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z4048 u72 72) u126 126),(R (R Z7551 u24 24) u88 88),(R (R Z299 u72 72) u102 102)⟩,⟨(R Z1283 u90 90),Z5075,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2184 u98 98) u108 108),Z5661,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u127 Z3056 127),(R (R Z6946 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4342,(R Z7726 u108 108),(R u76 Z594 76)⟩,⟨(R u76 Z1439 76),(R Z5208 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112),(R Z5868 u126 126),(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112)⟩,⟨(R u127 Z3256 127),Z7046,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4542,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1606,Z5340,Z1606,Z1606⟩,⟨Z2667,Z6230,Z2667,Z2667⟩,⟨Z3561,(R (R Z7188 u24 24) u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3854,(R Z7439 u108 108),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1082,(R (R Z4823 u72 72) u90 90),Z1082,Z1082⟩,⟨Z2030,(R Z5540 u90 90),Z2030,Z2030⟩,⟨(R Z2910 u88 88),(R Z6655 u108 108),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z377 u24 24),Z4160,Z7569,(R Z377 u24 24)⟩,⟨Z1301,(R Z5104 u90 90),Z1301,Z1301⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z5715 u100 100),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3097,Z6971,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4384 u90 90) u100 100),(R Z7809 u108 108),(R u79 Z657 79)⟩,⟨Z1490,Z5236,Z1490,Z1490⟩,⟨(R u113 Z2536 113),Z6067,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3299 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z912 u90 90),Z4622,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1770,(R Z5376 u100 100),Z1770,Z1770⟩,⟨(R Z2697 u100 100),(R (R Z6358 u24 24) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3613,(R (R Z7211 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R (R Z7505 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1120,(R (R Z4862 u72 72) u100 100),Z1120,Z1120⟩,⟨(R Z2105 u33 33),(R Z5569 u90 90),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u113 Z2956 113),Z6710,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4242,(R Z7626 u108 108),(R u65 Z450 65)⟩,⟨Z1369,Z5136,Z1369,Z1369⟩,⟨Z2327,(R (R Z5767 u100 100) u126 126),Z2327,Z2327⟩,⟨(R u63 Z3128 63),(R Z7004 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z705,Z4424,Z7842,Z705⟩,⟨Z1507,(R Z5271 u100 100),Z1507,Z1507⟩,⟨(R u113 Z2569 113),(R (R Z6115 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3418,Z7107,Z3418,Z3418⟩⟩,⟨⟨Z952,Z4674,Z952,Z952⟩,⟨Z1824,(R Z5419 u90 90),Z1824,Z1824⟩,⟨(R u113 Z2745 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3647,Z7236,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4006 u72 72),(R (R Z7532 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1174,(R Z4895 u72 72),Z1174,Z1174⟩,⟨(R u34 Z2144 34),(R Z5607 u126 126),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3005,Z6908,Z3005,Z3005⟩⟩,⟨⟨(R u76 Z498 76),Z4286,Z7677,(R u76 Z498 76)⟩,⟨Z1398,Z5173,Z1398,Z1398⟩,⟨(R u38 Z2365 38),Z5821,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3201,Z7026,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z734 15),Z4488,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1534,(R Z5313 u90 90),Z1534,Z1534⟩,⟨(R u113 Z2623 113),Z6162,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3496,Z7157,Z3496,Z3496⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4754 u72 72) u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1922 u102 102),(R Z5468 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),Z6462,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3718,(R Z7284 u108 108),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3826,Z7347,(R u65 Z28 65)⟩,⟨Z1058,(R Z4797 u72 72),Z1058,Z1058⟩,⟨Z2004,(R Z5525 u90 90),Z2004,Z2004⟩,⟨(R Z2883 u24 24),(R Z6611 u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),Z4132,(R (R Z7556 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1289,Z5080,Z1289,Z1289⟩,⟨Z2191,(R Z5670 u100 100),Z2191,Z2191⟩,⟨(R u127 Z3063 127),(R (R Z6951 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z618,Z4350,Z7774,Z618⟩,⟨Z1452,Z5220,Z1452,Z1452⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6034,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7051,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4552 u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1630 u24 24),Z5349,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2672,Z6287,Z2672,Z2672⟩,⟨Z3574,(R Z7197 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R (R Z7489 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z1086,(R Z4831 u72 72),Z1086,Z1086⟩,⟨Z2036,(R (R Z5546 u90 90) u100 100),Z2036,Z2036⟩,⟨(R u49 Z2920 49),Z6670,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z411 1),Z4172,Z7576,(R u1 Z411 1)⟩,⟨Z1305,(R Z5109 u90 90),Z1305,Z1305⟩,⟨Z2250,Z5736,Z2250,Z2250⟩,⟨Z3108,(R Z6977 u108 108),Z3108,Z3108⟩⟩,⟨⟨Z669,(R Z4396 u90 90),Z7815,Z669⟩,⟨Z1494,Z5245,Z1494,Z1494⟩,⟨Z2541,(R Z6082 u108 108),Z2541,Z2541⟩,⟨Z3320,(R (R Z7092 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z917,Z4638,Z917,Z917⟩,⟨(R Z1789 u33 33),(R (R Z5381 u100 100) u126 126),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2701 49),(R (R Z6370 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3617,Z7215,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u100 100),(R Z3980 u72 72),(R (R Z7509 u24 24) u88 88),(R (R (R u68 Z190 68) u72 72) u100 100)⟩,⟨(R Z1124 u88 88),(R (R (R Z4867 u72 72) u100 100) u126 126),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2110,(R (R Z5576 u90 90) u126 126),Z2110,Z2110⟩,⟨Z2976,Z6890,Z2976,Z2976⟩⟩,⟨⟨Z465,(R Z4252 u126 126),Z7640,Z465⟩,⟨Z1376,Z5145,Z1376,Z1376⟩,⟨Z2331,(R Z5772 u100 100),Z2331,Z2331⟩,⟨(R u127 Z3164 127),Z7009,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z715,Z4448,(R Z7846 u108 108),Z715⟩,⟨Z1511,(R (R Z5276 u100 100) u126 126),Z1511,Z1511⟩,⟨(R u113 Z2576 113),Z6135,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3455,Z7119,Z3455,Z3455⟩⟩,⟨⟨Z966,(R Z4692 u126 126),Z966,Z966⟩,⟨(R u34 Z1832 34),(R Z5424 u90 90),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2768,Z6406,Z2768,Z2768⟩,⟨Z3665,Z7247,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z258,(R Z4018 u72 72),(R (R Z7538 u24 24) u88 88),Z258⟩,⟨(R Z1180 u88 88),Z5057,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2149,(R Z5614 u100 100),Z2149,Z2149⟩,⟨(R Z3015 u90 90),(R Z6912 u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z524 15),Z4304,Z7699,(R u15 Z524 15)⟩,⟨Z1405,Z5185,Z1405,Z1405⟩,⟨(R u112 Z2375 112),(R Z5836 u126 126),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u63 Z3233 63),(R Z7030 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4504,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1549 u90 90) u126 126),Z5325,(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u113 Z2634 113),(R (R Z6179 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3510,(R Z7163 u108 108),Z3510,Z3510⟩⟩,⟨⟨Z1011,(R Z4766 u72 72),Z1011,Z1011⟩,⟨(R u38 (R u34 Z1930 34) 38),Z5488,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R u63 Z2826 63),Z6490,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3729,Z7291,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3739,(R (R Z7309 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z1025,(R Z4773 u72 72),Z1025,Z1025⟩,⟨(R u38 (R u34 Z1936 34) 38),(R Z5509 u90 90),(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨(R u127 Z2846 127),Z6570,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z281,(R Z4030 u72 72),(R (R Z7544 u24 24) u88 88),Z281⟩,⟨Z1239,Z5066,Z1239,Z1239⟩,⟨(R u34 Z2154 34),(R Z5637 u126 126),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u63 Z3024 63),(R (R Z6918 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4316 u90 90),(R Z7707 u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1426 76),Z5196,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5844,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),Z7036,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z4516 u100 100),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5332 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2655,Z6211,Z2655,Z2655⟩,⟨Z3536,Z7169,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R (R Z7399 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z1070,(R (R Z4814 u72 72) u90 90),Z1070,Z1070⟩,⟨Z2013,(R (R Z5531 u90 90) u126 126),Z2013,Z2013⟩,⟨Z2897,Z6623,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z344 79),Z4142,(R (R Z7561 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1294,Z5086,Z1294,Z1294⟩,⟨Z2229,Z5700,Z2229,Z2229⟩,⟨Z3086,(R (R Z6957 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z632 15),(R Z4366 u126 126),Z7792,(R u15 Z632 15)⟩,⟨Z1471,(R Z5227 u90 90),Z1471,Z1471⟩,⟨(R u113 Z2529 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),(R (R Z7068 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z886,(R Z4568 u100 100),Z886,Z886⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5363 u100 100),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2684,Z6306,Z2684,Z2684⟩,⟨Z3585,(R (R Z7203 u24 24) u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3874,(R (R (R Z7496 u24 24) u88 88) u108 108),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1102 u24 24),(R (R Z4849 u72 72) u100 100),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u38 Z2046 38),(R Z5560 u90 90),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2940 113),(R Z6683 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4186 u126 126),Z7587,(R u65 Z434 65)⟩,⟨Z1311,Z5116,Z1311,Z1311⟩,⟨(R (R Z2267 u12 12) u48 48),Z5750,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3119,Z6986,Z3119,Z3119⟩⟩,⟨⟨Z692,(R Z4410 u90 90),Z7830,Z692⟩,⟨Z1500,(R Z5258 u100 100),Z1500,Z1500⟩,⟨(R u49 Z2546 49),Z6094,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3393,Z7098,Z3393,Z3393⟩⟩,⟨⟨Z935,Z4652,Z935,Z935⟩,⟨(R Z1813 u100 100),(R Z5402 u126 126),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2731 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3633,(R Z7222 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3992 u72 72),(R (R Z7515 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z1129,(R (R Z4882 u72 72) u126 126),Z1129,Z1129⟩,⟨Z2133,(R (R Z5585 u90 90) u126 126),Z2133,Z2133⟩,⟨Z2986,Z6899,Z2986,Z2986⟩⟩,⟨⟨(R Z482 u12 12),Z4266,Z7661,(R Z482 u12 12)⟩,⟨Z1389,(R Z5152 u100 100),Z1389,Z1389⟩,⟨(R Z2345 u111 111),(R Z5781 u100 100),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3183,Z7015,Z3183,Z3183⟩⟩,⟨⟨(R Z720 u80 80),Z4464,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1516,(R Z5302 u126 126),Z1516,Z1516⟩,⟨(R u49 Z2597 49),Z6147,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3464,(R Z7140 u108 108),Z3464,Z3464⟩⟩,⟨⟨Z974,Z4724,Z974,Z974⟩,⟨(R Z1897 u33 33),Z5436,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R (R Z2800 u102 102) u126 126),Z6434,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3683,Z7264,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R (R Z7316 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z1038,(R (R Z4783 u72 72) u126 126),Z1038,Z1038⟩,⟨(R u38 (R u34 Z1943 34) 38),(R Z5514 u90 90),(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R u127 Z2852 127),Z6587,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4042 u72 72),(R (R Z7548 u24 24) u88 88),(R (R Z296 u72 72) u102 102)⟩,⟨Z1274,(R Z5072 u126 126),Z1274,Z1274⟩,⟨Z2172,(R Z5653 u100 100),Z2172,Z2172⟩,⟨(R u127 Z3049 127),(R Z6941 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4328,Z7722,(R u79 Z556 79)⟩,⟨(R u76 Z1430 76),Z5205,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112),(R Z5852 u126 126),(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112)⟩,⟨(R u127 Z3252 127),Z7041,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z811,Z4532,Z811,Z811⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5337 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2664,Z6222,Z2664,Z2664⟩,⟨Z3553,Z7175,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3847,(R (R Z7409 u24 24) u88 88),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1075,(R (R Z4819 u72 72) u90 90),Z1075,Z1075⟩,⟨(R Z2027 u111 111),(R Z5536 u90 90),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2907 u88 88),Z6643,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4150 u100 100),(R (R Z7565 u24 24) u88 88),(R (R Z374 u4 4) u24 24)⟩,⟨Z1298,(R Z5101 u126 126),Z1298,Z1298⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z5711 u100 100),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3094,Z6962,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z647 79),(R Z4376 u90 90),Z7806,(R u79 Z647 79)⟩,⟨Z1481,(R Z5232 u90 90),Z1481,Z1481⟩,⟨(R u113 Z2533 113),Z6055,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z7083 u24 24) u88 88),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z902,(R Z4584 u100 100),Z902,Z902⟩,⟨(R u38 (R u34 Z1723 34) 38),(R Z5372 u126 126),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R Z2694 u100 100),Z6346,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3594,(R (R Z7208 u24 24) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R (R Z7501 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1111,(R (R Z4858 u72 72) u126 126),Z1111,Z1111⟩,⟨Z2083,(R (R Z5565 u90 90) u126 126),Z2083,Z2083⟩,⟨(R u113 Z2952 113),Z6695,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4202,Z7606,(R u65 Z446 65)⟩,⟨Z1361,Z5127,Z1361,Z1361⟩,⟨Z2318,(R Z5762 u100 100),Z2318,Z2318⟩,⟨(R Z3123 u108 108),Z7001,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z697,(R (R Z4418 u90 90) u126 126),(R Z7834 u108 108),Z697⟩,⟨Z1504,(R Z5267 u126 126),Z1504,Z1504⟩,⟨(R u49 Z2550 49),Z6103,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3412,Z7104,Z3412,Z3412⟩⟩,⟨⟨Z949,Z4668,Z949,Z949⟩,⟨(R u34 Z1819 34),Z5415,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2739 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3642,Z7227,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4000 u72 72),(R (R Z7519 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1167,(R (R Z4888 u72 72) u126 126),Z1167,Z1167⟩,⟨(R u34 Z2138 34),Z5601,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2990,Z6904,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z486 76),(R Z4276 u100 100),Z7670,(R u76 Z486 76)⟩,⟨Z1394,Z5167,Z1394,Z1394⟩,⟨(R u38 Z2356 38),(R (R Z5788 u100 100) u126 126),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3198,Z7021,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z728 15),Z4472,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1520,Z5310,Z1520,Z1520⟩,⟨(R u49 Z2610 49),Z6155,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3489,(R Z7147 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R (R Z996 u4 4) u24 24),(R Z4732 u126 126),(R (R Z996 u4 4) u24 24),(R (R Z996 u4 4) u24 24)⟩,⟨(R Z1918 u102 102),(R Z5463 u126 126),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2804 u102 102) u126 126),Z6446,(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩,⟨Z3699,Z7276,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3797,Z7321,(R u65 Z25 65)⟩,⟨Z1052,(R (R Z4789 u72 72) u100 100),Z1052,Z1052⟩,⟨Z1999,(R Z5521 u90 90),Z1999,Z1999⟩,⟨Z2880,Z6595,Z2880,Z2880⟩⟩,⟨⟨Z300,Z4124,(R (R (R Z7552 u24 24) u88 88) u108 108),Z300⟩,⟨(R Z1285 u90 90),Z5076,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5662 u126 126),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u127 Z3057 127),(R (R Z6947 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4344,Z7731,(R u76 (R u68 Z599 68) 76)⟩,⟨(R u76 Z1440 76),Z5211,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u49 Z2509 49),(R Z5872 u126 126),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),Z7047,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4544,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1627 u24 24),Z5341,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2668,(R (R Z6238 u24 24) u88 88),Z2668,Z2668⟩,⟨Z3563,Z7189,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3858,Z7442,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1083,(R (R Z4824 u72 72) u90 90),Z1083,Z1083⟩,⟨(R u38 Z2031 38),(R (R Z5541 u90 90) u126 126),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R Z2911 u88 88),Z6659,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),Z4164,Z7570,(R (R Z378 u4 4) u24 24)⟩,⟨Z1302,(R (R Z5105 u90 90) u100 100),Z1302,Z1302⟩,⟨(R Z2241 u111 111),(R (R Z5716 u100 100) u126 126),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3099,Z6973,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z658 79),(R Z4390 u90 90),(R Z7810 u108 108),(R u79 Z658 79)⟩,⟨Z1491,(R Z5237 u100 100),Z1491,Z1491⟩,⟨(R u113 Z2537 113),Z6071,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z7088 u24 24) u88 88),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z913,Z4624,Z913,Z913⟩,⟨(R Z1786 u33 33),(R Z5377 u100 100),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R Z2698 u100 100),(R (R Z6359 u24 24) u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3614,(R (R Z7212 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R (R Z7506 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1121,(R (R Z4863 u72 72) u100 100),Z1121,Z1121⟩,⟨(R Z2107 u33 33),(R Z5570 u90 90),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u113 Z2958 113),Z6884,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4244,Z7631,(R u65 Z452 65)⟩,⟨Z1370,(R Z5137 u126 126),Z1370,Z1370⟩,⟨Z2328,(R Z5768 u100 100),Z2328,Z2328⟩,⟨(R u63 Z3140 63),Z7006,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z706,Z4426,(R Z7843 u108 108),Z706⟩,⟨Z1508,(R Z5272 u100 100),Z1508,Z1508⟩,⟨(R u113 Z2571 113),Z6118,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3420,(R Z7113 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z961,Z4676,Z961,Z961⟩,⟨Z1826,(R Z5420 u90 90),Z1826,Z1826⟩,⟨Z2750,(R (R Z6395 u24 24) u88 88),Z2750,Z2750⟩,⟨Z3649,Z7237,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z244,(R Z4008 u72 72),(R (R (R Z7534 u24 24) u88 88) u108 108),Z244⟩,⟨(R Z1176 u88 88),(R Z4896 u72 72),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u34 Z2145 34),(R Z5610 u100 100),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R Z3012 u126 126),Z6909,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u76 Z500 76),Z4288,(R Z7678 u108 108),(R u76 Z500 76)⟩,⟨Z1399,Z5175,Z1399,Z1399⟩,⟨(R u38 Z2366 38),(R Z5822 u126 126),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3202,(R Z7027 u108 108),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z735 15),Z4492,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1540,Z5320,Z1540,Z1540⟩,⟨(R u113 Z2624 113),Z6163,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,(R Z7158 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z1005,(R Z4757 u72 72),Z1005,Z1005⟩,⟨Z1923,(R Z5470 u100 100),Z1923,Z1923⟩,⟨(R u63 Z2815 63),(R Z6474 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3719,(R Z7286 u108 108),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3827,(R Z7348 u108 108),(R u65 Z29 65)⟩,⟨Z1059,(R (R Z4798 u72 72) u126 126),Z1059,Z1059⟩,⟨Z2006,(R Z5526 u90 90),Z2006,Z2006⟩,⟨(R Z2884 u24 24),Z6615,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4134 u90 90),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u15 Z320 15)⟩,⟨Z1290,Z5081,Z1290,Z1290⟩,⟨Z2193,(R (R Z5671 u100 100) u126 126),Z2193,Z2193⟩,⟨Z3068,(R (R Z6952 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z619 15),Z4352,Z7775,(R u15 Z619 15)⟩,⟨Z1464,(R Z5222 u90 90),Z1464,Z1464⟩,⟨(R u113 Z2525 113),Z6035,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,Z7052,Z3264,Z3264⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4558 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1631 u24 24),Z5352,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2673,(R (R Z6294 u24 24) u88 88),Z2673,Z2673⟩,⟨Z3575,Z7199,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R (R Z7490 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z1093,(R Z4836 u72 72),Z1093,Z1093⟩,⟨Z2037,(R (R Z5548 u90 90) u100 100),Z2037,Z2037⟩,⟨(R u49 Z2921 49),(R Z6675 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4178,Z7577,(R u1 Z414 1)⟩,⟨Z1306,(R Z5110 u90 90),Z1306,Z1306⟩,⟨Z2256,(R Z5737 u126 126),Z2256,Z2256⟩,⟨Z3110,Z6978,Z3110,Z3110⟩⟩,⟨⟨Z671,(R Z4398 u90 90),Z7817,Z671⟩,⟨Z1495,Z5247,Z1495,Z1495⟩,⟨(R u49 Z2542 49),(R Z6083 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,(R (R Z7093 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z922,Z4640,Z922,Z922⟩,⟨(R Z1791 u33 33),Z5394,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u49 Z2706 49),(R (R Z6371 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3618,Z7216,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z194,(R Z3982 u72 72),(R (R Z7510 u24 24) u88 88),Z194⟩,⟨(R Z1125 u88 88),(R Z4876 u72 72),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2112,(R Z5578 u90 90),Z2112,Z2112⟩,⟨Z2977,Z6892,Z2977,Z2977⟩⟩,⟨⟨Z476,Z4254,Z7641,Z476⟩,⟨Z1381,Z5146,Z1381,Z1381⟩,⟨Z2340,(R (R Z5773 u100 100) u126 126),Z2340,Z2340⟩,⟨(R u127 Z3165 127),Z7010,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z716,Z4450,(R Z7848 u108 108),Z716⟩,⟨Z1512,Z5295,Z1512,Z1512⟩,⟨(R Z2593 u98 98),Z6138,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3456,Z7122,Z3456,Z3456⟩⟩,⟨⟨Z967,Z4698,Z967,Z967⟩,⟨Z1835,(R Z5425 u90 90),Z1835,Z1835⟩,⟨(R u38 Z2769 38),Z6414,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3672,Z7257,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z261,(R Z4020 u72 72),(R (R Z7539 u24 24) u88 88),Z261⟩,⟨Z1181,(R Z5059 u90 90),Z1181,Z1181⟩,⟨(R u34 Z2150 34),(R Z5615 u100 100),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R (R Z3016 u90 90) u126 126),Z6913,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u15 Z531 15),Z4306,(R Z7700 u108 108),(R u15 Z531 15)⟩,⟨Z1407,(R Z5186 u126 126),Z1407,Z1407⟩,⟨(R u112 Z2378 112),Z5838,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3234 63),Z7031,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4508,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1550 u126 126),(R Z5327 u90 90),(R Z1550 u126 126),(R Z1550 u126 126)⟩,⟨(R u113 Z2635 113),Z6182,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3517,(R Z7164 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z4767 u72 72) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u38 (R u34 Z1931 34) 38),Z5489,(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R u127 Z2834 127),Z6503,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3730,Z7292,Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3741,(R (R Z7313 u24 24) u88 88),(R (R u1 Z18 1) u33 33)⟩,⟨Z1031,(R (R Z4774 u72 72) u100 100),Z1031,Z1031⟩,⟨(R u38 (R u34 Z1937 34) 38),(R Z5510 u90 90),(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨(R u127 Z2847 127),Z6579,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z290,(R Z4032 u72 72),(R (R Z7545 u24 24) u88 88),Z290⟩,⟨Z1248,Z5068,Z1248,Z1248⟩,⟨(R u34 Z2156 34),Z5641,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u63 Z3025 63),(R (R Z6932 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4318,Z7710,(R u79 Z550 79)⟩,⟨Z1427,Z5197,Z1427,Z1427⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5846 u126 126),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),Z7038,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4522,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5333 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2656,(R Z6214 u108 108),Z2656,Z2656⟩,⟨Z3540,Z7171,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3832,(R (R Z7400 u24 24) u88 88),Z35⟩,⟨Z1071,(R (R Z4815 u72 72) u90 90),Z1071,Z1071⟩,⟨Z2016,(R (R Z5532 u90 90) u100 100),Z2016,Z2016⟩,⟨Z2899,Z6626,Z2899,Z2899⟩⟩,⟨⟨(R u79 Z346 79),Z4144,(R (R Z7562 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1295,(R Z5087 u126 126),Z1295,Z1295⟩,⟨Z2230,(R Z5707 u126 126),Z2230,Z2230⟩,⟨Z3087,(R (R Z6958 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z634 15),(R Z4370 u90 90),Z7794,(R u15 Z634 15)⟩,⟨Z1478,(R Z5228 u90 90),Z1478,Z1478⟩,⟨(R u113 Z2530 113),(R (R Z6047 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),Z7069,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z887,(R Z4570 u100 100),Z887,Z887⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5366,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2686,Z6326,Z2686,Z2686⟩,⟨Z3589,(R (R Z7204 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3875,(R (R Z7498 u24 24) u88 88),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1107,(R Z4852 u72 72),Z1107,Z1107⟩,⟨Z2049,(R Z5561 u90 90),Z2049,Z2049⟩,⟨(R u113 Z2943 113),(R Z6686 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4188 u126 126),Z7597,(R u65 Z437 65)⟩,⟨Z1341,(R Z5117 u100 100),Z1341,Z1341⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z5751 u126 126),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨(R Z3120 u108 108),(R Z6987 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z694,(R Z4412 u90 90),Z7831,Z694⟩,⟨Z1501,Z5261,Z1501,Z1501⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6095,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3395,Z7100,Z3395,Z3395⟩⟩,⟨⟨Z941,Z4654,Z941,Z941⟩,⟨(R Z1814 u100 100),Z5405,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2732 113),(R (R Z6379 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3637,Z7224,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z3994 u72 72) u90 90),(R (R Z7516 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1142,(R Z4883 u72 72),Z1142,Z1142⟩,⟨Z2134,(R (R Z5586 u90 90) u126 126),Z2134,Z2134⟩,⟨Z2987,Z6900,Z2987,Z2987⟩⟩,⟨⟨(R Z483 u12 12),Z4270,(R Z7662 u108 108),(R Z483 u12 12)⟩,⟨Z1390,(R Z5154 u100 100),Z1390,Z1390⟩,⟨(R Z2347 u111 111),(R (R Z5782 u100 100) u126 126),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3189,(R Z7017 u108 108),Z3189,Z3189⟩⟩,⟨⟨(R Z721 u80 80),(R Z4466 u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1517,Z5304,Z1517,Z1517⟩,⟨(R u49 Z2598 49),(R Z6150 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,Z7142,Z3465,Z3465⟩⟩,⟨⟨Z979,(R Z4726 u126 126),Z979,Z979⟩,⟨Z1911,Z5447,Z1911,Z1911⟩,⟨(R Z2801 u126 126),Z6438,(R Z2801 u126 126),(R Z2801 u126 126)⟩,⟨Z3684,Z7266,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R (R Z7317 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z1046,(R (R Z4785 u72 72) u90 90),Z1046,Z1046⟩,⟨(R u38 Z1948 38),(R Z5515 u90 90),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2855,Z6590,Z2855,Z2855⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4044 u72 72),(R (R Z7549 u24 24) u88 88),(R (R Z297 u72 72) u102 102)⟩,⟨Z1280,Z5073,Z1280,Z1280⟩,⟨Z2181,Z5656,Z2181,Z2181⟩,⟨(R u127 Z3050 127),Z6943,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4330 u100 100),(R Z7723 u108 108),(R u79 Z557 79)⟩,⟨(R u76 Z1437 76),Z5206,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112),Z5860,(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112)⟩,⟨(R u127 Z3253 127),Z7042,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4534,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5338 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2665,Z6223,Z2665,Z2665⟩,⟨Z3555,(R Z7183 u108 108),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3848,(R (R Z7410 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z1076,(R (R Z4820 u72 72) u90 90),Z1076,Z1076⟩,⟨(R Z2028 u111 111),(R Z5537 u90 90),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2908 u88 88),Z6647,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z375 u4 4),(R Z4152 u100 100),(R (R Z7566 u24 24) u88 88),(R Z375 u4 4)⟩,⟨Z1299,(R Z5102 u90 90),Z1299,Z1299⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z5712 u100 100),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3095,Z6965,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z648 79),(R Z4378 u90 90),Z7807,(R u79 Z648 79)⟩,⟨Z1482,(R Z5233 u90 90),Z1482,Z1482⟩,⟨(R u113 Z2534 113),Z6058,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3297 127),(R (R Z7084 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z903,(R (R Z4586 u100 100) u126 126),Z903,Z903⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5374 u100 100),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2695,(R (R Z6350 u24 24) u88 88),Z2695,Z2695⟩,⟨Z3595,(R (R Z7209 u24 24) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R (R Z7503 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1112,(R (R Z4860 u72 72) u100 100),Z1112,Z1112⟩,⟨Z2084,(R Z5566 u90 90),Z2084,Z2084⟩,⟨(R u113 Z2953 113),Z6703,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4210,Z7617,(R u65 Z447 65)⟩,⟨Z1364,(R Z5128 u100 100),Z1364,Z1364⟩,⟨Z2319,(R Z5765 u100 100),Z2319,Z2319⟩,⟨Z3124,Z7002,Z3124,Z3124⟩⟩,⟨⟨Z702,(R (R Z4420 u90 90) u126 126),(R Z7835 u108 108),Z702⟩,⟨Z1505,(R Z5269 u100 100),Z1505,Z1505⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6110,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3413,Z7105,Z3413,Z3413⟩⟩,⟨⟨Z950,(R Z4670 u126 126),Z950,Z950⟩,⟨(R u34 Z1820 34),(R Z5416 u126 126),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2743 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3644,Z7231,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4002 u72 72),(R (R Z7520 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1168,(R Z4892 u72 72),Z1168,Z1168⟩,⟨Z2140,Z5605,Z2140,Z2140⟩,⟨Z2991,Z6905,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z489 76),Z4282,Z7672,(R u76 Z489 76)⟩,⟨Z1395,Z5170,Z1395,Z1395⟩,⟨(R u38 Z2357 38),Z5817,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3199,(R Z7022 u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z731 15),(R Z4476 u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1528,(R Z5311 u126 126),Z1528,Z1528⟩,⟨(R u113 Z2621 113),Z6158,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3493,Z7148,Z3493,Z3493⟩⟩,⟨⟨Z998,(R Z4751 u72 72),Z998,Z998⟩,⟨(R Z1919 u102 102),(R Z5465 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2805 u102 102) u126 126),Z6450,(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩,⟨Z3703,Z7277,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,Z7331,(R u65 Z26 65)⟩,⟨Z1053,(R Z4792 u72 72),Z1053,Z1053⟩,⟨Z2001,(R (R Z5522 u90 90) u100 100),Z2001,Z2001⟩,⟨(R Z2881 u24 24),Z6598,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z302 15),Z4126,(R (R Z7554 u24 24) u88 88),(R u15 Z302 15)⟩,⟨(R Z1286 u90 90),Z5077,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5665 u100 100),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u127 Z3061 127),(R (R Z6948 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4346,Z7769,(R u76 (R u68 Z605 68) 76)⟩,⟨(R Z1442 u90 90),(R Z5212 u100 100),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2511 49),Z6030,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),(R Z7048 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4546,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1628 u24 24),(R Z5342 u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2670,(R Z6275 u108 108),Z2670,Z2670⟩,⟨Z3566,Z7191,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3859,Z7472,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1084,(R (R (R Z4825 u72 72) u90 90) u126 126),Z1084,Z1084⟩,⟨(R u38 Z2033 38),(R (R Z5543 u90 90) u100 100),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2912,Z6663,Z2912,Z2912⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),Z4168,Z7571,(R (R Z379 u4 4) u24 24)⟩,⟨Z1303,(R Z5107 u90 90),Z1303,Z1303⟩,⟨Z2244,Z5732,Z2244,Z2244⟩,⟨Z3101,Z6974,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z659 79),(R Z4392 u90 90),(R Z7811 u108 108),(R u79 Z659 79)⟩,⟨Z1492,Z5240,Z1492,Z1492⟩,⟨(R u113 Z2538 113),Z6078,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,(R (R (R Z7090 u24 24) u88 88) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z914 u90 90),Z4628,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1787 u33 33),(R Z5379 u100 100),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R Z2699 u100 100),(R (R Z6366 u24 24) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3615,(R (R Z7213 u24 24) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3886,(R (R (R Z7507 u24 24) u88 88) u108 108),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1122,(R (R Z4865 u72 72) u100 100),Z1122,Z1122⟩,⟨(R Z2108 u33 33),(R (R Z5571 u90 90) u126 126),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2961,Z6885,Z2961,Z2961⟩⟩,⟨⟨Z455,Z4246,Z7634,Z455⟩,⟨Z1371,(R Z5138 u100 100),Z1371,Z1371⟩,⟨Z2329,(R Z5769 u100 100),Z2329,Z2329⟩,⟨(R u127 Z3162 127),Z7007,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z707,(R Z4430 u100 100),(R Z7844 u108 108),Z707⟩,⟨Z1509,(R Z5274 u100 100),Z1509,Z1509⟩,⟨(R u113 Z2572 113),Z6122,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3451,Z7116,Z3451,Z3451⟩⟩,⟨⟨Z964,Z4684,Z964,Z964⟩,⟨(R u34 Z1829 34),(R (R Z5421 u90 90) u100 100),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨Z2753,(R (R Z6398 u24 24) u88 88),Z2753,Z2753⟩,⟨Z3654,(R Z7243 u108 108),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4010 u72 72) u100 100),(R (R Z7536 u24 24) u88 88),Z247⟩,⟨(R Z1177 u88 88),(R (R Z4897 u72 72) u126 126),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2146,(R Z5611 u100 100),Z2146,Z2146⟩,⟨(R (R Z3013 u90 90) u126 126),Z6910,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R Z510 u90 90),Z4294,Z7683,(R Z510 u90 90)⟩,⟨Z1401,Z5176,Z1401,Z1401⟩,⟨Z2367,Z5823,Z2367,Z2367⟩,⟨Z3203,(R Z7028 u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z737 15),Z4496,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1547 u90 90),Z5321,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2632 113),Z6166,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3500,Z7161,Z3500,Z3500⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4758 u72 72) u100 100),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u38 (R u34 Z1925 34) 38),(R Z5471 u100 100),(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R u63 Z2823 63),Z6482,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3725,Z7288,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3828,Z7352,(R u65 Z30 65)⟩,⟨Z1063,(R (R Z4799 u72 72) u90 90),Z1063,Z1063⟩,⟨Z2007,(R Z5527 u90 90),Z2007,Z2007⟩,⟨(R Z2885 u24 24),Z6618,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4136 u90 90),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u79 Z340 79)⟩,⟨Z1291,Z5082,Z1291,Z1291⟩,⟨Z2198,Z5690,Z2198,Z2198⟩,⟨Z3071,(R (R (R Z6954 u24 24) u88 88) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z621 15),Z4358,Z7779,(R u15 Z621 15)⟩,⟨Z1468,(R Z5223 u90 90),Z1468,Z1468⟩,⟨(R u113 Z2526 113),Z6039,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R (R Z7054 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z864,(R Z4560 u100 100),Z864,Z864⟩,⟨Z1645,(R Z5353 u100 100),Z1645,Z1645⟩,⟨Z2678,(R (R Z6295 u24 24) u88 88),Z2678,Z2678⟩,⟨Z3577,Z7200,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R (R Z7492 u24 24) u88 88),(R u65 Z69 65)⟩,⟨Z1094,(R Z4842 u72 72),Z1094,Z1094⟩,⟨Z2040,(R (R Z5549 u90 90) u100 100),Z2040,Z2040⟩,⟨(R u49 Z2930 49),(R Z6678 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4180,Z7579,(R u1 Z415 1)⟩,⟨Z1307,(R Z5112 u90 90),Z1307,Z1307⟩,⟨(R Z2263 u48 48),Z5740,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3112,Z6980,Z3112,Z3112⟩⟩,⟨⟨Z683,(R Z4400 u90 90),(R Z7824 u108 108),Z683⟩,⟨Z1496,(R Z5248 u100 100),Z1496,Z1496⟩,⟨(R u49 Z2543 49),Z6086,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,(R (R Z7094 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z925,Z4644,Z925,Z925⟩,⟨Z1808,Z5397,Z1808,Z1808⟩,⟨(R u49 Z2707 49),(R (R Z6373 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3619,Z7218,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3986 u72 72),(R (R Z7511 u24 24) u88 88),(R u1 Z200 1)⟩,⟨(R Z1126 u88 88),(R Z4878 u72 72),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2113,(R Z5579 u90 90),Z2113,Z2113⟩,⟨Z2978,Z6893,Z2978,Z2978⟩⟩,⟨⟨Z478,(R Z4258 u90 90),Z7642,Z478⟩,⟨Z1382,(R Z5147 u126 126),Z1382,Z1382⟩,⟨(R Z2342 u111 111),(R Z5774 u100 100),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3166 127),(R Z7011 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z717,Z4452,Z7849,Z717⟩,⟨Z1513,Z5296,Z1513,Z1513⟩,⟨Z2594,Z6139,Z2594,Z2594⟩,⟨Z3458,(R Z7123 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z969,Z4700,Z969,Z969⟩,⟨(R Z1843 u4 4),(R Z5428 u90 90),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u38 Z2773 38),Z6418,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3677,Z7259,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u38 Z262 38),(R Z4022 u72 72),(R (R (R Z7541 u24 24) u88 88) u108 108),(R u38 Z262 38)⟩,⟨Z1235,Z5060,Z1235,Z1235⟩,⟨(R u34 Z2151 34),(R (R Z5616 u100 100) u126 126),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R (R Z3017 u90 90) u126 126),Z6914,(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4310 u126 126),Z7702,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1409,(R Z5192 u126 126),Z1409,Z1409⟩,⟨Z2381,Z5840,Z2381,Z2381⟩,⟨(R u63 Z3238 63),Z7032,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4510 u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1551 u90 90) u126 126),(R Z5328 u90 90),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u113 Z2636 113),Z6186,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3525,(R Z7165 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4768 u72 72),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u38 Z1933 38),Z5491,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2837 127),Z6511,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3733,(R (R Z7293 u24 24) u88 88),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31481 ok31481)
