import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s34260 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 9002839845076273135624) (lf 57349)) (node (lf 1319055) (lf 1116998271643877440) (lf 1098993765584617520) (lf 1319055)) (node (lf 2072765) (lf 6863008542915004121128) (lf 2072765) (lf 2072765)) (node (lf 7852564549) (lf 909804096918732812) (lf 7852564549) (lf 7852564549))) (node (node (lf 22541666230281) (lf 3506491) (lf 945832894810177548) (lf 22541666230281)) (node (lf 22542605918217) (lf 9150287701274697891856) (lf 945863681135755332) (lf 22542605918217)) (node (lf 7047028807) (lf 8855364992568851546158) (lf 7047028807) (lf 7047028807)) (node (lf 8389533805) (lf 891817740720455718) (lf 8389533805) (lf 8389533805))) (node (node (lf 26939175837705) (lf 3342709) (lf 93461709930532) (lf 26939175837705)) (node (lf 1071961176664260774) (lf 9298239956233342550032) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396716473472877395984) (lf 9298239979323086733370) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 139104933028069) (lf 882810542942093372) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 18143619751945) (lf 878301993364799516) (lf 9002920926362240368678) (lf 18143619751945)) (node (lf 35737953558569) (lf 6715371533333206204444) (lf 35737953558569) (lf 35737953558569)) (node (lf 50033349713947) (lf 1135039055815114848) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846119099) (lf 134155184103540) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597575) (lf 3522845) (lf 990902977823326216) (lf 1597575)) (node (lf 2214797329) (lf 113262784675918) (lf 1098999267303784498) (lf 2214797329)) (node (lf 96718788228421268288176160) (lf 864783493874843688) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040927463) (lf 105013292957716) (lf 16040927463) (lf 16040927463))) (node (node (lf 92368641532036) (lf 3162439) (lf 747678909252026388) (lf 92368641532036)) (node (lf 57727649128457) (lf 783705504831881232) (lf 1044946171472969802) (lf 57727649128457)) (node (lf 129207314800843) (lf 837769592691966006) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 945860936517435434) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570207763) (lf 3383707) (lf 945857082320945188) (lf 5570207763)) (node (lf 11216124826914795094032) (lf 927833887449874456) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 133605092909203) (lf 8855401031261475225664) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986798647) (lf 945863680263340100) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550643867) (lf 981891932425502760) (lf 9002812842170206535722) (lf 12550643867)) (node (lf 12953526441) (lf 6863008536317934354460) (lf 12953526441) (lf 12953526441)) (node (lf 121510733455517) (lf 12818677855) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872513900345000124) (lf 9002641686692668473352) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 990873291277369356) (lf 4630814725)) (node (lf 1466531) (lf 131948912312355) (lf 891813888537444408) (lf 1466531)) (node (lf 1663171) (lf 8855401018067335692328) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487820840) (lf 1044940126843371540) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624500363) (lf 3424597) (lf 801722104780570644) (lf 13624500363)) (node (lf 32438747488267) (lf 837748700360425488) (lf 32438747488267) (lf 32438747488267)) (node (lf 7315431437) (lf 8855392018564662329398) (lf 7315431437) (lf 7315431437)) (node (lf 140753663541480) (lf 14765514800) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 15944596496389) (lf 864780748316999696) (lf 120960372588580) (lf 15944596496389)) (node (lf 12416606357) (lf 1116992771199516696) (lf 12416606357) (lf 12416606357)) (node (lf 121510330785989) (lf 117654187327560) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528306077753) (lf 122610312069190) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10478020867438799962124) (lf 963877534318641198) (lf 882806686598234160) (lf 10478020867438799962124)) (node (lf 103916399648939) (lf 8855301932278463594524) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 860290892048072712) (lf 1827023) (lf 1827023)) (node (lf 2056415) (lf 882780298319003656) (lf 2056415) (lf 2056415)))) (node (node (node (lf 79187223900077411688054791) (lf 3244337) (lf 7748461250260765179916) (lf 79187223900077411688054791)) (node (lf 100617059377319) (lf 79169669234704) (lf 990902981312987196) (lf 100617059377319)) (node (lf 56630687883271) (lf 7822257252446690033710) (lf 56630687883271) (lf 56630687883271)) (node (lf 1117024664621465768) (lf 111063492804644) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 3154239495) (lf 3260771) (lf 909808495837659156) (lf 3154239495)) (node (lf 1433647) (lf 1116971880478736400) (lf 1433647) (lf 1433647)) (node (lf 6510207049) (lf 9298023806540972556346) (lf 6510207049) (lf 6510207049)) (node (lf 16846315699) (lf 122610311905330) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677910035) (lf 100066497314840) (lf 7231925408891845099558) (lf 1677910035)) (node (lf 31339772796967) (lf 136347495497752) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104422856248573974) (lf 1135020364117311566) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303956185273) (lf 1098989372571549770) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6936696433977169445004) (lf 1135014320695902262) (lf 120959432949808) (lf 6936696433977169445004)) (node (lf 12953559227) (lf 1116978477548699676) (lf 12953559227) (lf 12953559227)) (node (lf 1892515) (lf 1098983321566609416) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 846751500763267080) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 90119) (lf 3293453) (lf 846751503984590856) (lf 90119)) (node (lf 1269903) (lf 113260637044808) (lf 127550597431344) (lf 1269903)) (node (lf 532543) (lf 819747497601056808) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 120955675074572) (lf 15638241477) (lf 15638241477))) (node (node (lf 79790579942186610048679940) (lf 3375425) (lf 1098999264753647628) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 6862945479326081286160) (lf 1098999268511744068) (lf 57727649128487)) (node (lf 4899512329) (lf 9298113871936450363438) (lf 4899512329) (lf 4899512329)) (node (lf 7584211047) (lf 120957419905062) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473609) (lf 3449251) (lf 107756703318052) (lf 3288473609)) (node (lf 35737416622121) (lf 819740897712504856) (lf 35737416622121) (lf 35737416622121)) (node (lf 63227757748243) (lf 1080969471201968192) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712114389) (lf 120959098388540) (lf 16712114389) (lf 16712114389))) (node (node (lf 10330320810210796666888) (lf 89620667432988) (lf 1044956070969933862) (lf 10330320810210796666888)) (node (lf 66524279136297) (lf 7822176177757792567324) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139091) (lf 105012756471820) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084797) (lf 127550597431391) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1335443) (lf 3473695) (lf 1044956068956667912) (lf 1335443)) (node (lf 6509830161) (lf 1117005970372755534) (lf 7231970454783723536440) (lf 6509830161)) (node (lf 869299194305118368) (lf 927833887450136616) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911047) (lf 882810540257738772) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885804043) (lf 3293511) (lf 765693307761541140) (lf 2885804043)) (node (lf 89464347826477860678582280) (lf 8855220860888101011472) (lf 1044950569519480914) (lf 89464347826477860678582280)) (node (lf 1053955576127045770) (lf 7822284278442500816950) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974385) (lf 1044940128319766570) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 3506559) (lf 103361341259812) (lf 10134659219)) (node (lf 63225878470707) (lf 1134999473395925016) (lf 63225878470707) (lf 63225878470707)) (node (lf 8929206032956583854226) (lf 1116998268757999680) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130775) (lf 1044942878508122180) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627467) (lf 1116999921246863400) (lf 990899681570095146) (lf 12550627467)) (node (lf 1116998273120780456) (lf 819740900531290140) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 121510666338460) (lf 666607515869544456) (lf 121510666338460) (lf 121510666338460)) (node (lf 1056863) (lf 6567707497755597504520) (lf 1056863) (lf 1056863)))) (node (node (node (lf 10000375941) (lf 3506473) (lf 882782497342259212) (lf 10000375941)) (node (lf 10773348921001831055364) (lf 136352529055840) (lf 8560235107285029503032) (lf 10773348921001831055364)) (node (lf 97926681115941660810297348) (lf 1116985074618466344) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205353373736) (lf 81371108990996) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9887580933094851559428) (lf 3359067) (lf 990893083023835156) (lf 9887580933094851559428)) (node (lf 10994736881380117200906) (lf 9297996761853464100880) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717255) (lf 981884780768084022) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255348851) (lf 127550328922160) (lf 8255348851) (lf 8255348851))) (node (node (lf 10182981044251920580612) (lf 927848735286345744) (lf 127550597431332) (lf 10182981044251920580612)) (node (lf 16443138197) (lf 102261024309272) (lf 16443138197) (lf 16443138197)) (node (lf 14832804037) (lf 131948912312392) (lf 14832804037) (lf 14832804037)) (node (lf 16712130805) (lf 108858899685446) (lf 16712130805) (lf 16712130805))) (node (node (lf 103914386186389) (lf 1080971124630487086) (lf 120958627545136) (lf 103914386186389)) (node (lf 9224227824150620029098) (lf 85768350007324) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876647) (lf 891787499385962504) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 1044909887320260616) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355786375) (lf 3195187) (lf 7748479264659274694668) (lf 13355786375)) (node (lf 127005875314855) (lf 1116971880478343184) (lf 7453376426261984362564) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 7822284274044454305838) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742795) (lf 14967078948) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956871) (lf 3178857) (lf 120956212051988) (lf 9731956871)) (node (lf 26941189316623) (lf 9150512881256066826256) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510206993) (lf 1135009369000837178) (lf 6510206993) (lf 6510206993)) (node (lf 66528306159701) (lf 860290895269298232) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3691175955) (lf 13086818328) (lf 7305739406784581795878) (lf 3691175955)) (node (lf 93696104730989123407855638) (lf 116554675683352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577650887) (lf 981901273442500692) (lf 16577650887) (lf 16577650887)) (node (lf 8389615723) (lf 1044950575089516626) (lf 8389615723) (lf 8389615723))) (node (node (lf 8117414155484147122316) (lf 102265520914490) (lf 909835981346619440) (lf 8117414155484147122316)) (node (lf 1548475) (lf 9298275991627431346204) (lf 1548475) (lf 1548475)) (node (lf 1990851) (lf 76972189581324) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 945830694041813000) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1106053) (lf 3375385) (lf 990899679288393736) (lf 1106053)) (node (lf 1564815) (lf 10939531336) (lf 9002857882564526833714) (lf 1564815)) (node (lf 1581247) (lf 837761894499958824) (lf 1581247) (lf 1581247)) (node (lf 7449944167) (lf 105012756578316) (lf 7449944167) (lf 7449944167))) (node (node (lf 79791760605869320014209028) (lf 3506497) (lf 81367081975828) (lf 79791760605869320014209028)) (node (lf 31339370061861) (lf 7822176171160722800656) (lf 909835983628353606) (lf 31339370061861)) (node (lf 1663051) (lf 1116988373153349678) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 91266713640998) (lf 7449731119) (lf 7449731119))) (node (node (lf 720655664502898824) (lf 3219847) (lf 14764343332) (lf 720655664502898824)) (node (lf 62126769446959) (lf 85768349646872) (lf 62126769446959) (lf 62126769446959)) (node (lf 102158438020455122562727954) (lf 927847082797678656) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9298276040563618513108) (lf 1044938474623066172) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1946378259) (lf 1135014318951071772) (lf 801734195516145706) (lf 1946378259)) (node (lf 66524816023577) (lf 9150341751067296202780) (lf 66524816023577) (lf 66524816023577)) (node (lf 120410684874907) (lf 12818571312) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227619388) (lf 134148204101727) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 872488965) (lf 3195173) (lf 9003056017858387312648) (lf 872488965)) (node (lf 12953329809) (lf 1080980471888609364) (lf 7748515317645549535288) (lf 12953329809)) (node (lf 1153027620231119008) (lf 1116985074618269736) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15503777959) (lf 909832138022010900) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3211601) (lf 909808493555744788) (lf 9597722763)) (node (lf 128105521160329) (lf 7084369458605781860368) (lf 134155183489132) (lf 128105521160329)) (node (lf 893003) (lf 9150449851752004452406) (lf 893003) (lf 893003)) (node (lf 62129722695729) (lf 105015306240048) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013723795) (lf 107212047581200) (lf 120959432949796) (lf 12013723795)) (node (lf 12550856883) (lf 95663954444312) (lf 12550856883) (lf 12550856883)) (node (lf 46734814781461) (lf 9298276011418640646208) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 107759388057668) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286173) (lf 878304193596047406) (lf 120957688447018) (lf 1286173)) (node (lf 67624059232307) (lf 7822257242551085383708) (lf 67624059232307) (lf 67624059232307)) (node (lf 138553297895580) (lf 860278797419986952) (lf 138553297895580) (lf 138553297895580)) (node (lf 115457138689183988937637950) (lf 7305577260705321746440) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1006706695) (lf 3326251) (lf 76973061996556) (lf 1006706695)) (node (lf 56628540153895) (lf 1117024662070427760) (lf 1098999267706437688) (lf 56628540153895)) (node (lf 125357547602052) (lf 9298275998224501112872) (lf 125357547602052) (lf 125357547602052)) (node (lf 136905372803301) (lf 105014769303588) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10537279629) (lf 3375457) (lf 846758101054357524) (lf 10537279629)) (node (lf 15772115115) (lf 7896071233846752313360) (lf 15772115115) (lf 15772115115)) (node (lf 999912930287337614) (lf 9150666024534118629430) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8255332403) (lf 860288695843356722) (lf 8255332403) (lf 8255332403))) (node (node (lf 117108525670547) (lf 107212048171024) (lf 828753594659766310) (lf 117108525670547)) (node (lf 16443220117) (lf 981890277923356696) (lf 16443220117) (lf 16443220117)) (node (lf 14295802005) (lf 1135039055815114824) (lf 14295802005) (lf 14295802005)) (node (lf 16712130745) (lf 120959836610634) (lf 16712130745) (lf 16712130745))) (node (node (lf 103914654638229) (lf 864791194952532022) (lf 882808885621522480) (lf 103914654638229)) (node (lf 1548349) (lf 927827291588378652) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 120955406376968) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 7231871349203642138632) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355901063) (lf 3359031) (lf 9002893890470824935436) (lf 13355901063)) (node (lf 6715398561535624495238) (lf 6715317483540607893520) (lf 9002902928456405270596) (lf 6715398561535624495238)) (node (lf 1035945575865442498) (lf 9150449847353957941294) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7181262891) (lf 7248535588) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706443) (lf 3309933) (lf 1098959680724369428) (lf 13892706443)) (node (lf 91276186993368266130636814) (lf 9298113855443775946768) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 598033) (lf 9298113878533520130106) (lf 598033) (lf 598033)) (node (lf 13724936103172250681444) (lf 909832140437930040) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282159251) (lf 117660831105048) (lf 990899681301659686) (lf 12282159251)) (node (lf 101717107859607) (lf 117654187327512) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711868629) (lf 9298239993616737894484) (lf 16711868629) (lf 16711868629)) (node (lf 16980599027) (lf 1098993770618060882) (lf 16980599027) (lf 16980599027))) (node (node (lf 221207) (lf 107215269199936) (lf 108858899480624) (lf 221207)) (node (lf 16980091067) (lf 783718698971414568) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 860285394758287372) (lf 1876069) (lf 1876069)) (node (lf 1157563659344281792) (lf 1098953083654111240) (lf 1157563659344281792) (lf 1157563659344281792))))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 990900778800037896) (lf 1597573)) (node (lf 2214830105) (lf 136352529055816) (lf 9002902918560800620594) (lf 2214830105)) (node (lf 1581121) (lf 864783492264230952) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 1098955282677751820) (lf 7449927719) (lf 7449927719))) (node (node (lf 79174032212100) (lf 3195205) (lf 81371108507668) (lf 79174032212100)) (node (lf 57728185999397) (lf 9297915697060171284496) (lf 1044943972449714246) (lf 57728185999397)) (node (lf 7181393995) (lf 9298276001523035996206) (lf 7181393995) (lf 7181393995)) (node (lf 16175194319) (lf 860288695306485802) (lf 16175194319) (lf 16175194319))) (node (node (lf 87970662154376) (lf 3441021) (lf 1098976173398310948) (lf 87970662154376)) (node (lf 62125695639569) (lf 819747494782369816) (lf 62125695639569) (lf 62125695639569)) (node (lf 118211795902611) (lf 8855392024062220468288) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147447) (lf 909834889686761540) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107127819) (lf 878307491728326696) (lf 1044928579018031146) (lf 6107127819)) (node (lf 12416639145) (lf 7822203199355556839452) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675162) (lf 107764958093380) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 6789032397843495747592) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 6936642381429482881036) (lf 1409392645)) (node (lf 352291) (lf 1080981571400237142) (lf 9002893914660080746552) (lf 352291)) (node (lf 614467) (lf 954855486422417448) (lf 614467) (lf 614467)) (node (lf 66528037642313) (lf 945837291984273428) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476787339) (lf 3195219) (lf 81371108605972) (lf 11476787339)) (node (lf 1044936279962468488) (lf 8855256889685120040976) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7315480589) (lf 1116992771199664182) (lf 7315480589) (lf 7315480589)) (node (lf 140753663541480) (lf 107758515421232) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161436819) (lf 878294295977984016) (lf 1044943972181000228) (lf 14161436819)) (node (lf 16308986035) (lf 954863182198259736) (lf 16308986035) (lf 16308986035)) (node (lf 14832804051) (lf 1135020364117164104) (lf 14832804051) (lf 14832804051)) (node (lf 66528440393833) (lf 909835989198389318) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 33537050976269) (lf 95668450951214) (lf 1044932977064558640) (lf 33537050976269)) (node (lf 94902964506261946789871642) (lf 864776895194464284) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778327) (lf 105012487651336) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 9002677715489687502856) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4764852231) (lf 3506479) (lf 120955674689548) (lf 4764852231)) (node (lf 88858040197222780681601030) (lf 783705503086870544) (lf 7453367414664683094076) (lf 88858040197222780681601030)) (node (lf 47834058006599) (lf 819750796135940142) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117024664621465828) (lf 105015977410596) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3154255887) (lf 3514795) (lf 8560172037099036901396) (lf 3154255887)) (node (lf 12617859212) (lf 9298023783451228373008) (lf 12617859212) (lf 12617859212)) (node (lf 647241) (lf 7822284280641524072506) (lf 647241) (lf 647241)) (node (lf 16443662547) (lf 891817741525762098) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295474325) (lf 1135014318145765392) (lf 120957419520038) (lf 14295474325)) (node (lf 134152768077972) (lf 1135012667535654936) (lf 134152768077972) (lf 134152768077972)) (node (lf 134704470204565) (lf 8855401038958056620110) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114409) (lf 1044957722653294666) (lf 16712114409) (lf 16712114409))) (node (node (lf 103914386137229) (lf 100066497658934) (lf 103361341259824) (lf 103914386137229)) (node (lf 68723839311901) (lf 9150539909450900865052) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876131) (lf 1044940126038065160) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 747672312182259720) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13745036271623) (lf 3277113) (lf 8560199054298754662412) (lf 13745036271623)) (node (lf 8486322024707295297670) (lf 7600761199080276983824) (lf 909834884116725828) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 1080959575597318190) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 860285396503117862) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842263877932630150) (lf 3178869) (lf 909818389160312868) (lf 7600842263877932630150)) (node (lf 91277957943849737030778894) (lf 1080943082923098128) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7584096329) (lf 1080966172667281466) (lf 7584096329) (lf 7584096329)) (node (lf 16712114419) (lf 1044940129259290680) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429905047) (lf 136350381572120) (lf 7748524314949199642662) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 138546787385368) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2031830) (lf 1135024762163822678) (lf 2031830) (lf 2031830)) (node (lf 16846315739) (lf 14764834879) (lf 16846315739) (lf 16846315739))) (node (node (lf 778263) (lf 105564055797824) (lf 1098989367538040880) (lf 778263)) (node (lf 12953559197) (lf 783718700582027304) (lf 12953559197) (lf 12953559197)) (node (lf 7047258149) (lf 882782499154460684) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 7453313342881852227592) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3227913) (lf 7231970428395444469768) (lf 90117)) (node (lf 1564833) (lf 1116999922857476160) (lf 127558113624112) (lf 1564833)) (node (lf 16980091037) (lf 7084369471799921393704) (lf 16980091037) (lf 16980091037)) (node (lf 7852564517) (lf 945860934504169484) (lf 7852564517) (lf 7852564517))) (node (node (lf 40133852274697) (lf 3522875) (lf 9002956940865608237068) (lf 40133852274697)) (node (lf 57727112241189) (lf 9297861653864642740240) (lf 9002956971651933814852) (lf 57727112241189)) (node (lf 4899528713) (lf 954858784957300782) (lf 4899528713) (lf 4899528713)) (node (lf 8389501029) (lf 909832139229970470) (lf 8389501029) (lf 8389501029))) (node (node (lf 1140957193) (lf 3252619) (lf 97859890708516) (lf 1140957193)) (node (lf 1071961176664260750) (lf 9298275985030361579536) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 9298276008120105762874) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 882808887433527356) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 31338296188949) (lf 864780749122306076) (lf 8560235097389424853030) (lf 31338296188949)) (node (lf 35737953558553) (lf 6862945485923151052828) (lf 35737953558553) (lf 35737953558553)) (node (lf 12765696389844703002650) (lf 1135043453861691488) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9298289549712696230074) (lf 134155183489119) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1204363) (lf 3359007) (lf 909801898767892488) (lf 1204363)) (node (lf 4362346521) (lf 1080977171206242382) (lf 1044932977333436466) (lf 4362346521)) (node (lf 96718788228421268019740704) (lf 8855301938875533361192) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16577798375) (lf 860285395295158292) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3211591) (lf 9002758786880050085908) (lf 1138699)) (node (lf 57728185999369) (lf 7600842263873569800208) (lf 1044956073922723922) (lf 57728185999369)) (node (lf 120410416439435) (lf 8855274924974350483510) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 120959098241066) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422773267) (lf 3408255) (lf 120958627545124) (lf 3422773267)) (node (lf 11216124835161333678096) (lf 92365419511832) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8929206034056162730178) (lf 981890278326222912) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986667575) (lf 120959433957444) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698127515) (lf 107213658783784) (lf 7231952432688632627242) (lf 14698127515)) (node (lf 16711688377) (lf 7084369465202851627036) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766813) (lf 134153237332063) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606779068) (lf 666607514057605128) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 9463472261) (lf 3375401) (lf 8559955859918876213260) (lf 9463472261)) (node (lf 1315073083908046852) (lf 131952334995552) (lf 9002902921859335503928) (lf 1315073083908046852)) (node (lf 1728707) (lf 9298122875837170237480) (lf 1728707) (lf 1728707)) (node (lf 108807456308923179341512744) (lf 1044916484390510612) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1155085) (lf 3359063) (lf 9002812830075578630164) (lf 1155085)) (node (lf 58827831894059) (lf 837748701971038224) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495254454881517580) (lf 9150539923744552026166) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 17181843688) (lf 14764728368) (lf 17181843688) (lf 17181843688))) (node (node (lf 46731190542357) (lf 878307490117713936) (lf 115455969345572) (lf 46731190542357)) (node (lf 16443187379) (lf 864793387331960856) (lf 16443187379) (lf 16443187379)) (node (lf 134705007206611) (lf 119853210615880) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710259515448) (lf 1044943978019749958) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10478020865789331144716) (lf 981891932828155950) (lf 891813885987192880) (lf 10478020865789331144716)) (node (lf 102816351084699) (lf 9150449837458353291292) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585337444088922144) (lf 882810539452432392) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056383) (lf 891787497707962376) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9597689991) (lf 3260721) (lf 990893082486964236) (lf 9597689991)) (node (lf 96218610196615) (lf 927820693310210064) (lf 120958896406588) (lf 96218610196615)) (node (lf 98531217821735768226848834) (lf 837765194645454894) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1117024664621449384) (lf 115461539381284) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 5301723143) (lf 3309923) (lf 990907376675209236) (lf 5301723143)) (node (lf 26941189349415) (lf 1134986279256653840) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583948873) (lf 102261024423994) (lf 7583948873) (lf 7583948873)) (node (lf 16309182643) (lf 1044940128856637490) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677910023) (lf 107214597963800) (lf 8560090982201348735014) (lf 1677910023)) (node (lf 65424767508531) (lf 138546787188760) (lf 65424767508531) (lf 65424767508531)) (node (lf 14430134471) (lf 9150666037728258162766) (lf 14430134471) (lf 14430134471)) (node (lf 17249018041) (lf 120960373481554) (lf 17249018041) (lf 17249018041))) (node (node (lf 8117288054694580748428) (lf 864793393975787578) (lf 1044942872669356080) (lf 8117288054694580748428)) (node (lf 12953559227) (lf 1134992876326617116) (lf 12953559227) (lf 12953559227)) (node (lf 1990891) (lf 860268902083624972) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 882780298319101960) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 155655) (lf 3277077) (lf 7305793433487435923464) (lf 155655)) (node (lf 1564827) (lf 113262784528456) (lf 1099005860212703280) (lf 1564827)) (node (lf 516155) (lf 8855256902879259574312) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 122610311593996) (lf 16443547845) (lf 16443547845))) (node (node (lf 79791760605864921497911300) (lf 3408193) (lf 9003056020057410568204) (lf 79791760605864921497911300)) (node (lf 31338833174537) (lf 7084306408210998558736) (lf 1044942872938086468) (lf 31338833174537)) (node (lf 57729259970569) (lf 8855401021365870575662) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211023) (lf 122610311807014) (lf 7584211023) (lf 7584211023))) (node (node (lf 79724190736521) (lf 3506553) (lf 108856349163556) (lf 79724190736521)) (node (lf 26941189333009) (lf 864776894657298456) (lf 26941189333009) (lf 26941189333009)) (node (lf 102158438020456222141603906) (lf 1116998268757803072) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664461525) (lf 120958896300092) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10330428900450345598996) (lf 107212853477404) (lf 120957420011558) (lf 10330428900450345598996)) (node (lf 66524279136281) (lf 7895963154052764991516) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139083) (lf 105013293342740) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926889558125) (lf 127558314983528) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1597587) (lf 3490079) (lf 120955406745608) (lf 1597587)) (node (lf 6510092321) (lf 1135020368882270286) (lf 846777892263657528) (lf 6510092321)) (node (lf 1153027620231151800) (lf 954855485617012776) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 882786897200971796) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033287691) (lf 3424585) (lf 801722100888240148) (lf 5033287691)) (node (lf 101716168335497) (lf 9150368766067990708240) (lf 9003056058540317540434) (lf 101716168335497)) (node (lf 1053962173196812426) (lf 8043645207327418089526) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856946281) (lf 105014769844266) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403094675) (lf 3539327) (lf 891820483057057828) (lf 10403094675)) (node (lf 11289668611578869858322) (lf 819750793317302296) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8929206034056095482002) (lf 1135012667535917120) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 1044942872669577284) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111115) (lf 1135014319756378152) (lf 8560172049193664806954) (lf 14698111115)) (node (lf 1531963) (lf 8855256896282189807644) (lf 1531963) (lf 1531963)) (node (lf 1135028616763703452) (lf 860268901815189512) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1007735) (lf 6789068426640514777096) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221601413) (lf 3162411) (lf 945832893064970252) (lf 13221601413)) (node (lf 1315106069256880132) (lf 138549404860512) (lf 9002956965054864048184) (lf 1315106069256880132)) (node (lf 125908377182341) (lf 1134999473396383784) (lf 125908377182341) (lf 125908377182341)) (node (lf 136905372803303) (lf 122605479493652) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9731940491) (lf 3391835) (lf 8560117993903508357140) (lf 9731940491)) (node (lf 12550791339) (lf 864770298124697616) (lf 12550791339) (lf 12550791339)) (node (lf 113813078204559) (lf 1080963973644025910) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679251) (lf 12818677808) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981046450943836164) (lf 963877532305375248) (lf 1099005860212703268) (lf 10182981046450943836164)) (node (lf 12685090965) (lf 1080966172666970136) (lf 12685090965) (lf 12685090965)) (node (lf 16443482325) (lf 136347495694408) (lf 16443482325) (lf 16443482325)) (node (lf 136905775554745) (lf 1098987173548294214) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 121506572230797) (lf 1135002774548742190) (lf 1044936275599491120) (lf 121506572230797)) (node (lf 9224227824150620029082) (lf 1080949679992668188) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942183) (lf 909832137216704520) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 74774038741000) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208351879) (lf 3227955) (lf 7453367388276404027404) (lf 11208351879)) (node (lf 100617059360903) (lf 1134986279256260624) (lf 990900782826569796) (lf 100617059360903)) (node (lf 127008023109831) (lf 7896071250339426730030) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 127556167467044) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745239183) (lf 3211625) (lf 1098999265290518548) (lf 11745239183)) (node (lf 61026184060967) (lf 9298086833846011674640) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583948817) (lf 927843784262795322) (lf 7583948817) (lf 7583948817)) (node (lf 68727597867109) (lf 882810542673657912) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3691175943) (lf 113262784528408) (lf 8560118003799113007142) (lf 3691175943)) (node (lf 93696104730989123407757334) (lf 1080980466318344216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430036119) (lf 1080980466318442580) (lf 14430036119) (lf 14430036119)) (node (lf 8389615707) (lf 1044950569250971730) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117414157133615890572) (lf 102261024383034) (lf 945864778902454320) (lf 8117414157133615890572)) (node (lf 12685107357) (lf 6715398561528040243240) (lf 12685107357) (lf 12685107357)) (node (lf 1990819) (lf 860278797688422412) (lf 1990819) (lf 1990819)) (node (lf 17249018097) (lf 120955406254088) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1138821) (lf 3408153) (lf 8560172030501967134728) (lf 1138821)) (node (lf 1826959) (lf 13087014984) (lf 7748515314347014651954) (lf 1826959)) (node (lf 1564859) (lf 837761896110571560) (lf 1564859) (lf 1564859)) (node (lf 7986815079) (lf 76973062479884) (lf 7986815079) (lf 7986815079))) (node (node (lf 92918464454791) (lf 3522881) (lf 882786895388770324) (lf 92918464454791)) (node (lf 26940786647049) (lf 756683908678221840) (lf 1044956073117417542) (lf 26940786647049)) (node (lf 6107553867) (lf 1135002771931267118) (lf 6107553867) (lf 6107553867)) (node (lf 110620845065368920025317422) (lf 1098983323579875366) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 79724123619464) (lf 3375485) (lf 127550328537124) (lf 79724123619464)) (node (lf 62125695688721) (lf 1080949679992307736) (lf 62125695688721) (lf 62125695688721)) (node (lf 102158438020456222074355730) (lf 8855365002464456196160) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023543) (lf 1098983325056270396) (lf 2023543) (lf 2023543))) (node (node (lf 1946378251) (lf 878297596123529256) (lf 891806189405732906) (lf 1946378251)) (node (lf 66524279021593) (lf 9297915703657241051164) (lf 66524279021593) (lf 66524279021593)) (node (lf 138003407790235) (lf 105015306608690) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102025499227553852) (lf 5460866824533992112136) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 1098953083654602760) (lf 1409359877)) (node (lf 105563922071696) (lf 981902379597906006) (lf 990899682509619256) (lf 105563922071696)) (node (lf 1597507) (lf 1134999473396187176) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266164902) (lf 909808494965243924) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403029131) (lf 3244369) (lf 945837291111579668) (lf 10403029131)) (node (lf 101166412513416) (lf 819734301850910736) (lf 1099005860212736104) (lf 101166412513416)) (node (lf 614413) (lf 9298023804341949300790) (lf 614413) (lf 614413)) (node (lf 70926084186161) (lf 105015708942384) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14161207443) (lf 734172510832263184) (lf 1044942872669356068) (lf 14161207443)) (node (lf 12282388627) (lf 1080959575597105176) (lf 12282388627) (lf 12282388627)) (node (lf 64327135158293) (lf 113256140750920) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 122608700719172) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 864786796906020910) (lf 1044928579286925354) (lf 15944730714125)) (node (lf 32439015923739) (lf 837755299040804892) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 747672311309844488) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 7453151213295266594824) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1543577607) (lf 3359023) (lf 1098955282677268492) (lf 1543577607)) (node (lf 30239724199943) (lf 1135039058432458864) (lf 1044936275868319800) (lf 30239724199943)) (node (lf 1026937276495052932) (lf 7084369475098456277038) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789388457) (lf 12818186276) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10537246853) (lf 3408225) (lf 7453367392674450538516) (lf 10537246853)) (node (lf 15771984011) (lf 864770299735310352) (lf 15771984011) (lf 15771984011)) (node (lf 1071978770998050958) (lf 9298239977124063477814) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7718199347) (lf 860290894866645042) (lf 7718199347) (lf 7718199347))) (node (node (lf 14295408787) (lf 1080953530431176720) (lf 882796790993518630) (lf 14295408787)) (node (lf 103366442500244) (lf 105559559241752) (lf 103366442500244) (lf 103366442500244)) (node (lf 16443416725) (lf 1135043453861691464) (lf 16443416725) (lf 16443416725)) (node (lf 141303956283625) (lf 120959835824202) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121506840682645) (lf 107214598111286) (lf 891816085010481200) (lf 121506840682645)) (node (lf 35738222026781) (lf 8855364982673246896156) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925349) (lf 120959097962504) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 7305658325498614562824) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 9002902897670079692812) (lf 13356032135)) (node (lf 8486322024707362447522) (lf 6862891436130552741904) (lf 7748542345840383574084) (lf 8486322024707362447522)) (node (lf 963883583311200390) (lf 9298023799943902789678) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943819) (lf 134153237332004) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222791) (lf 3211631) (lf 91262686642212) (lf 11745222791)) (node (lf 91277957943850287122169894) (lf 963849491537641488) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 925793) (lf 963872581281824826) (lf 925793) (lf 925793)) (node (lf 13724918087124272316500) (lf 945860937456959544) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14429642899) (lf 10939531288) (lf 8560172046994641551398) (lf 14429642899)) (node (lf 135802102669479) (lf 119853210615832) (lf 135802102669479) (lf 135802102669479)) (node (lf 1753300) (lf 981902372954128470) (lf 1753300) (lf 1753300)) (node (lf 16980599019) (lf 127558114336872) (lf 16980599019) (lf 16980599019))) (node (node (lf 221199) (lf 927848738507571264) (lf 1098987168514752560) (lf 221199)) (node (lf 1581245) (lf 7600842277067709333544) (lf 1581245) (lf 1581245)) (node (lf 7315726437) (lf 860288693293219852) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 9002812823478508863496) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 8560181037701221892104) (lf 1138823)) (node (lf 2214830097) (lf 963883583041880142) (lf 9002920932959310135346) (lf 2214830097)) (node (lf 35738222010417) (lf 7600923341861002149928) (lf 35738222010417) (lf 35738222010417)) (node (lf 7986798631) (lf 105013292859412) (lf 7986798631) (lf 7986798631))) (node (node (lf 756683911430455428) (lf 3260741) (lf 747678905225494548) (lf 756683911430455428)) (node (lf 57727112224777) (lf 6715398548333900709904) (lf 9003056051943247773766) (lf 57727112224777)) (node (lf 6107521035) (lf 7084387493895012302902) (lf 6107521035) (lf 6107521035)) (node (lf 16175194287) (lf 882810541734133802) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 3506557) (lf 846777889042399268) (lf 1204243)) (node (lf 62126769446929) (lf 837761893560287256) (lf 62126769446929) (lf 62126769446929)) (node (lf 120410819158163) (lf 9150539929242110165056) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986896983) (lf 909834883244310596) (lf 7986896983) (lf 7986896983))) (node (node (lf 6107389979) (lf 107213658587176) (lf 93465736511530) (lf 6107389979)) (node (lf 16711622839) (lf 783712103512260636) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029609626) (lf 115461539487826) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664395965) (lf 6936606350433440595976) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 7231790286609372577804) (lf 2483134469)) (node (lf 417827) (lf 119857706958938) (lf 7453376419664914595896) (lf 417827)) (node (lf 680003) (lf 8855392010868080934952) (lf 680003) (lf 680003)) (node (lf 66528037642281) (lf 120959098060820) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624270987) (lf 3277139) (lf 1098959680723877908) (lf 13624270987)) (node (lf 1044936279962468488) (lf 9150404794865009737744) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 892997) (lf 1135007169977581622) (lf 892997) (lf 892997)) (node (lf 140753663541480) (lf 108864469516336) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7748434236364146507923) (lf 878297594512916496) (lf 120959835652132) (lf 7748434236364146507923)) (node (lf 16308920467) (lf 981884780365135896) (lf 16308920467) (lf 16308920467)) (node (lf 14295916741) (lf 981901273039798344) (lf 14295916741) (lf 14295916741)) (node (lf 66528440393785) (lf 945864786217418822) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 85835946946058649289785356) (lf 107214061240366) (lf 97863783039024) (lf 85835946946058649289785356)) (node (lf 94905178124558541550665770) (lf 7600923335263932383260) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778319) (lf 74773166424072) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 747672307484622856) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2617434119) (lf 3522863) (lf 76973062094860) (lf 2617434119)) (node (lf 88859811120685952419553314) (lf 819734300642705424) (lf 990899682778054716) (lf 88859811120685952419553314)) (node (lf 56630687899719) (lf 8855256906177794457646) (lf 56630687899719) (lf 56630687899719)) (node (lf 9150666052579048063144) (lf 107764957872164) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5301739535) (lf 3539297) (lf 882786898073387028) (lf 5301739535)) (node (lf 1540266) (lf 927820693310603280) (lf 1540266) (lf 1540266)) (node (lf 794703) (lf 864793389479493690) (lf 794703) (lf 794703)) (node (lf 16443662515) (lf 945860937054306354) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408773) (lf 107212852920344) (lf 1044926379994775590) (lf 14295408773)) (node (lf 134153036513428) (lf 113254932742168) (lf 134153036513428) (lf 134153036513428)) (node (lf 9003002017000365523092) (lf 981897974907617358) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641238713) (lf 111063493083210) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121506572181645) (lf 107214598307894) (lf 891820483057057840) (lf 121506572181645)) (node (lf 1423172670715281436) (lf 9298113862040845713436) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1925351) (lf 1044909887320743944) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 990885385637019656) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 22541666164743) (lf 3359035) (lf 909804097791148044) (lf 22541666164743)) (node (lf 1384489) (lf 7822122127965194256400) (lf 9002920942854914785348) (lf 1384489)) (node (lf 4899528773) (lf 1116988373153153070) (lf 4899528773) (lf 4899528773)) (node (lf 15772246187) (lf 860288695038050342) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187857) (lf 3228021) (lf 120957419438116) (lf 1187857)) (node (lf 96218744414351) (lf 1116971880478933008) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510157841) (lf 1116994970223116346) (lf 6510157841) (lf 6510157841)) (node (lf 139104664576213) (lf 1044936275599810616) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 963870385950048390) (lf 136352529055768) (lf 8560181054193896308774) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 1117024657037197336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2031828) (lf 1080983764853325914) (lf 2031828) (lf 2031828)) (node (lf 16846315707) (lf 14765514860) (lf 16846315707) (lf 16846315707))) (node (node (lf 86441664369572614215221262) (lf 107215269396544) (lf 120960372588592) (lf 86441664369572614215221262)) (node (lf 16980123837) (lf 8855220874082240544808) (lf 16980123837) (lf 16980123837)) (node (lf 7852630117) (lf 891817738975625228) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 990893082218528776) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155653) (lf 3260681) (lf 7305757404690416893960) (lf 155653)) (node (lf 1826977) (lf 1135012670153392192) (lf 14764834864) (lf 1826977)) (node (lf 16980091037) (lf 819747495990444072) (lf 16980091037) (lf 16980091037)) (node (lf 6778560549) (lf 945832893937762316) (lf 6778560549) (lf 6778560549))) (node (node (lf 40134926016521) (lf 3277117) (lf 1044956069225103372) (lf 40134926016521)) (node (lf 31339370061863) (lf 6420223621556246741008) (lf 1044956072983199812) (lf 31339370061863)) (node (lf 57729259986953) (lf 8855392014166615818286) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314408036) (lf 945860936248999974) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3288473613) (lf 3375481) (lf 101158828245028) (lf 3288473613)) (node (lf 1071961176664227982) (lf 756690501989793816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618231379) (lf 927847081589669952) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980582645) (lf 891817742196850748) (lf 16980582645) (lf 16980582645))) (node (node (lf 31337759285257) (lf 107212853280796) (lf 945847188461338662) (lf 31337759285257)) (node (lf 66524816023607) (lf 7084306414808068325404) (lf 66524816023607) (lf 66524816023607)) (node (lf 12765696389844702937114) (lf 9298276037806919712880) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2072701) (lf 134155385667700) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335435) (lf 3408159) (lf 990907375869902856) (lf 1335435)) (node (lf 6509830169) (lf 1080977173353726030) (lf 9003056040948131495986) (lf 6509830169)) (node (lf 106115557171361) (lf 9150449844055423057960) (lf 106115557171361) (lf 106115557171361)) (node (lf 15638257863) (lf 860288693830090772) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885787659) (lf 3227975) (lf 765693303735009300) (lf 2885787659)) (node (lf 89464347826477860678582308) (lf 7895990169053459496976) (lf 120960372801618) (lf 89464347826477860678582308)) (node (lf 1053962173398212802) (lf 864791188845625398) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040714415) (lf 120957688340522) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570256915) (lf 3441023) (lf 1044936275599491108) (lf 5570256915)) (node (lf 11216124835161333628944) (lf 1080956277062172696) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 8043744303020015894674) (lf 9298140903429819285568) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130803) (lf 120959433171012) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627475) (lf 1080971124227833896) (lf 7453313361573549899818) (lf 12550627475)) (node (lf 16711622825) (lf 819740898920677404) (lf 16711622825) (lf 16711622825)) (node (lf 139103053717661) (lf 860264503768612872) (lf 139103053717661) (lf 139103053717661)) (node (lf 1139548161054572732) (lf 6272559592575707807752) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 10000343173) (lf 3424553) (lf 666609717912698892) (lf 10000343173)) (node (lf 1315106069458231330) (lf 131954482479200) (lf 909828287046959160) (lf 1315106069458231330)) (node (lf 1613893) (lf 981877084186689576) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 81371108728852) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1946263563) (lf 3424599) (lf 7231952420594004721684) (lf 1946263563)) (node (lf 10994736881380318601250) (lf 8855274904083629555728) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1695823) (lf 9298113876334496874550) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 14967078960) (lf 1990771) (lf 1990771))) (node (node (lf 10182728842672787832836) (lf 107212047974416) (lf 127558113624100) (lf 10182728842672787832836)) (node (lf 12685041813) (lf 102259413696536) (lf 12685041813) (lf 12685041813)) (node (lf 121510330785941) (lf 1080983764853276744) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710259417144) (lf 1044943972181205062) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10478020867438799912972) (lf 95668451147822) (lf 909828284765110320) (lf 10478020867438799912972)) (node (lf 138001260109995) (lf 9298023790048298139676) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 882780300131205128) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 909801896485879816) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10134560903) (lf 3309873) (lf 828739304498331660) (lf 10134560903)) (node (lf 127005338443943) (lf 79171279847440) (lf 1044938474891575356) (lf 127005338443943)) (node (lf 98530627489893313900199942) (lf 8855274920576303972398) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 14765514788) (lf 1925227) (lf 1925227))) (node (node (lf 5301985295) (lf 3342691) (lf 8560235087493820203028) (lf 5301985295)) (node (lf 26941189349391) (lf 927820694518611984) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302198289) (lf 1080966172667084858) (lf 5302198289) (lf 5302198289)) (node (lf 9224480056519836713138) (lf 105015306715186) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691192343) (lf 105564055535640) (lf 9002812839971183280166) (lf 3691192343)) (node (lf 30239992635415) (lf 113256140750872) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577650899) (lf 9298239990318203011150) (lf 16577650899) (lf 16577650899)) (node (lf 16712016057) (lf 120960372695122) (lf 16712016057) (lf 16712016057))) (node (node (lf 8117414157133615939732) (lf 107214866546746) (lf 107759387836464) (lf 8117414157133615939732)) (node (lf 106115557187741) (lf 9150666010240467468316) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925315) (lf 666609717040283660) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 891787497708060680) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 155659) (lf 3293461) (lf 7453367386077380771848) (lf 155659)) (node (lf 1237135) (lf 117660831105096) (lf 134148204101680) (lf 1237135)) (node (lf 516151) (lf 9150404808059149271080) (lf 516151) (lf 516151)) (node (lf 134155989721284) (lf 1044912086343999500) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 79791760605869319544422404) (lf 3440961) (lf 1098955282677858316) (lf 79791760605869319544422404)) (node (lf 57728185999399) (lf 756683907067609104) (lf 9003056050843736145988) (lf 57728185999399)) (node (lf 7047028745) (lf 981880382721572910) (lf 7047028745) (lf 7047028745)) (node (lf 7584210991) (lf 1044940128051331110) (lf 7584210991) (lf 7584210991))) (node (node (lf 88520417976457) (lf 3539321) (lf 111055640854564) (lf 88520417976457)) (node (lf 62125695688745) (lf 85766739034136) (lf 62125695688745) (lf 62125695688745)) (node (lf 102157552558725185994768402) (lf 1135012667535720512) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980549861) (lf 122610311987260) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330428900450345598984) (lf 1080953531236483100) (lf 1044926380263669798) (lf 10330428900450345598984)) (node (lf 35737953443865) (lf 756690505747988508) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510733373595) (lf 105014501302310) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926889558077) (lf 1099005865245966440) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 1098999264485212168) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 116559172075604) (lf 7305793459875714990136) (lf 10805813393)) (node (lf 9445602264933595545760) (lf 92365419773992) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781959) (lf 891817739512496148) (lf 16577781959) (lf 16577781959))) (node (node (lf 2885902347) (lf 3162443) (lf 828743699055116308) (lf 2885902347)) (node (lf 128105521160359) (lf 9297942718657935556624) (lf 127558113656936) (lf 128105521160359)) (node (lf 8634058124478159274122) (lf 864791190456238134) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856946225) (lf 93465736896554) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013707411) (lf 13086818339) (lf 909834881834975268) (lf 12013707411)) (node (lf 11289920813158002606098) (lf 864786790262095896) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1744981) (lf 9150666030031676768320) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 1044957722250641476) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698373275) (lf 878301994572759086) (lf 9002893906963499352106) (lf 14698373275)) (node (lf 33539064487979) (lf 9150404801462079504412) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553297944732) (lf 666607518017028104) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007711) (lf 6936642379230459625480) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13221666949) (lf 3244331) (lf 120955674591244) (lf 13221666949)) (node (lf 1368103) (lf 138551552344160) (lf 1044956072177893432) (lf 1368103)) (node (lf 125358554259650) (lf 9150666016837537234984) (lf 125358554259650) (lf 125358554259650)) (node (lf 132506789404841) (lf 1098983322371915796) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10537246859) (lf 3490139) (lf 828743702544842772) (lf 10537246859)) (node (lf 11745452171) (lf 7600923328666862616592) (lf 11745452171) (lf 11745452171)) (node (lf 131405532717199) (lf 1116992771199860790) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679219) (lf 7248535600) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981046451145187332) (lf 981891930814890000) (lf 134148204101668) (lf 10182981046451145187332)) (node (lf 16443220153) (lf 105557948629016) (lf 16443220153) (lf 16443220153)) (node (lf 14832803989) (lf 138546787385416) (lf 14832803989) (lf 14832803989)) (node (lf 16712130793) (lf 945866985240674378) (lf 16712130793) (lf 16712130793))) (node (node (lf 121508719730843) (lf 1135014320159031342) (lf 101162317971504) (lf 121508719730843)) (node (lf 9224227824150619963546) (lf 1116978477548503068) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942187) (lf 945860934235734024) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 747672308155727880) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355835527) (lf 3309875) (lf 990899679556829196) (lf 13355835527)) (node (lf 127005875364007) (lf 6198808649475800924176) (lf 8560181070686570725444) (lf 127005875364007)) (node (lf 118211393151111) (lf 864786792409727022) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449960523) (lf 127550328922148) (lf 7449960523) (lf 7449960523))) (node (node (lf 13892722831) (lf 3342697) (lf 1044916484659019796) (lf 13892722831)) (node (lf 25841409253391) (lf 954842292282884112) (lf 25841409253391) (lf 25841409253391)) (node (lf 794697) (lf 954865382027067450) (lf 794697) (lf 794697)) (node (lf 68727597867093) (lf 882806688410271800) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838659591) (lf 116553870237720) (lf 828753598149492774) (lf 5838659591)) (node (lf 101717107957927) (lf 1117009263874179096) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 1135023662652194900) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 115461539594322) (lf 8389615675) (lf 8389615675))) (node (node (lf 270363) (lf 1080966176089964602) (lf 120959567183920) (lf 270363)) (node (lf 16980091067) (lf 6862972514117985091624) (lf 16980091067) (lf 16980091067)) (node (lf 1597603) (lf 860280996711710732) (lf 1597603) (lf 1597603)) (node (lf 17249018049) (lf 1044909887320358920) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 882780301003620360) (lf 1204357)) (node (lf 8191210140627507527822) (lf 131952334995528) (lf 990899682106966066) (lf 8191210140627507527822)) (node (lf 1564855) (lf 8855274917277769089064) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 122604942622732) (lf 7047274567) (lf 7047274567))) (node (node (lf 92918464454789) (lf 3547567) (lf 945837291111481364) (lf 92918464454789)) (node (lf 57727649128485) (lf 8855193839290336739344) (lf 120959567495238) (lf 57727649128485)) (node (lf 7181295691) (lf 9150666020136072118318) (lf 7181295691) (lf 7181295691)) (node (lf 16175194347) (lf 105014769352746) (lf 16175194347) (lf 16175194347))) (node (node (lf 87970662170764) (lf 3391869) (lf 7248150564) (lf 87970662170764)) (node (lf 35737416572945) (lf 1116978477548142616) (lf 35737416572945) (lf 35737416572945)) (node (lf 120410953392339) (lf 9298086860234290741312) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147495) (lf 891820491177246788) (lf 8121147495) (lf 8121147495))) (node (node (lf 3959660571) (lf 878301994170105896) (lf 945849385739485226) (lf 3959660571)) (node (lf 11511056563710617518104) (lf 7084333436405832597532) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9224371956933029675210) (lf 105015709261880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025498824900668) (lf 630578717038575624) (lf 14020102025498824900668) (lf 14020102025498824900668)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 666609713080860684) (lf 2483101701)) (node (lf 303139) (lf 117658683703382) (lf 8560172056890246201400) (lf 303139)) (node (lf 565315) (lf 927833888658145320) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 1004413777510744084) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3342673) (lf 120956211560468) (lf 11476770955)) (node (lf 127555698237606) (lf 7822239221555506102288) (lf 127555698237606) (lf 127555698237606)) (node (lf 7315480645) (lf 100062001168438) (lf 7315480645) (lf 7315480645)) (node (lf 7584194609) (lf 105015977410608) (lf 7584194609) (lf 7584194609))) (node (node (lf 12013756563) (lf 878287698908119056) (lf 107759387836452) (lf 12013756563)) (node (lf 16308953267) (lf 864791188308672536) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 1080977167783411784) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 1098986074036666436) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537051025429) (lf 864786790463569966) (lf 882803388063301680) (lf 33537051025429)) (node (lf 67623924949035) (lf 8855274910680699322396) (lf 67623924949035) (lf 67623924949035)) (node (lf 794719) (lf 860280996443275272) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 990873291008933896) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2617319431) (lf 3440943) (lf 828739301008605196) (lf 2617319431)) (node (lf 56628540203047) (lf 702640708586242064) (lf 9003056044246666379320) (lf 56628540203047)) (node (lf 1026937276495052932) (lf 819750794525327406) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835899561) (lf 105015306240036) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 702640716170477700) (lf 3440993) (lf 7748515297854340235284) (lf 702640716170477700)) (node (lf 8633913991695749628042) (lf 8855301925681393827856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998018190) (lf 864793387868880954) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577896691) (lf 882810542271004722) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312389) (lf 1080971122617221136) (lf 891803990382477350) (lf 10537312389)) (node (lf 134153036562610) (lf 1080969471201902616) (lf 134153036562610) (lf 134153036562610)) (node (lf 134705007206597) (lf 954876377143345230) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249018101) (lf 122610312101962) (lf 17249018101) (lf 17249018101))) (node (node (lf 121506840682637) (lf 927841589735833654) (lf 120958896013360) (lf 121506840682637)) (node (lf 68723839311931) (lf 954848889352650780) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990885) (lf 120955406639112) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 990883186613731336) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 7305658333200028598407) (lf 3506487) (lf 7748542315054057996300) (lf 7305658333200028598407)) (node (lf 8486285992611741450374) (lf 7084252365015470014480) (lf 990902981849858116) (lf 8486285992611741450374)) (node (lf 1035941177349128326) (lf 927837185985019950) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943787) (lf 860280998456541222) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706439) (lf 3285391) (lf 828753594659684388) (lf 13892706439)) (node (lf 91277957943850287122169870) (lf 8855401004873196158992) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 794641) (lf 8855419042361449857082) (lf 794641) (lf 794641)) (node (lf 13724936101522781798484) (lf 120959098355768) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282159239) (lf 13087014936) (lf 882796793678037030) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 131948912312344) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16644751572) (lf 1080981565830070358) (lf 16644751572) (lf 16644751572)) (node (lf 16980599003) (lf 127558113624159) (lf 16980599003) (lf 16980599003))) (node (node (lf 778267) (lf 954868679756505152) (lf 120959835652144) (lf 778267)) (node (lf 12953559197) (lf 7822203205952626606120) (lf 12953559197) (lf 12953559197)) (node (lf 7852597349) (lf 860290892316508172) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 7231952413996934955016) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 891787500258377736) (lf 1204359)) (node (lf 4362346525) (lf 981897981551394894) (lf 9002956961756329164850) (lf 4362346525)) (node (lf 70922862534705) (lf 7822284270745919422504) (lf 70922862534705) (lf 70922862534705)) (node (lf 6912794663) (lf 860278798225293332) (lf 6912794663) (lf 6912794663))) (node (node (lf 92368171745412) (lf 3293509) (lf 7231871355800711905300) (lf 92368171745412)) (node (lf 31339370061833) (lf 6862972500923845558288) (lf 1044956073385853002) (lf 31339370061833)) (node (lf 58829979607051) (lf 837769591081353270) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040943823) (lf 891817740988891178) (lf 16040943823) (lf 16040943823))) (node (node (lf 1543675923) (lf 3539325) (lf 882806686598234148) (lf 1543675923)) (node (lf 11215908654132681310224) (lf 864783491727163416) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 133604958691475) (lf 9298113881832055013440) (lf 133604958691475) (lf 133604958691475)) (node (lf 7986896951) (lf 1004413780731969604) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537361555) (lf 927848736896958504) (lf 7231925411090868355114) (lf 10537361555)) (node (lf 106115288719529) (lf 8855220867485170778140) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956382669815962) (lf 14967078975) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975708) (lf 7748263089678137262088) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2483200005) (lf 3211559) (lf 7305577262904345001996) (lf 2483200005)) (node (lf 1368227) (lf 119859854442586) (lf 990900782021263416) (lf 1368227)) (node (lf 1614019) (lf 9298113868637915480104) (lf 1614019) (lf 1614019)) (node (lf 66527500509225) (lf 120956211945492) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476885643) (lf 3293523) (lf 7748434233061047418900) (lf 11476885643)) (node (lf 127555698237576) (lf 9297978747454954586128) (lf 127555698237576) (lf 127555698237576)) (node (lf 565261) (lf 927841585239539766) (lf 565261) (lf 565261)) (node (lf 16175186152) (lf 111063492804656) (lf 16175186152) (lf 16175186152))) (node (node (lf 1220629) (lf 878301992559493136) (lf 1044946171204288548) (lf 1220629)) (node (lf 8929061901273685835922) (lf 100062001020952) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443416787) (lf 116554675683400) (lf 16443416787) (lf 16443416787)) (node (lf 70926621122665) (lf 120959568175174) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10477894764999764770828) (lf 927848737299611694) (lf 1098976173398310960) (lf 10477894764999764770828)) (node (lf 94905178124558541550665754) (lf 7822284264148849655836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 860285394489851912) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 74770012209160) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764917767) (lf 3178801) (lf 9002812825677532119052) (lf 4764917767)) (node (lf 88859811084653856798556166) (lf 837748699420622864) (lf 8560172059089269456956) (lf 88859811084653856798556166)) (node (lf 47833655336967) (lf 9150404811357684154414) (lf 47833655336967) (lf 47833655336967)) (node (lf 1080992019110461608) (lf 107758515421220) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3154239499) (lf 3162467) (lf 9002893894868871446548) (lf 3154239499)) (node (lf 1392780) (lf 79171280240656) (lf 1392780) (lf 1392780)) (node (lf 925775) (lf 8855301948771138011194) (lf 925775) (lf 925775)) (node (lf 16577880243) (lf 120959098306610) (lf 16577880243) (lf 16577880243))) (node (node (lf 954848892909928580) (lf 107213658325016) (lf 91266713255974) (lf 954848892909928580)) (node (lf 134153036562580) (lf 6443040792) (lf 134153036562580) (lf 134153036562580)) (node (lf 1761367) (lf 1080977167783559246) (lf 1761367) (lf 1761367)) (node (lf 16712114361) (lf 111057922941002) (lf 16712114361) (lf 16712114361))) (node (node (lf 121508719730837) (lf 1080971125167358006) (lf 909834881834975280) (lf 121508719730837)) (node (lf 1423205656265465914) (lf 963856088607408156) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1990887) (lf 105012488142856) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 765686710691774472) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 40133852209159) (lf 3391803) (lf 990907376138338316) (lf 40133852209159)) (node (lf 26940786663461) (lf 702640713149677584) (lf 990907379896434756) (lf 26940786663461)) (node (lf 57729259987013) (lf 1135002771931070510) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584194667) (lf 860290894061338662) (lf 7584194667) (lf 7584194667))) (node (node (lf 26939175854093) (lf 3277173) (lf 1044926379994693668) (lf 26939175854093)) (node (lf 131403384971431) (lf 1134986279256850448) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583899665) (lf 1135009369001033786) (lf 7583899665) (lf 7583899665)) (node (lf 16980549875) (lf 105015709368376) (lf 16980549875) (lf 16980549875))) (node (node (lf 13745439023113) (lf 878294296783290396) (lf 8560199068592405823526) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 1135039055815114776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1117012562409160794) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 14764834911) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319067) (lf 1080969474624847936) (lf 1044950569250865200) (lf 1319067)) (node (lf 139101174472861) (lf 9150368779262130241576) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693637) (lf 891789698409218060) (lf 7315693637) (lf 7315693637)) (node (lf 3457287) (lf 8560117987306438590472) (lf 3457287) (lf 3457287)))))) (node (node (node (node (node (lf 286725) (lf 3293449) (lf 8560136001704948105224) (lf 286725)) (node (lf 1269911) (lf 1135012667535679552) (lf 134155183489072) (lf 1269911)) (node (lf 1564735) (lf 7600878305864728363048) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 120959097995276) (lf 16443580645) (lf 16443580645))) (node (node (lf 40134926082057) (lf 3350935) (lf 120955675181068) (lf 40134926082057)) (node (lf 26940786663433) (lf 6715371526736136437776) (lf 120959433277508) (lf 26940786663433)) (node (lf 7047028805) (lf 9150539919346505515054) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 120959098208294) (lf 1957999) (lf 1957999))) (node (node (lf 26940249612297) (lf 3424633) (lf 103358119936036) (lf 26940249612297)) (node (lf 8781505959233624260750) (lf 783712100156669976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033483997203) (lf 105559559307328) (lf 50033483997203) (lf 50033483997203)) (node (lf 16712114405) (lf 945860937725395004) (lf 16712114405) (lf 16712114405))) (node (node (lf 31338296188937) (lf 927848736091652124) (lf 9002956955159259398182) (lf 31338296188937)) (node (lf 31339772715033) (lf 756690504137375772) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733439179) (lf 105012488036360) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084845) (lf 127556167499880) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1597579) (lf 3440927) (lf 945830695786921992) (lf 1597579)) (node (lf 4362346513) (lf 1117005968225271886) (lf 1098976173398786098) (lf 4362346513)) (node (lf 141300197728441) (lf 9298023796645367906344) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257831) (lf 860290892853379092) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033271307) (lf 3260743) (lf 7231889370199221420052) (lf 5033271307)) (node (lf 89464347826474012186542088) (lf 783705506442493968) (lf 1098999269451268178) (lf 89464347826474012186542088)) (node (lf 981897982089117834) (lf 7600923349557583544374) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8855513644349823500462) (lf 122610311839786) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570453523) (lf 3473791) (lf 101162317971492) (lf 5570453523)) (node (lf 1466419) (lf 1116985074618007576) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 1080969471202164800) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130791) (lf 122610312052804) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111123) (lf 1116985074618228776) (lf 7748515309948968140842) (lf 14698111123)) (node (lf 136902151184553) (lf 7822239228152575868956) (lf 136902151184553) (lf 136902151184553)) (node (lf 138553297944788) (lf 630578720997998600) (lf 138553297944788) (lf 138553297944788)) (node (lf 1153060609204125884) (lf 666607514862911496) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 13221568645) (lf 3457321) (lf 9002677717688710758412) (lf 13221568645)) (node (lf 10773348921001831055364) (lf 136350381572192) (lf 990907379091128376) (lf 10773348921001831055364)) (node (lf 5704851525) (lf 1080956277062631464) (lf 5704851525) (lf 5704851525)) (node (lf 108807751488355205487591464) (lf 105013293449236) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1946296333) (lf 3490135) (lf 7748461254658811691028) (lf 1946296333)) (node (lf 10994736874783047434250) (lf 9150422809263519252496) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5302214727) (lf 963870382258569270) (lf 5302214727) (lf 5302214727)) (node (lf 7986913395) (lf 127556167467056) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182981046451145187346) (lf 927831143100301328) (lf 14764834852) (lf 10182981046451145187346)) (node (lf 16443220147) (lf 954865381221548056) (lf 16443220147) (lf 16443220147)) (node (lf 134704470319301) (lf 1117012562409111624) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775554793) (lf 108864469827654) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86322065875085) (lf 107214061436974) (lf 945857082320945200) (lf 86322065875085)) (node (lf 7010609527555859234970) (lf 927827290380369948) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942181) (lf 891817738707189768) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 120955406155784) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208302727) (lf 3162419) (lf 9002839847275296391180) (lf 11208302727)) (node (lf 100616656707719) (lf 1080943082922508304) (lf 9003056046445689634876) (lf 100616656707719)) (node (lf 98531217785703672605851654) (lf 864786790799114286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449976939) (lf 14764728356) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956875) (lf 3424615) (lf 1044956069761974292) (lf 9731956875)) (node (lf 61026184060971) (lf 8855364976076177129488) (lf 61026184060971) (lf 61026184060971)) (node (lf 7584096335) (lf 1116994970222919738) (lf 7584096335) (lf 7584096335)) (node (lf 2007157) (lf 1098983324385181746) (lf 2007157) (lf 2007157))) (node (node (lf 5838675991) (lf 107215269134360) (lf 7231952430489609371686) (lf 5838675991)) (node (lf 65424633258023) (lf 1080977167783411736) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430134423) (lf 963886874932985940) (lf 14430134423) (lf 14430134423)) (node (lf 9445854497302812360888) (lf 122610312167506) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8117414157133615939724) (lf 963877535123947578) (lf 1098986069003108400) (lf 8117414157133615939724)) (node (lf 139101174472891) (lf 9298239962830412316700) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925283) (lf 105012755988492) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 909801896485978120) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326229) (lf 7748515291257270468616) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 119859854393416) (lf 9002839868166017318962) (lf 1564823)) (node (lf 516143) (lf 7084387486198430908456) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 1044957718492545036) (lf 1892455) (lf 1892455))) (node (node (lf 79791760605869320014209030) (lf 3473729) (lf 747678904554389524) (lf 79791760605869320014209030)) (node (lf 57727112241161) (lf 7600815242275805528080) (lf 1098986069003436100) (lf 57727112241161)) (node (lf 12101532526851584983048) (lf 1080959575597514798) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7449927727) (lf 105014501408806) (lf 7449927727) (lf 7449927727))) (node (node (lf 720655664502898824) (lf 3187075) (lf 115454224236580) (lf 720655664502898824)) (node (lf 35737416622097) (lf 954848888546885656) (lf 35737416622097) (lf 35737416622097)) (node (lf 102158438002440724053245970) (lf 7822347334334842257472) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549845) (lf 1044940129527726140) (lf 16980549845) (lf 16980549845))) (node (node (lf 1269787) (lf 1116982328255512604) (lf 9003056034351061729318) (lf 1269787)) (node (lf 66524816023593) (lf 8855193845887406506012) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003407855819) (lf 105014769737770) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366077) (lf 134153237332076) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1089541) (lf 3178789) (lf 1044909887589253128) (lf 1089541)) (node (lf 12953329821) (lf 116561319559252) (lf 7453367412465659838520) (lf 12953329821)) (node (lf 1153027620231151776) (lf 1080956277062434856) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781927) (lf 891794096455729172) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033517067) (lf 3391821) (lf 882786895388868628) (lf 5033517067)) (node (lf 128104447402121) (lf 6863008529720864587792) (lf 1099005867192123496) (lf 128104447402121)) (node (lf 614469) (lf 8855301946572114755638) (lf 614469) (lf 614469)) (node (lf 7584194665) (lf 1098983323848310826) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161191059) (lf 13087014947) (lf 945863679390810148) (lf 14161191059)) (node (lf 11289920815357025861650) (lf 95662343831576) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327135158341) (lf 9298239982621621616704) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 107764958199876) (lf 16577880247) (lf 16577880247))) (node (node (lf 8043618171440365453450) (lf 837765199141748782) (lf 990900781081739306) (lf 8043618171440365453450)) (node (lf 33539064487963) (lf 837755297430192156) (lf 33539064487963) (lf 33539064487963)) (node (lf 1135028616763703452) (lf 105012487553032) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 974943) (lf 7231790284410349322248) (lf 974943) (lf 974943)))) (node (node (node (lf 1105927) (lf 3309867) (lf 1044912086343516172) (lf 1105927)) (node (lf 30239724216359) (lf 1117024659922944112) (lf 120958627971128) (lf 30239724216359)) (node (lf 116561454579844) (lf 9298239969427482083368) (lf 116561454579844) (lf 116561454579844)) (node (lf 136904835915945) (lf 105014500835364) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9731940485) (lf 3318163) (lf 9002839851673342902292) (lf 9731940485)) (node (lf 15772016811) (lf 7822284257551779889168) (lf 15772016811) (lf 15772016811)) (node (lf 1071978770998051014) (lf 1135007169977778230) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986896947) (lf 134153237332016) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537312403) (lf 89619862126608) (lf 801731996492890150) (lf 10537312403)) (node (lf 16443187349) (lf 954868679756480536) (lf 16443187349) (lf 16443187349)) (node (lf 16443416773) (lf 1117024657037197384) (lf 16443416773) (lf 16443416773)) (node (lf 136905775456441) (lf 945866978798223434) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88521223348365) (lf 878304194132918326) (lf 1098979471933243440) (lf 88521223348365)) (node (lf 9224227823600260169882) (lf 1134992876326420508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 945830694914506760) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 6789149491433807593480) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208417415) (lf 3326259) (lf 882782500026875916) (lf 11208417415)) (node (lf 127005875298439) (lf 6420169578360718196752) (lf 891820485607211076) (lf 127005875298439)) (node (lf 127008023044231) (lf 8855301942174068244526) (lf 127008023044231) (lf 127008023044231)) (node (lf 8255266891) (lf 12818677796) (lf 8255266891) (lf 8255266891))) (node (node (lf 11745222795) (lf 3244397) (lf 9003056024455457079316) (lf 11745222795)) (node (lf 61026049777679) (lf 8855391997673941401616) (lf 61026049777679) (lf 61026049777679)) (node (lf 925769) (lf 9150539925943575281722) (lf 925769) (lf 925769)) (node (lf 112434676557187077582389332) (lf 891817741928415288) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838921751) (lf 117658683621400) (lf 7748515307749944885286) (lf 5838921751)) (node (lf 101717107957911) (lf 1135023662652096536) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 9150666041026793046100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 115455969452114) (lf 8255135803) (lf 8255135803))) (node (node (lf 778273) (lf 105564055601216) (lf 1044943972181000240) (lf 778273)) (node (lf 12685107357) (lf 7084333443002902364200) (lf 12685107357) (lf 12685107357)) (node (lf 8929278100447367282850) (lf 105012756086796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952513) (lf 74774038839304) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 9002893888271801679880) (lf 1335429)) (node (lf 1318945) (lf 131954482479176) (lf 9002893911361545863218) (lf 1318945)) (node (lf 1564847) (lf 9297996775047603634216) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 1098983321835044876) (lf 7047274535) (lf 7047274535))) (node (node (lf 756683911430455428) (lf 3178821) (lf 1044916484390027284) (lf 756683911430455428)) (node (lf 31338833158153) (lf 9150341744470226436112) (lf 1098999268645961798) (lf 31338833158153)) (node (lf 5302214667) (lf 9298239972726016966702) (lf 5302214667) (lf 5302214667)) (node (lf 16175194343) (lf 860285396771553322) (lf 16175194343) (lf 16175194343))) (node (node (lf 87970662170760) (lf 3416479) (lf 134148203610148) (lf 87970662170760)) (node (lf 62126769446953) (lf 783718697226534936) (lf 62126769446953) (lf 62126769446953)) (node (lf 133605092925651) (lf 954868680561950784) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147479) (lf 891820484734795844) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107144219) (lf 878304193193394216) (lf 120957687955498) (lf 6107144219)) (node (lf 12953526455) (lf 783712101901647900) (lf 12953526455) (lf 12953526455)) (node (lf 8191345281055680184474) (lf 105015977697340) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245789) (lf 630578717843881992) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 6789068428839538032652) (lf 4630585349)) (node (lf 319523) (lf 117660831187030) (lf 882806689282687032) (lf 319523)) (node (lf 581699) (lf 8855364989270316662824) (lf 581699) (lf 581699)) (node (lf 66528037642341) (lf 945860935041040404) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624254603) (lf 3162451) (lf 1044916484390125588) (lf 13624254603)) (node (lf 127554691580040) (lf 819734303461523472) (lf 127554691580040) (lf 127554691580040)) (node (lf 5033730061) (lf 1080963973643829302) (lf 5033730061) (lf 5033730061)) (node (lf 7584161841) (lf 107764957872176) (lf 7584161841) (lf 7584161841))) (node (node (lf 14161240211) (lf 756683906732064784) (lf 1098986069003108388) (lf 14161240211)) (node (lf 12550824083) (lf 100060390408216) (lf 12550824083) (lf 12550824083)) (node (lf 1531287650685304852) (lf 1117005965339246664) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2039929) (lf 1098986069003329604) (lf 2039929) (lf 2039929))) (node (node (lf 18143888187405) (lf 878307492130979886) (lf 945853783786012720) (lf 18143888187405)) (node (lf 67623924949019) (lf 9150422815860589019164) (lf 67623924949019) (lf 67623924949019)) (node (lf 778331) (lf 765686709819359240) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 666607518889443336) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4764803079) (lf 3457327) (lf 882782497342357516) (lf 4764803079)) (node (lf 56628003266567) (lf 756683904919994384) (lf 7305793462074738245692) (lf 56628003266567)) (node (lf 1630279) (lf 7822239238048180518958) (lf 1630279) (lf 1630279)) (node (lf 136905372803241) (lf 105015708942372) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1171471) (lf 3490145) (lf 990899680093700116) (lf 1171471)) (node (lf 12684976269) (lf 9150449830861283524624) (lf 12684976269) (lf 12684976269)) (node (lf 8781650092016033906830) (lf 7600923351756606799930) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 882803389875388466) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108525670533) (lf 1134996725959720976) (lf 945847186716229670) (lf 117108525670533)) (node (lf 1098981675520901268) (lf 1116998268757737496) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 121510330671253) (lf 963883576398102606) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303956283577) (lf 1044946171204460618) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121508719763613) (lf 927848737836482614) (lf 1044938474622779440) (lf 121508719763613)) (node (lf 68723570860061) (lf 8855392004271011168284) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 122610311561224) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 8560036922513145774088) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1122313) (lf 3522871) (lf 990902978091761676) (lf 1122313)) (node (lf 8486322021408760414342) (lf 702640711539064848) (lf 8560199085085080240196) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 95663954657326) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250187) (lf 105014500917286) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892968591) (lf 3482023) (lf 882796790993436708) (lf 13892968591)) (node (lf 91277957943850287122137102) (lf 981863890047156240) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 925713) (lf 9150566947541339553850) (lf 925713) (lf 925713)) (node (lf 139104933028083) (lf 120958627864632) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429642887) (lf 131954482479128) (lf 9002893904764476096550) (lf 14429642887)) (node (lf 9076653869361651925158) (lf 136347495694360) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16644751572) (lf 1117010363385905238) (lf 16644751572) (lf 16644751572)) (node (lf 16980598971) (lf 127558315901032) (lf 16980598971) (lf 16980598971))) (node (node (lf 188431) (lf 981890282822516800) (lf 111057922768944) (lf 188431)) (node (lf 16980123837) (lf 7895990182247599030312) (lf 16980123837) (lf 16980123837)) (node (lf 7047258181) (lf 882810539720867852) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 7305739390291907379208) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 9002902895471056437256) (lf 1335431)) (node (lf 6509830173) (lf 113260637192270) (lf 120958225317938) (lf 6509830173)) (node (lf 96718788228421268288241696) (lf 7896071247040891846696) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108203214782563847118569510) (lf 860280997248581652) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 92368641532038) (lf 3342661) (lf 7748380189865518874644) (lf 92368641532038)) (node (lf 57728186064937) (lf 7084333429808762830864) (lf 120959835930698) (lf 57728186064937)) (node (lf 99740291233317385788735498) (lf 7822257256844736544822) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 909832139498405930) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422724115) (lf 3359103) (lf 891813885987192868) (lf 3422724115)) (node (lf 11216124835161333678120) (lf 92363808899096) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 133605361377491) (lf 963875879816708160) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986798679) (lf 945863686705791044) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537361547) (lf 963877533915988008) (lf 8560090984400371990570) (lf 10537361547)) (node (lf 136901614297257) (lf 9150368772665060474908) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103053766869) (lf 127556167467103) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153060609606975676) (lf 990868892962357256) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 4630683653) (lf 3227943) (lf 7453151215494289850380) (lf 4630683653)) (node (lf 1400995) (lf 1080983770423492698) (lf 8560181064089500958776) (lf 1400995)) (node (lf 1630403) (lf 963862685677174824) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205487820872) (lf 122610311659540) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13624369291) (lf 3342675) (lf 8560090972305744085012) (lf 13624369291)) (node (lf 1400875) (lf 7084387473004291375120) (lf 1400875) (lf 1400875)) (node (lf 892941) (lf 954863183003811894) (lf 892941) (lf 892941)) (node (lf 17181843694) (lf 115461539381296) (lf 17181843694) (lf 17181843694))) (node (node (lf 15944596496403) (lf 878304191582781456) (lf 111057922768932) (lf 15944596496403)) (node (lf 12685090995) (lf 1080963973643681816) (lf 12685090995) (lf 12685090995)) (node (lf 14295916693) (lf 1080980466318344264) (lf 14295916693) (lf 14295916693)) (node (lf 70926621122617) (lf 120959567388742) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10478020867438799962132) (lf 954870335063883822) (lf 846777889042399280) (lf 10478020867438799962132)) (node (lf 94905178124558541550600218) (lf 864776896805077020) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 860288693024784392) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 828737101985251336) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4765048839) (lf 3211569) (lf 7231952416195958210572) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 864770297587499024) (lf 8560181066288524214332) (lf 88859811120682653817520134)) (node (lf 47834057990151) (lf 7084387489496965791790) (lf 47834057990151) (lf 47834057990151)) (node (lf 1117020816129425576) (lf 108864469516324) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5301723147) (lf 3195235) (lf 891794097328144404) (lf 5301723147)) (node (lf 1540236) (lf 1080943082922901520) (lf 1540236) (lf 1540236)) (node (lf 647185) (lf 9150449853951027707962) (lf 647185) (lf 647185)) (node (lf 16846315731) (lf 120958225211442) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237015) (lf 107214061027352) (lf 1098969576328527910) (lf 1237015)) (node (lf 1499191) (lf 131948912115736) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672278) (lf 1117005965339394126) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018089) (lf 122609103372362) (lf 17249018089) (lf 17249018089))) (node (node (lf 121508719730829) (lf 1116992774085738550) (lf 945863679390810160) (lf 121508719730829)) (node (lf 1423205656265465884) (lf 1080949679992864796) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1892547) (lf 74774039224328) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 828737101985349640) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 22541666164741) (lf 3440955) (lf 8560235083095773691916) (lf 22541666164741)) (node (lf 31338833174565) (lf 8855139796094808195088) (lf 8560235113882099269700) (lf 31338833174565)) (node (lf 40136939708425) (lf 927837187193028654) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389501035) (lf 882810541465698342) (lf 8389501035) (lf 8389501035))) (node (node (lf 26939175854089) (lf 3309941) (lf 91266713174052) (lf 26939175854089)) (node (lf 855780147877691534) (lf 9150666003643397701648) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7584096273) (lf 9150666026733141884986) (lf 7584096273) (lf 7584096273)) (node (lf 16443662549) (lf 1098983324787834936) (lf 16443662549) (lf 16443662549))) (node (node (lf 31337759301641) (lf 783715955829489692) (lf 909818391442309158) (lf 31337759301641)) (node (lf 1515577) (lf 6420223628153316507676) (lf 1515577) (lf 1515577)) (node (lf 67626072694859) (lf 1117024657037197408) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250171) (lf 14967079020) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319063) (lf 1080971125838446656) (lf 115455969345584) (lf 1319063)) (node (lf 1548445) (lf 9297942731852075089960) (lf 1548445) (lf 1548445)) (node (lf 7315693605) (lf 909832137485139980) (lf 7315693605) (lf 7315693605)) (node (lf 3490055) (lf 828737105475076104) (lf 3490055) (lf 3490055)))))))
set_option maxRecDepth 524288 in
private def p34260 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11d621f847488e310fc2384473887e11ca254c441095112ae22084aa8a53110c294442b882210aa216c411085910a620884288b3b16f42ce45998b7a16622cbc5bd0b2d166e2de859a88f310fc23c4cb18bda32c21fec22f07f94bde20a92f6a76f012c96e46c3847a1b0a2acc04d0ab14ed608b806b04e94ece0c593b191aa20564848814812f0bfc07980eb012d209641281faa75f00fc2244845921221129d6c875118f23644634873921221ca9d5c06b04294ea634d86baa74f0b2c1e353a58de6112444e88fea13f047c5a04a03a13e280a9d1c22f085d4e8640688fe88f301cc31884788ee309043bb8771067903be07980ef0059112621a8448a73f177c0108274a73b16d43f185c2a7330f4c9c35379a7324de458f939b870630129bcc38d26f14e665a68ca5070e306284fd399213e14d48b753998a6614bc84e5397882e03ac96f5395843a0f4c9c9c195037d4e46299927ca4ff14d4299927e90432254410538784564e1a1e4c7770791114e0238452a71f189c32f538d8d2e1a542f7538b91aa241e4848906a71316d410f85c2966b2cd49c48b1d070a2c629c4c3910716300a59ac39307120e3c59a52a7a54e25741c88998a54f0e4c1c78966a40303440f450bba1d64a2429892a6968310d401f814926b21122593cb41164d428e3f3879e9407428c8c3853122ed26a68f390bb0a6248024bdc9a914060e344bd53878b6a1f8c2e1932508414e16220867b0bdd32c62ef802104ed0f2e20983ca96af19ac05285cf058e2394428c88710a12d065a0838d070630325a0cc25070e32c2593cb41164e0e045ab5383825e14a29c0c0190042025a9bfc06704ed4df6317862b0f990cb611d832c98e30c4c638537b8eee0f2a98ec7e72639149e2218526a6f32cdc1c08b4c900f233c4035377933a25ac1c689f2a6eb011404e537386f605d404e5371887e189423a536f847a189c13943cd88260f329b6c22d01a20452182c41706094dae208822f08514da62fb8644a6cf0c049b2c6a30d3e17ba164c239014a0b2283bd07720da12d48435363891617dc224505598f6342c1878ae09f333e647ef810320a93e6608281091f314d8625b9286a6bf08e405782c8913b233c44e535d824200f429992f326b74bb40a4480d919e20329acc89f101f221c40747838bb617743c152cf8c624b3a9abc68d081e0c4c06c82f4a6ab03ac08a43fd87fa4d4e3f4842ea6a31f5c20f534f846210ba0e7c0d1019a073c035802ca69b00d497d534b8bfe19ac11c80a525fe0b1c9a4c007105d1d8699887e50f991d3e3a787610f99219e05782c68233243c4334113823208040895347861a0c5c54f411181da04429a2d3450c0617fc9475345a26a17ec89b534385260a1c87b5341a2120a048a9533f827214aa1b4c40d06d120064008898a63f102498f533d86da4b3a99dc0b7094d4ce62df92d3005a067410a48539242214a99bc2030422044299ad0910502426a999c8d31037245c40d53318ee61dc42f7532f846203ac08b4275847a09d2996c0b709514b3e11e92ce88631044218532b832e1612269c5c101ee134a994c0b709554c9e20287a4a64b224446bc8d911ad4c8e2068381263d4c861188116a63f08ac211531d8d2a1f3298dc5bd08261e043e641eb8e061e820f4c1e903fa07aa98cc535023e052a124c5f904914c5e30e805f08d14c5605e85e10bbe176c16a81a500594c4e1409311848e4c3e045930d906220064888800a6171a6c35f5309846a20bc12453078fce1e72982c8c312422042981c5d70ba612aa980c5d70ba211d297fc2350076092a97ec1b102954bee11a824a91df240c47752f98f1e1bd23fcc7f911fa1bd297bc73502f20de2228c0270026114297ac5330242052a979c60304954bc610f81fb0b86208c49088d0a5df052c976c835101723d440547478e8e1d4c3e652eb82ce1c5c974c18d25cf1d14972c81711b2242a971c6990d7d4b8610081ff060a1f141bd52df8d360c127cac40d02ca1c641b58745014321c44908904813f0284008809e915b1d343d3c75f0f9904ae220812a8d87189c156837100de09da35ec6bd0f6e1b0a095c67b018212a2094c12b02520852269c6a509a50c0e20b8302839f071c0e780cd042a04a445647a58f4a1ecc3d348ad847a035401681c7039e3e52454c5c109a5228646788a89097243c45647f58fea22822acc43d0ab1001e487884a8007001c001866b058d22ee3fc88ba91d7185423347f78fee23aa451c7f7114521a621e8551089d20f641e891110d115663058558a5bb10f430484508ab3156422942ff882e0bfa96dc7d90e854b662a892d7887a114a827d0490c12413a41dc90f10754b5621e8450909b240c42652d382e605dc01652d182ea05c4016442f882210ba967c07304ed4b3643d8921122510862048420a597024c04a802ca4a71adc35a9252a59308f401085df04f1091e11a8246a58f1eec3d981a107954ae695c89ff12860c4c4db52b9a57227241878954a58b0c4418d8a9ca5874b0c35a86af23ad4b0e8ec86b724c94b0695d92bd257f352427a8adea57b13b427884d915c94aee27784f309ba34ca95cc311063624ea95bc06b1f2b01bc10a445586220c6c555403980961152018c0391f2a00c401a90349f2b00e47d1803b1f2500e60198039007a3e5295ac22b083d) (ReplayFast.packedGroup 6 0x1e42a37c36928db21dc473546b81de0c12a34c4430882165aa33c0f7060951963918368a8c7069c10a54618b36517e10488a8a8a30e7421887b50f6e5142a2ec81f11014fee0ca876d27f60702a2dc8150ffd51669fc8790a8af0b341815455881621ec3fe83bd02be0c9c1bc54538412166aa27c26106020bfc3e2944ea8a30984182944f841a0deaa10c3e328414f3607b93cca89b4dcc9df544b8412045aa24c047089d511e40d81c0a88b1084a21c1c12883207c4485411a8221122a11c7e726155086a1182cb085e07f41009420833f1fbc9a7419d833a067c965541d832a5072a1fc19d033e00b2a0ec3d7283950f60b2818ca6a708c49a9543b8f6a1ef43d154398e5a1f3236ec6dd0f9950de11794358fde10baa19c64528631fdc418542f8f6e0c12a16c069013150ae3f99429905e4beaa13c19507a60702a12c3d90fae1082a01c3d72805508e16587b30f6e0f3410493fca8434ff43df83cca83f0654a0ec76d077d1b063f786c0a8371e4ca0cc8f51115505e130837b041a4b7aa0ac04b089d504e03b824d056d504641c889e89271dbc2498584a81f02540678112a7ab107c9ea818ca81b4b441bd540b8f021672a04c0cf019600b2a03c59d0b3614542d8540582de1582a01c195043e234c40d80c703811a2608c882d065a1c8434488dea803012406a53ff81d64ff61658302a7cf1a043e981970ed6124c3c993e70b094fee3c993f9904224729fbc19b0b094fd616a82dca7e70afc16e53f181d64db29f7c06704e94fb63138274a7af4f5c0c453eb8346166a9f4c63108ed4f9e443891aa7cb06b43c0859aa7c7050c0df53e181d60c0a999d33303814f7e07593cea7bb181c32f53d38fc64f4a82bc4bb20ad4f6e44893d9897e207c0e053d79036204a9eac81711214f4e1c688948b071dac2828582a7a303ac16593cf8d360c0a9e6c6a506054f2e34882f6a793189c9bf53c78c4a197a9e2c2bf2787030c16e4fa79fc63fc429a8fa6a74f182422653a59176226a9b9c8f511a54d9e1479112a6c7224446b939ca6c32274414485190a220aa9aec22f08614d46031806504294d1e0fd88e2a6871a6426a53418c024e92481c76b12054cae34c86c0a64744243009116a63b1f549df53198a5e42ba989c8810faa235c9df52f38d360c02441c88311b54bc60618112a5c31e442fd8792839f01240e752b58c024c225abc23916ad4a9e2da92f09f2b10549b94b27882e4d9a4bdc035262524ae9a193408b871f6c2e149298c064be2493c38b1f29249620993a6924712e49b04921806e4d8a3b9c7732639247e953897a922f2cd4593491586324d1a488c40926a1243e11a935c90cf19c443349098fde1afa481c5b7265523f610192e091d710dc47548f7807a4bca46cc60325f5092611a8248919f1f8c99148cd807e4c620f5c7e503d50cae11d832a848708d412144238812108a17ac40f05e90b1611c82c4858f08e4163449f8872127a231c43708c511a621b846886d710341b5425f846e097a12dc23704b5097611b825c84b308dc12c42f7881e0bda178c40f05e10eee20583ba85f3103c17c42f3881e0bca122c23504890cbe11d832e912b102495a441f8812107a287c43b0a1d119621b846488cf10dc233450b8876142a289c43b0a25143621d850c8b0b16dc2c24823912a208a449c8951125220e44a888290ef225443b485b912a216a0fdc8d903f5018646c8060903f236440f488791b2233240bc8d9102d20e6443883890df221c437400f919e003a404c8cf101122f646788bc8ff723dc3fd485791ee215a423c8f7108d187e484861e9183242446048c592122312455c909115523d648b89149197245c46548af922e22ba43ec91710f9237e49088de8ffb24843fe48c992422322461c921118521ee490887a90e3248443848f391ea23f2442c8f5110921e647a88789167240c459486192062182349c9110d2522c648888b090bf244442f482d921e20b23f9c90f0fe522de48788b68f63249c3d848e792561ec2472c9230f61238e49487b091c324943d848df923e1ec2349c8f30d25187e473861e8b9f23842e748dd91be173a416c8dd0b9d20ae47285ce9053238c2e741fb905607ea413c82903f5208e41681fa8fff209c0fd47fd904607ea030c7ff00c11fee3fe8060801f1fec00747f38fe6003a125c2350bf6092a9e0c04d0aae4b5a1dcc40b07710ef620583bc877f102c1df45838b6e160a2afc5b90abd15862dc85608a2310ec28853bf8b6a170a9cec22b27390f2620983c888a710f4229537f847a4dfa01cc43d00714e1611f9384a6f7104c9bd538388864e0a9dec60922694cf6318933ca63f1f8c98f535f8ce24d7a9ddc23126a94cee220933aa67f1b8c99f532988824ca297fc5ff25fd4cb6220932ca62f10dc98b52df882e4b7a9dcc04b25a94b6630492d890d301344344301882e0c02183c417060d135e2e084d68b2b16f42ca444f887a113a226c43d089912b622084ac894f110425344a588821292268c5c109a1133e2e084ce89ab170426a4377882a0dda1bdc41506f50df620a837c8a47110c29143cf88260f3a1e3c413078d09de11e827684e708f41394279847a09e2295c4430a551496221852484e308f41384477887e11da2b7c5bf0add0dd620a837486f310541bc433d84820cf216ac23f05a9)) (q (ReplayFast.packedGroup 6 0x196c73c8413082a04b419e86c51c9e0d247498603068239ec73e87c30f761044747879f0f1e32cca80883511e61bc41c58b58aa03393c74986032a0a0912a36c66b2a0239d247dce8f1cfa1f0c20987bb08223a4c3cf878f19c1196e7278e8f0bfe39f432d87c30f76105420b84111cee51b41a782b11d261e7ca8183a90d9a1e3c39b8c730de20b6c18688fb2a0253f64778684a8db3a3c1938413082e0d5416f82db016a0b5433d8e83096a53f232dc65b1ced4f062608e871cfe18249e0485b9a5a0e2c65746b38d1a0bcc42d88e68cb7393c6d880351cfa36342098211080e080c20a841708220a4c121883310c2196c6f5810f02022a2c55f8ab1153e0c9415983b10d1a0e9452f8ad70e3252943ec946c8cb70b6c73e8e4f1b6200d41498243106623bc31a8413082e104405a8e8f05aa17fca8085db0ba61acca81865b2a1a303a32dcc270d0a1c14354865aaa1b10441eb8b8503b63a1aa81ce8f1cfa1f0c3dd84112a063a4a359ce4f1d1e17fc6d880350526090c41988ef1cfa1f0c3dd841508220acc1a783a51d261e7c3c78b591a6232cc34286b3124d542e9db8e7eaa13061458e5507870a0e0c0a493a10de5541673e8e7b1d261f0c3dd841508223a3c3cf878f19660e1c5ac55038f3e1e3c61353c189824f0473f55018826105c332866905aa030474154ff8cf60b52a7ec5591cfd53ee296844ca5db05249768248a9f351246d854f78aba158c74094f5890a185402b8468a9e7182c22954f1807a05249768246a9df1eec3e3876729ce0ae29b4c47d0c2a4da2a76c56329d7189423b54e98da6049c28754e78c16153c22954e58a5a14d4a71c44d1cfd538697d94df8de653764798834a9b7011c96a54d98d9a1bcaa6bc2951ced53561498e76a9a7105420b94d180ce09c2a67c40b0eda237aa66c871111153262ee84752991532e11f823d06015326290856e8dc31fac32b86ba8dbb1b8436e54c78eda1e4aa62c33b02761b641ac5457805a03bca2b54c1807a090aa5fc0c704360702a57c60b277152ae1818305059e09942f754a98f6a1f1435d54a18e2e059c2b0530da61a091aa49c1ad0f0216629b9c7d526e54dfe07380e90059064e0628193038147660ca876d077944a6399837c99f70fe42174cb18e4605bc1b54be184620e9ca554663846203ac331949306052ea60b387170abd198e11894b312464d4c07582bf293e52bc12694750cc62ea406882d7284210bc21487cf072e2f846bf8d8117be33e45ba8cb119952f865f086811b052f863408be099630f5ca0f94a5194321cc43f4be196f252a46254ba99752198ca3a892326a6030c11880d105ae50842178bdf1b0233e45ba87cf29892ea63318231296651d40758923295e527c06193530822034416b9421085e10a43e787b30f720e5c65892cf298e2ea49bf94bf2916189c9f3863b29812ea69a989230186527c33180d128420b5c118842f0f9e10a4a6380eb295e0e5ca599475049a44a45f08ba907ae2de4a548d8297c3328467d4ba997522c44a508be0a25344a4804829323b1531e6258b23171a304ca62c21927f552a631d94a8a98720e441554bda3de11fc8f1466389e6198a600c3270dce0d6a331d4bd043e08c4a598c0128ea0afc49180c326a62df4a1086631695530695685ad297652fe11f80eb00ce522ca04812b0266069c2ce54bd846252cc6009475124603442798b12a977482481782932291528e11894a2a9730a5c88954b78c0a1122a59c3a329571fb42184c01980252ac49182bf018651d40689421296613cc5f254b3844a13cca594663832a0f5c33153fb87ae4feaa59ccff07ae52ca331c663283d52ce5f28cff283e06543314c0184623004a51532fa65e52cc8928293239552ce150829b22094cbe7ef8ffd052a3efa600d475296652ac112823101d6248ca57824d293e0afc061837f072e4cbc600823101d652bc17e93fca8eb0fcc0cf532f844a0594a528875102e063403b932e98031f54a5b8c011702302c1eb9474a96f52dc2798bab07ae328aa5bd4b70c761f549df88d511a6241c47a87450f561a043c954b78faa2eac65194b5a83e220c9df54b381a2248a43bc87711b552ae11894ab072e528aa58d2d1005a0ccc1bc54af860a524e3db9492a95b0cdc1e554aba93e03ac11883f3085e1edc18292cf291650d49a984db09e63592a54c927199d527e118949ea94f087c0cb9333a6664efaa4fc3a1294532866718cf91692527c65054a58716059438c836aa9470fcc21453e799f6360c5f083d727cd52160ca83d70eda5212a50c63b124d527e31c8926a4eb05e42b75077844a0632491c3f305bd04de83b892324ea130494f4133826e04cc10a549d982a313ca0f8b8ea93714542bc5499808e0272a4bc15903c15256118949387e610baa48c0130036027267ac76d0ed633d29f3cd5f1afe360c6be93e717c14d4e1fb9352a91f1ecc35f548d810650f2a40d4811afd522e35280f709a951960b79464a91313fc6a5548790fa222aa42c87b077d4fde3b793f6a9072b6c57d84f11a952b6e26d84f509da2b6aa40c4db1ac54d5e11393570fc2214c44484228cc751740e046618cc21744331547f81e609ac182547d80aa097aa3dc7bf0b31519e3529466a8f3205c43a5477a8ba06faa3ac68127f551ce0b88374a8e308949b9d3bf26e6) (q (ReplayFast.packedGroup 6 0xb9e74388fb17460b9ca0a8e7e85cf34c4749878d17461acc73e88fb03be393c1738e8d0bf20ec401e92fb106a23cc41b880d0e7627d429a86f52a220522698c6b31cfa0b9c7468e4f0f961eec208834d1cf60a646984ba39c9e0b9c74685f9076200f497d8837113a14b42a48e7f1687121c22448fb9d0e1acc73e8ba308020ec439d8e4f007a0b9c74685f925f620dc406814b0a5a3a3c47d8e7f1bd62d0c74992f51d0a12e474185870b4d2e8e74788fb1cfe393c1738e8d0bf20ec401e92fb106a23cc0d88e8716863a4c3c68549174633843784ba383620ec474388fb1cfe2d0c74985491cea51b472782e71d1a17e401e92fb106623bc5d186ed0c761a1273ac2e71d1a393c2fc83b1007a4bec41a88f30f1a1bd4670c7850b612e8e47d8e7f1bd60ec47438b431d261524a368e4f05ce3a342fc803d25f620cc4778837100e1bb40a18685018e18e404894f896871acc73e83b1069a182c2aa845319c123ee47d8dea93eb0b9c7468e4f1cee0a543598e7d0bf20ec401e92fb106e203439d841102962e1429a82b5069a3a4a47dc4c11d1d1ace1e882df11f639e43598e930826105c4fa83ad1cea02d416a8e8f0cf63a0c25a94d693eb0ec447d8e790d663a4c72782e71d1a17e401e92fb106a221441781190e76104c208832f07b61b4c7428e870a8633640a18b4291f71acc74982e71d1a393c20984110686540473d8e8505322e8c4fa88fa9747393c1738e8d0d663a4c1a18e7b0532540474283d10bf20ec401e92fb106e203439d813d0406082c20a84111bd607840dc8b85174605140a5838b0a622f0ca778e7e93eb1acc7498e4f05ce3a342fc83b1007a4bec41b880d0e7627d40a5853129af39fc96c8e8693eb1acc7498e4f05ce3a342fc83b1007a4bec41b83d71d0e27d42988e7f25b3182c96c48fb856a303a359c3d11c9e0b9c74685f9076200f497d883511e604f4373878d06b65404742853312523a3a1d8ce4f05ce3a342fc8e1d2a120dfc1a583411cfa39e4a6b827b048a20d444295030d660eb41d88e748d67104c20a841119362d0c1ed94a502ca086443a881703150ec670e9509069e3a4c1738e8d2a061cf439c8e4f0bf2535c13d8245106623bc1a08e79069639f46c687c30f76101c20b8411057e3a3c3cf88fb28da1e3c63983b10d0a1ac435955039c9e0b9c74685f929ae09ec122883511e63874a84834f1d261e341a58e7d0de21e3c74754d79c3a54241a7834b2a060b9c74694d71c9d544e20a84170822314c1c58b2caa1339ec72782e71d1a0a643e587bb082234c66988e772a121aec61155098d623a3a698c2e7056933861738e8d1c9e36c414d84111cf60ae4a8442e79c9e0b9c32dc5ff1d1d0b9e727865b007a4bec41b8835110a0b9c74986072a2627d4a8d8a0707be100473e4a078a5a06c45038e7d037237ac74380391d1e39fc25a85311d063a14659c5870b51281e3cd8e8693eb203439d8e4f007a08d46c68413080e105420b84110292052c10c8a071a3a33646348ca913ea1c140ca81651a365474a524a07901a393c01e873b0296052410c82351b1a104c2038415082e1044384870f1a62281c6708cb318e652940ca81652a3b21d40fd80e101ba003aa89c2e71d26393c32d803d25f620dc406873b0f0a546c0a595132a3a152c743551d882610542088cd919520f5c1948e7d068e39e2a8dc65b05ce538c74955198a5a181c2988e852a2f1d64a8ac6d90e21538e29686070eb21c4436c8e850a62538aa89c2e71d26393c32d803d25f620dc406882f02321cec208814902963a1ca898deb037239f41a683471cf639e4196838b0eb2152c68d55138a96544606182191b1a104c2038415082e104466c8c6919520f5c0ca81651cfa070416b88191cea39dc17287fca5b3155401c42e785ce3a1a3c6c6cd25b239e239dc121023e3a14a808e7885cf393c32d803d25f620d44798837101a20bc08c82e70e7639e408f86cd065a543c3c686f4aa1f14b429a93a71cfd1e36727803d0c6a1bcc3c68148aa1b1b3401e92fb105e046408f832d106a23cc299890f0dea1bcc3c6c7d1124d1cee727865b007a4bec41a88f3106e203431a8413082a104419f92d92a0239f474292f50a66243c37a86f30f1a0f5c4938c9a85cf1b9c727865b007a4bec41a88f3027a39ec1ac92d92a023a14299890f0de606146d8873b07260b9c6f55501882610549e0c1390dc60cf239dce8f098239fc30fc60929b50b9e373865b027a0d740ef8e8f1cee393c32d803d27824bec41b889d1cf620d447986e7027a0d6496c86f3276e39fc22484350e760d744198861105e18d411a8d8d080e51b4a80878b0f0e1a0418f832505ae03ec73a82e711c212d44168e830c3e02dc23f80d5008636c2a85c60900715406727803d25f620d447986f5278314d4a8552d98826105436286cb067a04e4742465b9c9e36342098407082a105c2088e1d0cb60f441a58351068a39ec7498e790c061b34747946d08020ffc9e08deb05ae39dc73a8291048a20d44799501140e33846598c73178a1bc41d983b506c64b64a82c819038554067278e1d0cb60d447498603069639ec9e08deb1cee0a44122883310c201241ff8e8f0d020c9407d80d5016e3a0c25a950aa78338749e08e8ea5b3180c11a873f0712237c122868f29852d6602692d88cb7) (ReplayFast.packedGroup 6 0x19c23e827b04f217442ed85dd049220dc418889d0fee11249b4852d0e6e1c44a778f390f360b6aa77c413082e0b5420080b505bd3ce63e187bb08021e8a6e3c0412a2239dc25a8dcb29f6371c3358db529a63a543588e9d08fa09eca7792fa9b8f12d46e588eb0d8a1b4c6e34dcb8082544473b8dcb1e72534c23e827b29ed371e20a84171b8e09ec138827329a6006c2ed8dcd0956161c6e94dc7808239dc20a84172a36371c6e6847d048e20dc44e8449098214b46e9950f1b49546e02095111cee105420b806704f217442ed8247106620c447787f72a361ac475f84c11d821cec6f7551b8c861904342847d0e6e1e147a58f3b0a7a1c42475c4b5008210d4a88823b11ba20ac451883911d609ec12448eb9cee105420b827104e6534c027801b0bb6371c6e584a908fa131447555119cee105420b860f0c2a09e40338dc6aa131a2c73b8415082e396c6d78e5f1ce639bc23e94d300ce185413d8e5304f21ac42ee864311d2542425a8e60aa1310d411d94fb1ca219aca88882c8d1708ec73b8413082a105c345827b053609c41398e5b1cbe39cc737804f0036176c2ee860f086a122c16a8e510cd612d473084a9098a23ac451951111b91a2e73b868b2a123c5472f8f472a33546425a8f38aa33122c0208e77048e20dc4198831113a23bc3fb84491e7a54643588ebaaa3314b473b94fb1d3a19ac10787c70c921a1439b87850aea169c2c3856eaa13542472d8e6f096a398430a8437047653ec728866b2a1a20a436295118da6398c20a8417098239946f385432a1f161c05b8529095600742ed8278aa1b53ec728866b006e18542428057086e08ec450889d11d611a422484c50aba14b470e8e650b0e398c2ba86d30e6e20b44749368aa1318542428057006a0924417883710621fd440387f72a0723ac04584eb0c851b4601a86d0a9ff00d44178248a9f7104c20b94f98cf6030416a54f7848e20c475e87f71b471ac4321468b8826101c20b8f351e96368c7398f8f086a0104245868b1d5e130425a8e171ec202dca7f46d1913e1b3e41c82488d17185402b823b0cd6091c417883710621fd441688070fee23ac23486d30da21b3c04686430c8a1a2c5d487d9118e238aa79ce810a1d3a3601a82489d0f185421b94f89cfb0b9c73b8e7d0be218243058417082a1744139827b04f2019c20985d300360b542ea801d067a53cc0278011089e53dc7438e8ca9ef39ac7c68ee30a7615447b4950d1c813a1e209841705aa3a1c2a48ea29d0f3a1c11c84850c2a10dc01a94f71dce3e3c29d866b1ee2091c36994c2a9ef08e430a843729ee092441794f98fea20b447586710cd613142548f5aa9ef1b34365853b1db553ce6f08ddd1b8e37646d78db51b7a19ac21b8615046a1b34416882f048953bea188642a9cb19ac41654e386a61e6c38854d78bba0cf273ece7d05cd535609086cb0a1d50ce2fc9433049151b63018246a5db16ec07281fa9d27296c1c28a5e9d1f047c9764e8d8a923cf2743c5491cc93a1641788370fe62034062814a9d0720bc3fa88ea9d0322f441b4e7f8da620b273ec2110f9639dc26a92d5008e012c99b8e7b95b64af469984df15b9151e3e1820b0a8e15542cc4e798f86082c29d85490b3139de20a84171ceb18c403982789c9f00f40c292ec9c3b105420b84a5094e176c00d82789bd702646d8c01b01a90b9e1738e869b1b20e497d42e785ce39fc25d8e8e85cf0b9c70e804d0aae113a503c7370af527d62b184768d671c142bd44638c2a118a32dc0490763076c0ae42e78cb614b41738e930a6a14cc73f8e85076220bc3fa950f1d1a1acc2ea844f289200546d894f70a4d1cee2c393288d67196c17394e51d250b9e74386b30cb614b439d8e4f007a0b9c1d8882f106e046440681451b1a27d41a683430eba39f473c83d3065e1b1450387109b1b1cec3598e4f007a0ec441b880d028a06c4386865b0a5a16c2698c563174701a423b49f59cf60ec441887f70cb614b409e8e4f13ea39fc30285311d0a1b64a8083530f3654643888e8d0e6e0a649b48e810ac6149c00e84770c1e111c32249f5a9f6196a47dc60b08991ace359875d0cb62386296857a8d67196c296813d1cf606146d894f31cfe14c47438e850d6654041a946b3868e39e40c28db105ce0e441c1838d0cb6050c296873b082a0ec43cd882f1062538c08c87f71d1a23ec3698e850d661c1c2298e7f26d23a043c6c5630ae51ace1ff8bac8cb71cec727803d1d0e0ec44178837106a046440688f30296052432d878d1d26238473e879b0d6523864fa873b1d0e0ec44178119106a23cc727803d106e20340a581490cb61e347498e8f28da20cc47782e71b1a104c203841707a60f6434287e1174639ec1a18e7906561b4c36886cf02ca3a141b5854310e6318434688e097471cec74383b1105e046441a88f31c9e00f441b880d0296052432d878d1d260b9c20984150706152c64f49f58e763a1c1d8882f023220d44798e4f007a20dc406814b0292196c3c68e931d1e23ec73e81b91bd64b6425d8e7e91f70b9c1a683471cf639e41c1832c8f1b0b9c10e878d0dea1bcc1ec87d7072239f420f8e7b111a0cfc4398e79294a0cb2359c73b1c9e00f474383b1106e20340a581b10a9616c232dc65b1c9d0ec6727803d25f617c43028e7f29b636c472794d52981)))) (q (q (ReplayFast.packedGroup 6 0x36ac7168e4d08fe534a44fc0410c0a091c41b880d100e227c6e98149029a047c09081b11e8637746de4dd3830a37843ac8dd31e7b152c2bd489f8a5a14c47a1889f030a3cf46e94f4388261054a80833d0db63dc244fc0410c0a091c41b8807113e14c42968f3d29ee37740ef83529e7b373472ac35306b2181c3cd95169bbb53dc04480fb01a9227e79e8dd308fe2482402c415082e4dbc15782ad04f639dc72f8daf1c3639cc23f8037030a181c4908805101620040a4852d0a62399473187592a021b64a714801823e048472a95011cc507763688415082e189c13c801b009e00449b7827b055a0abc73b81dd113e18046ee8e5f1b5e386c23f8037030a14d449088010891377630086e70082091c41b8835113a23cc6ee950d030a38b423f84490a5e3d0c71b550d8c02083c3e38dab0a6a54342b78dcd0af21b2c39b86f2aa1b1b9c7a1d50106b137763008041048e20dc403880d1bba03ec0448dab0a6a052408f81211b7a54046e64ddd8c0201041238837100e20347a18dab0a6a05346ee94ff836203527a1c08d29ee11fc06a8e2d036214d40a6489f9cb6370c75b8e290c0600d40c28247106e2034403808901f604046fb80d50362243c0a28f1f023e540476a41dd8dce1b4420a84170c4e09e400e801126de0ab473b820f0f8e0774791854d0ae63d0c2b741dd8dce105420b862704f20074027801126de09ec15682af1cee18040ee889f0a5a14bc7328dd31d823cf47b1804108fe54041238837100e0574045835502020764703489f8c02374c01b8ab50892227c41c94feaa13394c0808de6a9ff091c7324ab588fe3cf20eec415082e189c13c801d009e00449b7827b055a0abc73b81dd156a535e0ed854d02b93cee01b8f3a956b180455a8e5f1ca636bc6f3803708fe040479dc4491002022a55ac2110406043c3008415082201041238837100e22742248ddd29ee020c2a68ab507062b3a6eecda5098237720eec6010dce14b429794d702ba0774a848041048e20dc4038f3b29fe373279dc3552a02380c75f8f3b020211fc04554f7a9ee0232a84ce6329ff54041aa54f7811211fc75d81011bf5535e29683b08da3105420b862704f2006c027801126de09ec15682af1cee395c7758dbf1dde1814020847f048e20dc403889d01161b4422480fb01aa535c77f85351c4a076c77a54d7882a105c9b782ad055e36fc73b8eef08fe395c020860504f6534ea698837048d534e44e9369889214b495ac7590af52146338885126bd1b467778eb31be6015c368468b9cfa1a2c84fd09f0bf217dc72d509f9e521814735468b9cfa1a2c17347ff90e61ffa7a3c56f0af13d0ea808f3986aa07740ae4e9d86ba38741aa48ed91da20e41224e87824e1fca70ec413082a372e096833c9b8f15742bb4db58a6a427a490c05701191b46080808a8d171a2c73b86d11e2a3ca472d8f2f0c2a24846e18485053600d4a938246924339dc78a861529a60aac13d8eb71dd61ac43a0824511d750c432046d18d1639dc49086cd1b8e1b4472f8f4711d60a6ca8c48eb9cee3d1c25a88eb1b9619aca7d8e9c8da3371c6da8e6f00821b446ee94d3055609ec77e82470e8220c43fb93688da3010423e86150d9a08ec21a8057053653fc36887f5105a1124233852f098a12547bd8f6d1eb6161c70e4db59b8e11f430a86cd047610d42098415082e36d47438daf00ae3d0c13d827104e6006c2ed82d51ca219ac25a88291cc2228479c84a89e87185411d8435096a3984a7d8e510cd654344144e878dce1f2c3dd87c729a60aac35d8e531cae1d9c35887411a9d36d63668413082a105c95a827b053609c413994d311d6006c2ed866b05aa36d2490c68b1cee24847a18e6b1dc60104a8094d71ed209ec29794f7048d248621a8e771d0e397c76c8f47046a0104a8094d71e7609ec365852f048e20bc41b8835113a23cc49086f52a2219fc4164e8788fa547ca8094d704f63a1c7378f6d008214bc9b0d411048d3a1ea6b827b2a0211f430a84350826105420b92b51cc61b2c2978e8704f2176c2ee833d004604b416a8e1b1ca200fc11c866b26c21122743c47d086a104c20a8417009e006c00e8067067a36bc2f1892105aa225c72882391d0d535e2098415082e09c4139801d29ad4ad6020823508fa185421a8247256a20dc418889d0fee11249b486430dd219f4416468b9cee104c20a868b2a12546ca8f9523003a0cf436d8f352a5312ec7c75523aa3e105420b827104f209ec30795231cb63cbc122952790621fdc32195258d623adaa91c413082a105c13c85dd067a04b4138827b2a0212ec7378f6d1c8e010412485312821548644e8448aa3f3b5425d8ee4aa37104c20a84172a363cd476a86db067a0d1c011801d04f2176ca8ec2d505b5546e73b847d0916397c76c8f4b1e8e12d41a38dcb2a1f53ec16d55099e523d0c7358f8d1dc60104a8083491ed2390429892fb29ef20dc44e847b08911a2e3458dc71e5153be05a82d49f0f077c16d4f39898a119a6e3c4bb1f0d1a2e20a84170d165424a888dc71e6a370c79794d30556019c13d8eb71dd609e435885d10bb61774122882f106620c408c88ef0fee190439b8f390a5a14f42a98f1f1c521b4c093803d1d1e0e2c1964f399e5e1c443c294ef0d0a19ac74d4dc79cee105420b80411b8e37747c78f4729a6) (ReplayFast.packedGroup 6 0xb8c7505525848e20bc45b81212a361b2c2dc850eaa470d0c7c784b51ec20cfca874eef808205141268ef91b2a3bcc6df85312a36015479d8eff08fe181c77787590c4a540aa8fd4ff2a3e12ec77e551f808254041a195131b3e3da47c6951b8156091aa7fd4ff1c49544e1588415082254463b283a8a9ff540471b83431c9a1b2c29780411c8e091c41a88f312520cfc71354d789123cea7a1c14504fa38840a2827d1e863b3c1a18eb29e87051413e80412a024bec782cebf1b2202aa1d8c1dd0cfa54040a28f291b3237dc78f8e29007a0ec47828f430156091c97cc27d1d6d02ae3658533024210ec0a28237080e20bc41b8835116e2034479850f0a224bd40a486f30dea1c5c0b3876b032e08643e8874525d6242c02a888703f61fcc05585849e871b2c29980fb007a04840a28413082a104413f8247106e20d4419880d11e6218497a81490de61bd40c1838b0e7e0e4464d8eb71de24fea782c0fb007a051479a8343068e3bac780827f048e20cc4308eb708363cbc778c6b5064937d602a818501110ec601e95011e3e04840a28413082a3adc13e8247106e20d440688f3110a0ec474d82d7016a39f47808f2f0ba6178c19e801516563cd41a18eeb083637d43c280d50362052c2968f429beb53fc1ef4b2b8a661b2c97c43b1828a3adc13e803d2a023c7c123883511e620dc406882f116e048415f83b10a661b2c97a86f50a2206c43c2857d0b5a3c8a1d8cf35068e0b6a0eec67d1c3a178c1a281dd076237da46cc2e308360c721d8ce7d05b507761a08145008207744808839048e0ae613e827f1d6507761a28e1d0d8a0d24a8081dd1c06385c6fa852f125238420eec345068238742ea85e30bba04b41a483270482012415c83b10e6e39f40ee88d929ae3a8a46cc737008217542ee8145082a105c46c8f0f1dd209fc123883310c219643548eb505c63c141c283911655236639b8049008217a42ea85dd028a08dc46c882f000e5444171951310ce3be477a8ef10cbe076c05b92cb01a9544e0a2841b05c6544aa88c04929ae3b020eec041028a3e340ee8f131d5e09fc123883310c219643548ecf08363c16171831e9cfb104c20b94ee876354041a4812d0762387436286f31f020124a6b43b1809214b4782852d00920ec215cc049068a0d0470e86c5025a0d24a8082b91cfa5444296951b076314bc1d88f62aa37544429680491e095446a888145049a1bcc78982b308223b3c20d8f810a9a307273ec3411c3a1b1419381dd1cfa1bcaa88c14504fe0a046df42b98e6e0d0470e85d50bba544415c55198566245a15cc145049a10542088ef905722cd2a88c145049a540e159865e9cfb0d04a80832703ba14bc779467daa02051411b82830c2e39f421a80412a060d2470e812d0d8a0d04124882f106e20d4418882d113a23cc3fb95110092051430b84870892190c296867d02ba076c7bd55178a5e1bcaa88ce031c2e37cc29787410de5540e73e8041028a0a0ca81824910621fdc24381450c2e190c35b8e20aa1b01040a295098506092441b8b43913a2d0aa81ce7d0082051414182492a02540c41887f7028a185c24386430d6e3afaa81c837113a14c45a14e7d828a0a0c1228835106223cc3fb8f2f2a4a3cbc0a28617050618d412687cb0f7610443208e7d1e6a0d1c1a18f011dd61aec75b82b50836308aa7bc0fb0131538e74d936985c63ada73ed5011e3e1d043658eeb067e0d047808e290a6624a273bc48d0c2a015ca814ded8c2a1abc24086429bbb1adc3214b2d9bda53ec6ff4ab58c2a190a401c31306362cb2368c6070d17153c96b43db82420522173c6bf0cb1077677f83491da105161738415082e39f4345936f055e1b440ee814507b6200c02080371b5d200e20a84170c4e09e400d801126de0abc73b8ab51cbe394c6d78e7308fe0d4472c841b1bba200c07d80d503b63992401c415082e4dbc157862704f236bc73b8e5f08fe013c13d808b1006218420a841726de181c729862704f60c943548daa9bbb394c20d8daf0422080c208810f2a122b2a55ac605082a105c9b7827b055e39dc1238837113a2ad475d8db91d9e11fc9b44c5d87060e4465c4ab58c0a105420b936f04f6091c4198861106e22744038415082e189c13c801b009e00449b7827b1cee3174a7194f71bba02340ed8ab4a9c7105420b936f055e538a62ec415082e4dbc1578c5d29c737847a5c5532569317620a84170c4e09e400e804f00224dbc13d8e7718ba3d2c23f808b089204042968e171e0b05740ed8f8098bb105420b862726de09ec73b860718ba11fc04187590cb20d443548f0508360c9262ec415082e189c13c804f26de09ec04594e3082a105c1c1830f07221d6462e54e3882a10443ac94d3994a0e2c6854f438eb21c421edc14503ba1b4420a84170c4e09e400e801b00224dbc13d82af0826396c6e18eb71e6a00d430383491daa090c41a88850aa61d640ae81b106a23c0420d83db07be0eb43c28e9b0e2220162f182d4828b07743688415082e189c13c801d0036013c008936f04f60ab415788051cb6370c75b81451ba717fc7974dab8eb219620a2ce5b1c52061401a8247106e2034403808901f604046fb80d503620ffc0a28353113f04847a14805882a105c9b782af055a189c13c801d0036013c008827b1cee20143028041113e)) (q (ReplayFast.packedGroup 6 0x94e0a282370826105c12a825310561fcc33280a305a919f60c0835306b61d742bd45cf912624321d8c32f10de20aa18ec145080e0ba417593468307060c72d4259825e05720eec185163106d612d85cb0659060e25d8e6e830354040c08e5b1cc6060c739834906860d1c70d8e571cb214c40da8e5103ba394c0a28413082e1044171841b18be31a45ca83d70e1e31ca0eece59036a3944101820b03ca395c0a284170822394c171841b0a9631a20c1c1811cb6060c72881b5a9f609620c1c1811cde0604a808e630d96060c6f38e5b0a5e077470e8e1b0826105419e80150236008c00e81b50dea1bcc01f814516563964732833f03be395c06a8e53050a03ec171831d1016052c0a482190d910c764318df484b3398425a8e6e836b14bc3658435028a08dc47c88f3000e22dc28785110aba15f412c93291cc206d44334259828a08dc33285db0b9e11dc30e8e5e83bb39bc2f18e7d1ca25404731852f0d96051433581dd001a200470d83451cb21e3c37a88f9000e06d416341dd8bc639f4728866b0baa1774a808e630a5e1b2c12c8e1b068a39643c781dd0cf909662f195011cc614bc365831d11fe096437a431d8d960ec212cc5e31cfa394419d85e92a02398c1208145049a105c3c78e591cca0cfc0ef8e571ca60a14171831d04b2010c6d782b3030a2c5a18ece7d1ca219ac36580a3058e0ec44274259828a39f472882e3050a00fc29786cb005a013c06a83b101f6210443282592a0e0c7233ec435028a08dc47888ff10521a1437786170d521cdc32c8e6a876314c40eec8bd0a2215f425a93291cc106d61718e528307060472d85fd1cdd06060c086051ba50606a8081450826105433e81dd076201040c181811c06378c0908531036a385c36d8343067a37cc00a801d04fe091c41b880d0292061404c8da4836b0ec40ee867d030606046f195011c0614c40908d890082104c20a84110d9606d4123951b106e20d440688f30292052c37986f5043253fa0dac14504fa37ba0c0d501028a23640c08f69036a227c13e8ec6913f14c40908d9f0082091ca8d8837101a05240a5818503621b1c6ec41b5aa023da429881210082051420984151f1a1b6c1a1833d1df2005400e827f048e20dc4068149030a02646ec4181828a060439b8e27113e09f40da83431d9d227ea8087ff113e01042098415048e20dc4068149029606c415c86c7067a1b6c6f081850eca3bfa713c0412a02104c20a85351c4e091c41b8835101a23cc37986c5067a046c97e82b89c4f01040a2823704fa09fc78288f69b9b01040da82468fff14c43ac8f70830354040c0852d0a6214d47b88f630c0e1b6c388879b1eda12d4a878f4c830306046e686e70ffe37ae1ff835c8fff05141268413082a1ffa6e6c1b5008205141268413082a227c1238837101a052c0d887ff85720cf42ee85d52a061b1e0218dea8573005401180d4836b0ae40a24181882a10440c083a9068609ec1588de10082091c41b889d091211220c0c37f0082540419381450826101c20a8e270b961b1436586c7067a366c08d833f1e0e3a7413d82b1048e3afc6e6882f106e015441d880d04be09740a4814b02ca0da41748181036a1ffa713c41508220ea41bf80412a0209ec1239525106a23cc7b68929067e3c1a46cc0412a02390471b88d91c4a0d0c726852f0d960cfc71387651d3a09ec123883511e624a47234e9d882a10441d448d986fe23641ae814504fe01041238835110a104c20a86db067a005401187591c4e388420d860701aa080c10581b103ca0f7c2a587850e212366a808347028a09fc71b80411c9a14bc3658247105e20d44198007107623cc43086f30dea38840a2827f028a0b5c70f8e4705c619ac340831f058e0e14173c00904b1060e1d8804103ba54040a280fb1dde09fc0c18e371bc60b9c726852f0d96091c41a88331c4223cc43086f511b20b5c70f8e4705c637d6340832091b30dfc1ae42e7828a09fc07d8041068e091c713883310c2388446c8e1f29f638c425a8e4683070514777827f01f60ec402081dd0cfa54041238837106a20cc406880711e621846fa8f4303060b9c2988f711d7e0d1c7838f6d08363bc2173c145008203ec13f8247106e201c6fa883310c222741738448913f046c44f42e7828a09fc74e82e701f605142f186db1cfa3b3c75784ef05c60c82173c04306fe05141268413082a0cf400e809d056a54a43ac9501041e1f1c30382e70c4a3d1a173c7cb0f760b9a74ec37f028a093420a84111bb237843ac9518830754042098415082214d474e8dcd02421b2c97a81490de61bd40c194ff87160e4436483d719353a7629a8e9d0d8a1bcc39b95229d3b14d4373837f0826105419e8e9d023653fca8f8148aa47010c29a86e706fe54041208413082a104448b809306ba53fca8f81490236048419e85e9095e00b405b8f4caa3f14d40c1951ea9ff540497a94feaa3f0f44a8086c90de61b2ca7fc4bb1ed91b261938413082a10441c58391193606540e0881910f60ef48ec86c90de93d0e0a2804104fe091c41a88f3105e22dca808e03024214c47a18e170d96143c379855d0e6e15e27a1c34705bd3bbe1d881dd0cfa3d0c07d80412a020514a7f951f1dde548c29a8247105e20d441d88f32a4a373402a8f05067e3db47838929096a172c7a6825d29f6) (q (ReplayFast.packedGroup 6 0x47c0a2882f02320bb41b0825b06590bb62a58ef484b71b4c29e854b1ec508de0a28df11bc637cc08f836104fe091c4178119065a1b4c29e8e028157060c0da80af0a5a06040558df11bc60cac1e886050082051412d8e108157060c0da80af03020b5c1bf8605008210d42968145046e101c1a680ab1c46362c70f8e471c9a19ac36692fb11b220bc41a882d11e6186c30c86f50de61e1c3c588df120a1d12055c34d06fe14b4055952905ae0f443028041028a0bb475592fb106e2d0c40e42ed87a21814020814504b74bec366811f086a08dc4178837106a046440688f3119a1bd433f882d0c2e207447840ab8c0a01042968145046e364c77388d911ee02ac76d85391db906d6057852d030606040a28ed51c5206d41b0836506ce3bac12d82ed1e5e1e6c01e81811daa047c6fb82d71d364bec41b880d0296052410c883310c220d4479882f023219ac1e88d99028a08dc203841708221b3419786f507660ed43c58da503823adc18e89b5103209f4344831e85db180c3cd425b9e46152c1ad41b5828a4be408f803d0b8e3cd4121811f105e046419686d31e3e150c79140af830606040a2867d015e3b546fb8e2905ae00f408f8e9b05da096c9b481b48b8f180c3668247065a0ca608c882e84b74be40a241b5836a20bc12385c70b8a0cb441e825a836b20ec08c81b485db060c1768df703023b540a283611dd60ca4364879b869a3cd2364c14505ae3a6c11b85331e3e3c8c47b8f2f1d6e20bc335827d000e20ec43382c71e32002439d858704ba178c291861d0ac63c52194c1451bee0b5ca7142ed9bee1b240c08ed5028a37dc17683611dd60b5c74d811f07a208dc209841708223184634834d06523cd41ff840111ee2e64644882f043a04646d246c985ae3a6c9b4814485db0b5c74d8145082a105c9b48c56815f19f40c18181015e0bb46f1432b869a385a176c1811be21b2408f8d890c0a010421a83d1028a08dc20b841106560bb46f9834d1c2e1b3459682830c2e3a3c123882f106e20d408c882d101a23cc197814b0dea0b0c10c8da518d10bb60a282370826101c20a841708220d8413f8c9f18ae32a412383b305c60bb416083ff080220dc0078ba7198a016c10e86c5a84a1ff4444432b823e181402085310a6a380c7038e170db20cac1a68df2865705141b0827f048e20bc41d811910960cb419585cd0b96096c12f82c1009e017c6fd856308e6148c262857d0b0e127c6ff40af828a09343e587bb082e0b5c42780af1c463a5c29885351db63b74773834d1da239547728eb104fe3b8c35d8dbc815f213c4328863170214c429a80af1f023dcc7b186070db21d642008710815f14d4298811f10ca18140208435028a08dc0ef8dd9048e20bc08c86c51f1a3dc41ac95131bc201543f980af19663d82362c531028a093420a84170f360d346f382e30d8a3be415a836117d51b1629a8531023e05143038e550ffe3bcc38883610d8a0cb26f3cec71caa3afa6ecc14504fa09fc767834d1d652e060a28e3b05ce39345c0827d1c412e062978e370c0a01040a282471bb220bc2e4860f0c3a212c716856308e211dc262801d0a4a15f42c38e31015e127a173c605008205141a692fb1c4a391c710882f06c209fc33582e3000e20ec17382c690c70514141861710c638ec0ef8b811c4a37641a68e4c9bb318140208435028a08dc366852f048e38dc417882d0cca19c439d8e309703051430b82830c0a01041b08247105e20ec08c825f00160cb43668b8090c7051414186050082047c29a8247105e20ec5c081df1f020d340a286171dea0d84431825a9703051414186050082091c41781191076001c41c84351701374e10e94449703051430b863507a208dc3e587bb0d762e046e9834d1f1e3b3c33582e310560b14194825a9ba71f2c3dd86350d76051412684171dfa3acc6dec2b505c61ac45fd4b81828a093420a841106fe0d8415a832b04b6300c5c08c0b07660b8c10e87e12889219616b8145049a1f2c3dd84151c3e14c429a8ea11d463abc1a68e551d323aa47558e950d760ad41b0827f0d62302a427c2d70c0a01040a288651c3e542416b8e97023e181402083d1028a4bec755882f106e20d408c880d11e6052c75188f1109e3aba478c6cd065a0cbc37a86f306c20d9ca0f878b0e8a241c43f48658c0a01040a2886511e223647718dd31b7a0a0412388372a42051443288d91dc6374c6de82811c463b9c6c986050082105c23f8ed91d620b8c5fa835906fe0e94a8d85770ac63b6a6e9ceb1028a105c13e82e317ea0ac41ac48f18c0a01040a2950910ca23c41e88b2d1f1a047c43286050082051420b92fb106e20cc406889d10c23e3c767840106b20524224827d05c632245fa868105620c840418de09b4b0cb4197836107660704a208910965b18140208145046e23dc40ec6cd023e20bc41b883502322034479832d065e23340a486f50de60d841b383b304321f440e08745120e2072478c605008210d41e88145046e104c20384171b16393436692fb1c8e388441a88390cd60b8c479882b18c20ffc37a861b0c320ecc1da8b990f16237ca8248d98c0a5432420c1271081227e302804125f521961a6884f028a105420b8edd1dea0d8462b886385c63b02427c1df0f3616c2420c6d30a21200697688e28d932cb412ac4b51c21) (ReplayFast.packedGroup 6 0x112c29680e1037208d43658047087623dc487882f106e20d445b880d11e6144428792f50dea1bcc2db8167036e06cc3e8876b0e2e1e4c48c891b118a221c2b08585014e003c02c81fb0a923742164c05f04b903862258047009a038212bcd8d117d05b6313861a824b112c0268047024903162258047009a0314092c12101c315247da40c58896160407086cb0a5a011c026802f002203147d18fb3046a180c05394290bb6199421d88b7105a1fcc287855d08c2127a062c5810896011c062816d0cda0cac3368603008e03140b686650d9614b4017843b117e20ac287812508c23a1447b41258022176c2ae8477008e04920b6c2351f95031602380c5046a172a062c5fb0cca1b2c21d816d018a20b20b6c047105e23dc2e540c5805e03842ed86cb0a5a011c008843b116e143c2ae8477018a1fcc23081258a924062062c0a71f8a03142bf40e18cda05b4193802f009a011c296867b0cca1b2c21d82350c06038497d8121024a20bc41a8dad1b523edc7d28007105a23cc494934b05921bd4379868f0eda1f4438a88e510fa0ef20b6c047009a19b4070812702423ea2070c52d0c06004401780470d9619ec97d883511e61bcc37a87d1046a199421d882f105a22dc2ed85110a1e16dc2ae876b08ee19bc07085491fb5038638f8235014a4d2c3f9840f0d1e05b4070825708c21fec3d8466f9fba407405284610fe519b602385cb8a923f1a2c0c04708961524816457fa5de4bfa24fc4771f61112e029844c880f1dd42ca41b983724bbc97d42ed8bb609d2045c67b095501e62f98ded2862091a029c04b008e0134017801500260044305844b0c120bb4029853300f240cc25f8fa080f300440098015005e014c299849f024217c42e88079211a414c844829b048e20bc41b88310fea22dc40387f71cee41cc23b855d0116144c2be85a70b52032620282de811717c414d824710621fdc2e5840680f300440098015005e014c2998079097e453203cc0110026005401780530a66127c2f8829b048e20dc4038809091a040c048808b0012050c03c80c88a0f0b7416f83e905a90fbe16a83ef05bd127e84584bf2565014e02990ed097e410a18ec57b07be05a63f587cc80a7014c7db84bf1f25014e2ea85d30be2174418e8053097e05a224cc1a30b390f7e2bd87290ae505a6878909921c21b2c14d8329095612a441788370afa13143fa88b7100e19f486f84770aba144c24681030016022a029c43b0922029c25c90f121321b2c11a8329105e22dc02985c90cda19bc33890a902d2430409387f300ae437c23b855d0932144a0b4d0f121320ca441887f7106a23cc417883b21d20a6c11a86cb1c92391421d8503064e0f7c02a86190fe60d7c0b4833d07820f141e1835d0b3a0dfc24f873d0e7251ba24fc6f10f0a169a1efd0f105360f7c246864487bf42843a090cd06da0cf4165827880a70ca441a888511e620dc404882f109643a411a86cb1c923914053843b105a184c308861521be11d4262849f0afa141c2c0857f0fe6014c02885a70b521e140d8868921a20f7c37880c9044e1f749a3432985363a3218ec5f1208a40d43cd88310fee0a6c24686af140e1922176c5d30be217440178013002210ec176831d06521b248229035208e08d4365879b105e20d43fa88b711e624a481c87ff207e19a44168615207a11dc2ae850b0afa1a2482047ff895612a42be84c50a1619f42ae847720791e6e14d82488d93174c2f885d1087612fc87890990d9608d414d86c921be4c2430a87f5105a19f424a84c509524382364c4770aba0a6c3658249105e20d445b88f30a1615f487485a70f0a1bd2344c5a7080616a2194c5d30be23edc7d18fb91f261b2c97f882f106a22dc47986f312521d047d68fab067e3ea4420857d095612e47d9431d863a17c4194467d8c2a121402b84668c370db413b46198c2e51f2194c6cb02420ca445b88f9140e1bca18ec1210be217440178011063a414c7d0829b0c3241743698247105e20c445b87f70a1e157423b857720e61cdc30a84850c89186609090530536393c8338543867e0b7a203c48d0d5e190a18ec1210be200bc21d84bf229a40cc14d8407244e453411a9033063a091a203c29b024200bc3698247105e22dc194c3290a1d0ed6a0f83b38fae521c20f4367874a15ea18ec837101a0524742807d18560b7c19f82bc85db17c4176831d2566452c845903125fe3a04090802f25fe20dc4068149029606140dc925524ce15cc2ae850f0da60cfc912431d805e17c418e4365846a22fc195c83911ed0c7618e86cb02420ca428788bf116e203c47c92f50dea06c43c285b122890ca62ae8572863b1b2c090823511ee20bc41a88b711e6143c18e86f285db43b4877909720861b2c97f883511e61bcc176831d8e6e371a176c6cb25fe20bc41a88b711e6142c37a857d0f0a169c87342e78f7a1ed412dc70d0f3d094e39a9274846f049c197832925f506d612e832110c220fa057c27d048d02ae0c18181015e06d4055835b046e152c78442378082181497d8837101a20bc41c831d046e152c71d42378e1e046421a852d082e104408f814b0a9614f47b186d3065e0cb41d683d707a63a8c1298c72815706d40578183030202ac1ac8605008208dc16b825b1c460b9c70f425b85da096c18ec54b1db90bb63028dcc84b7))))) (q (q (q (ReplayFast.packedGroup 6 0x5e41be54258b3a14e42d8541f87ea50da2c0d44d0b0150660b28815120e06341508f2ca7d301dc15b53d584c20ad29d6c33d06b14e8623d9132a717205c4858f2ca6f70cc41ad4f59834a3d641e54cd187220e0c6685305a60a06329b4c3d91e8d4d8e1c28f2ca6c309841cc82b4a6af0cc40925013a2660a4c809492782ca0da231cc639124d4d2e1d08f42a693341c9a1c4e31a214cfe38c838b0e894c9609a8214a61303b4984530d8e3205949745309816602dc7078fb309a14bfe17092fd8642217c4188244a5f3526c2bd52ef8a7e15ba976c54910d214ec873812125454b9e01a8329090a015c9875275831a4b943a1526d91d220ec164526782f20dea493c7d9124d49860208246a4ab007404c502fa05e4a2c23f9298a29753f441942c98c3a0b220f6c3a31e85071610e83d91221070e0e181ed038944ee2da88631bc5096e3df87b704b543b60f881bea1c311d407982fea1bf40c403986a51c6143462ce85aaa18315742bc50a98af615e429c856ea13304d41ac50979a1232dc1c18b5ea1170694965429f853e41ce14290fca0cf1f748245053964a308c1c18c0a9f770a741428fbaa093088c9ea50458a92113a821c047013140fe032856ea07b3bbc89a9039897a414281acd091e8e3522791cf23228d40c60398274a03f3eec1448fc8a0373424805cd1309c2349a6c6cd8d185d3f7638c92e71cf93dde3ee82231eed3f1668c8f471ad53ee65aa8f4716e93ed680f903108fa405a7d9c0710ad611da7d8c6b70d6a43b27d6c3470c193eae38c8165268d3ea6033806506f93e9635a86b722913e8e2a494149f4301cc23a4f9390e632c27c6c23304293b960098ee49e77015c79d4f8b868a4bda7bbd4a5299a107a7b9c7b70f8a1c1c32a87669edb0424a6b4f6980663f02344c41f0d1222327acc13104293d36242848b24dd3d1e9ce932511293d0e11884309e5b1c643a24f23a26212d489d4f1f80d24dc278ac1a107953c1607582fe9dff1d943304efd85fa1a9a779c0eb1de308b408b4eef897612fc8244ee580360262771c22d03c13b6603484749da31b3408f832e9d53047c6ec4e9d8626190a0e7c23d039d08de369823690a310e44284e99a996515a74bd36529553a3e3df948e9d1b00ec03c41b9807606e2070c5f301c13a2e01e8e8e9d0b1f54a384e7d8442523273bc03d048d37462fb8dd09ce70c6c9ab44938336124a2e1c5b50b8539be3ed89269ccb1fbc2184e2982ea38a24b8c73512e1186614786189cc70f5c8ec48678472219a47bc23511ed22563f188949cc303b49a14e5f83fa082408a4e558902121c8954e51802e00649c6467d8a6619f2727d32f05220a7c7e44e4d8cd60b1a725c5870955391e31086230f9933ee1178cfa86d31c641b44e45816a02c41814e418346166271fc7c50f7e1b949c64e3b8bbe175c32c4e3780e211ca71ac01d02e65322718c62908e938b627684f109de2be2714c26706f5389e14e82a32971389668884e51a0d386e70e8e251c3612048094e259c4a38762448e1c9c4b386c8054e2388f6121c94d4e1f823e373212ec61704b93876246848324d9386e243847b2035385e0a2828304fe3be2044d30d011138460a2828104fa36e2707c5c101da0852703c2230315157e2af93ad28c925c629e927492df25bc4b885ee9c070874113822314a937ee92d84b524c137de2da85b91aed37d633d80c10b4612aa6f9c69d0bdd37c605f858d095537b62de94629bcf08bc2164de3843e07026f0c21d284d37761c2838316ed19f601e867c9bb31b341964dd188fa4eba6e6c03d25de091a461c8c31209371e3ed94a69b7b08d447b934910cd36a626e8c349b4b228441b463d8c7a1bca6d1c5330de5363662384e1186d2d0601f8449112e046408f832d294a2d026c5d4dd048d32ce01e814899131c242b94c6180824d8262bc23905c6219a5ccc8ed0c8926d62fc82951bb91a2e025868a92f715342d448e7847217cca7248639042239a404c05512f51ec63d884ad27851ec643189b50a9a2022263c4c70f612e061eb832e9687185c02a828f04b92cb611587e326c6108a4dace350972392a48cc5490b51218e4318e3e91e320440c648d9a8b6062244dc04505562196033809c90c73d544048551096e3c9a427ce8b08f23d02337c66f101216fc3848578909716f42e0933a8f63017c30e84668cdf1ec4796866f1f1519f6365867d25e91ec63d88e0f097e3e2a3d8cf770a921ec241fc4a50ba6536a41ec5bf0a9215ca40ec52d101316fc2b947ff844a1fee3ed93bf27161d123fcc6cd0de91f061c992ea8f631f043dc85bd0b4e16a43cdc1df0f3d1e562df85c10b091cf63fc889a8e73152422647158a76114a256c5bd0b82030433d84ac8d1f153c34746c98a961e7a347c5bd0b82129c25280130ba64b5a337c66f096a3d62071c4f316cd037e06f80e30fe51a2648387448b9716fc2de85ca8cfb4e8437a467184d217ba087d3b9021d19be2de85c12676383c2608f8a8cdb50643c8461b85c609722e5c443267d161603484728b031f543ca45618ac212143a2457f8f0206b41e6449f8e864e2c9df432b847a0ad20dbc07327d104961f6937a81c30a846d140c5889619b406285810896049407086cb0a5a011c00992ff105e22dc288857d0956152425c902081c300bc09285810c06) (ReplayFast.packedGroup 6 0xdf4200834b07d215e42bd94dd19322f1467a8a4f12c933d689d816519e944ee83389fc978b14b4a908207031e01dc13d87cb0f921a1c3e292cb023604cc0d3856f0c523b646f985f119ea2f147dc8fa529e23ec25e2c165178933d666f84ef2add2f168338bc50fa2564466f8d27178233d42068719227556467d28fb11b9a086499984ef2ab1326664c957cab1f090409a92ca931f124c04a80cb2a4242643e5810b0f92043410a898f06560ad49689580931f1f2c249810b0f92043410a815f019654847ac83d101a2025403b837f0af24b4c200898f2b1e27f64f789fd09f227e2ac7d067149f3d1c4b9498f931e293a7acc2db1eb208fc965558d8fba107aa90c43f2a414266249810b021a032c3e587c92a060ac471d95730bb24b2c094958d21320852ac6c1730af13d663e587bf0f920b6c7ac9574ab172efc66d83d71a55562629e8598979b354c5e693691a152ebe1ea8baeab070c44649459b8b36167266fccaf19a62eac9b48cca9933556cabc955b173e1f7c64c958319bd548622095212b0f03b4268557daafa34b2ac2c7db0fba349a344c7dd0d112c1e1888223043a2c1a2cdc59b0a3616c2074c0e900e9560e0ca9332931f556c5008c99131d4c463df82d7079655d2668c03526212cfe59f838516a9216e668885aa61f00d49878242ab0301bcaa6557f8f7e0b6ca569574aafb556c5cf93691b0932661889369193155e61159578aaf7349c7bb8ccaaaf3087c1128b0aaaaf555cab7838b0706342aabbce29296155d633a82d4aac7558c5df46a78f7e1edc20086a705b6096c3cf823f2a061bf4a2280211be555ce3039502aae318a423846a788021a9c33a82daaadf329462ac31118a955b66978bc107ae33725cfcb9f1785555e5a68311165d4c8610e822316260c4458344938f8a15e42bd811301964c8434e80ed09265494268856f0a2a12aa249d3210d3a044c06580cf01a215ec2bc84930f7e10fc264846d0ac6512c2ce94452a064edc30385d9005a55b420081532aad55b63df87b705b61e7c16a85ad079604b42ad5445856e0af41cc954ca643044c067857b0af2124c3e295211a4a1a9c15b82bd0bb6174c2f386752a4a0dfc9dc82db288a0f44ab5856f0a324dfc99092bb206955ae0398e30aacf2dd45a98311166128665ae83911a9527de20086fd2145124e3db934b0226034406186bd0ca6559ca92849293d328a426c8a1889271a6434387c50af215ecab4856f047e08f4120851505b60acc1be83d106fe0fa44fb8f470812291c50f89d9147627a43ee8719092527de4fc89831402371c4fb5569a95615e2a92c1ff2a4952ae3e2856f2956110c9c6556782261af432986990d2a032c34b843f1c6211c4039801f0bde15ec15994dd06720cfca8e43ef87de0b72ab2cb5304322efa80dc23f05b91a9e3538d252035556668395591a914d265e58b9786222e5a80dc62b056d31ee80d84f326912f9663d83111a9d2e7e5cf831117c9558eab18bde9a4b1f2c3df87c90f6e391ca8185d30d4d2f166958bc51b8e3492ab1c311173533de0cb819519ed558651084d9142514763df87c50bd21b9428e802caa43177ca90554d8f961efc3e487b72a99557e33984a8aabb4a4c23f9284aab735fc6948311192155661888c76aaaf16b42ad55558f7e1edc851854b0f45554e3e587c92aa302cc0588214951f13d426d8a8eaa9f01b423a554da6fa09e2a25c1fd2895049619881252a97081c1bc52efa5de15e2aa4c33929b9523ea478d1109b2341aaa3c6970d32044c76c87c5271a38d4a55937f03fe0452aa2c02302b9550ea4789faaa831f449df553f87223d1a9f4c63527d154f61c89368aa1b050c3ea950caa4707fca91456187221582966d2cd298d54ee1d0842aaa73065c95353b5a76a0df2a55d4ab0add54de1c58391195d54d604e8043022954ce1f58f1586723c52a98c3390dc954be3e28e2925ee05e471894cd0add54b6310865caa574e34a84c01f08e953f60508f2c8edf08f415945cf843a0f6448885cf29f915860b3871704461f741ec89112092223446289070ac1124e2dd84930ede5422876c21921da107aa94c14304460f6448890ed911a224440a881f21d9549e1bc837702ea09d2a92c20d022d548e1068114aa431794353551fa7624efaa8dc76d1d0954660d083eb06620f2aa87c23d04820ddaa86c219277e23544698815103643b6876818aaa13232c472550788ea094aa82ce6307ae0654a3b55038c42196229bc6e70a6d37ce3508df2a9ff0ce41e554fd8fa21bb43a154e5a5ca381aa71c1a1024953763df87c50a2e1bfc37254d780920572a66c24108861b8c2f75451873a514447ec26111f9532619a8378a973010c04e53b3844a050c9d99388a957145c2bd4e4f847e08f478247458e2e1d1214ece4f053a4cba428c85105f134e627684db1a71526e2ce82070add31d626d8c74a7f34fe40df4bf397e613645f84b5b89b613b45ad548f89b613b4682548d849a0ad2a3ec76d077551c626d84ed1851515e2bc94570af551be14a827d1fad518e1ec9066a8b714ec2b74e239c464a342409270a8af145412953b5a7de4ed22c0c2250b01513642f8830a1fb0a84143829321f9511670d8fa1056d070e0a181c29ee70e947b954378b464faa53cca7d09b629e2a18c37f057950a619892f6a84f)) (q (ReplayFast.packedGroup 6 0x511403b951f20ed263e4c7802ca6431f2c3e49581275609e284cc1f10f6e3ee422a8699290527de3df89f712ae4e32845c31114dd3f7656584d9159904e609c85289c4b400423f92389a0b389468384e91a09389627d8e248c7318e465740258f6e00947dcc3f32a753a4e84582da9ca30fa49d64e3b978236161898b9493130c4c4c493fb18bd314e110831b061e0e4464b8b9d18ca0f646f094412b192aee3df87c507d22ae6198954b07952ac6697831318e5289e38c83850d1126e60ca94be93130c4c51349578802096a4a0c043013100964ab802503e215e44a086210ca61a5434c952e92af00940f8895703e2250657a894112cf13ec58349578af21884329869912ae0acc77280431db20264010801f1b09255e34c823d2ad65604ab4494183e238b463549059562241455c493392663a4c1c8838b156124ce56b8a6907062aea31cc31318a500961d08933004a18e434a86530c421efc64585e912ae0c3c4a089fa92af17a44a089c6926718e434a8699004a194c31081f10f7e38ec64540258c721a64329837f0c4207c42bd857912ce0e6419f840112665374012843f2a5500962bc8941004a25d44b9938c804b44ec7288025271a009c4c489f0804b00944c48a10928325049c684fb13e1250627d89ef061e26e2499c69906fe0cfc20094dd128224cc692938c9283253c4a8938c9267255c499936912812b6e56b8f4715f5259e31c85790af61a64329837f03e2555416d80b51fba110c21f801904a63ee456d89f11312259c187895e931313ec041898893e326ec18789f095b72b6c89d4fdd8d2a53bc11f86532a924e327dcc69529de02d411f86990ca655a4103931106724e3471dc9511a4b252427089448d4f1f743ec8ad48c730ab415886211a4a38ec32c85d90d4e18e2638c30f18b524161888a9a8d4f0334069869d07fe0b6ca7781a12afe00b42bc80f525a601d623680748c730e8431a82b12ae618e458381f108aa0dfc1cc86a710062414189830f1a5e31c46574639874207c431c880299170ffc64582da9e2b13cc5544d2d955a0c445804c8b847e53bc78a85ee98e339f43e8938a960f42647dc4a278d0231ca482c1f108aa1a9c4828c6f18f2316c5ce8c970fba020c0b28a26920b0c6c3ec8c671fba314a31cc1f118d611541bf83990d4e2c1c31c8ad5157229fc580932118e118e618887d914ea2ac456c821902ca18e479682e31216241440b887110f6062c493941d027a0c9c9c48abe960f2a7c5548a6f15362ab45838c718e320f643444c6b959631c456f4ad198d62b445524af599162bd2635cc6b06260c3c6904c8b9a5a0c6ca4d4c6b98d60c6c6454af5a6c62be2568cad106222bd2a31cb53061e2cc289dcc91061e34a2696cd27061e323a638c3111541115689d84551a5a0c3c64a445588aa31c289dd13b15fd200ea31880314be0c4452c549b862631b2a31cb5514ce0c3c599538987d20d6a9b1caa706222b4a89dc45515ad426618d831318cd422e05a80d4a093005c01280d4a06b31dc1878adc9cdf1adc7374db1802236c27dccc79061e34220f8c1f11eb3034467a4e3587fe053c0f04ca7aac2136c2768a0a96b71efc3e2949a944f0f64824449396b62d7426c8b6483e307c424986990d2a1a5c5134b0988fa2ad2513c9e90af20e64a9749e98ca61af22f6cb0b070a2c22249c49303e217b44f4897312ea1af40498699012a1f14329938d0af238d4a04954693d307c42f6869916b5275620082de8f131e2446f498993aa26244c58d8493ab1a644ea94ab1b0a057c4fd9463149927564fc8a4b07b227522f6c7b7269607c434c89e90bda0e2c1c88cad194a138465345ed892607c44f485ed144d34de3e88d2a94130f4416f45ed81261a6471880770d7a18d43298a09291e15e42f694ab0af6057c3ee822320ce06341e888172aaa242c9b1898107b22782504c6bd0ca61a64085810d0196024c718809500ee3d641e88d370af2361450484db142134de34c85791b0a523c4ead06702ca276427089d493d3124c0f889e9144f1af480d80930d3238c432995232ad127a604986991c62025406586bd0ca627a45138d4b09b634da513c6990af2361451384e1148d361696994aa99ff16942bd4cf78dfa0cd41aa498f8f961f24098932483e31edc9a5898f03e233d61ff82de835306a48454cdfa90a222264cc7e1083d2f361bc82ab06f9293e05e957491073cf43d141f1931e0b7416f82bf07a210041f48a4f179a07c4ac281f70722559c5898b4b16fa06543b683bf11064e220fbcd2709da34220f8c493131e0b7c20083d1179a40d452782dd07d255d407380770f8a3ee408a8217193207dc0f881f902ca337c1cc84ed1a4e33e46c0958d0eda339ea2a88889933419c2768d26979b13bc5e2c4f32ab12e7e0bc8578949f263c16f83e908020f4416e82bf2ab62e7cabc8a4f178a34b467f8d85083a52d25e2c4932ab61f7c4c782dd057e0b7c1e8840107d2293c1bf9579173e55d405e80e729f2024c3df811503fe2f345e28579064e501c67b93bf11a221ec1dc84ef19cd2f361bf84930f8a0abc1bd84f92aad293eaad957d09f22f324c7c7b72696124ca9080cb012642644c782072b1e293c5e2c7c506f2553415a4a4f8926032ca90898f2b1e081c086810b1eb20f4484c80d1018601dc3e2837f0556) (q (ReplayFast.packedGroup 6 0x48c212cc0490a8a09627f6d3671fda504c7de5367a8aa4d9c879545585360a048ad510b9fda0a647de4f3ba2163cec8845445935214cc29a91dea8270a6c1418fcca7f31b2c37a53e9a25e424c2999136a75b4fa49d68fe2a7d34eb423d8fe4a75b120c24491daa7571acc3cf53899a4e0c3463649b7988e0c445fc499993324e244ff830d136d4e2618b8309139126664d2899306222662359c70f0d654dce9b98487091a3f8a9b9cfed0912478a9b1d3631fda3f9423e8fe2a6c752f4242848b23b54d1e5f88c19062230ba9a1c4af2219096e3df87b70f3e096c37e938c9c530f4c7145319a59a28442798a14a59b13b42778a42a54f0ea419f9426a3e31a7499495869a6b136c69a51dda3ba401c2439002a3bb1234244925c931f09044c7513b807e14d49a046f180ae01548aa46e38d961bc209cc6e30271438e01e8faea16717fc12350998bfa4d12805d1c1238611fc7ef4f15a3ca47c423f8fee9ca31c343064e3b896212ec8ee4d37976e478c23d91ee959b2b3469b4ba587062e925e9c4ef09b22f4a714c1951ba537762bd945b0af12ac62438481245917b62f68ab09a6f55e4ab245ed872217b2681c4f31a9d33f695d8d48967b2f246f08ce294e7377453983911679339e871852f21ad328e65183831695337e80584f9268533363f084229917047c2e34be9a63242ca5dbc481090e476a5d6cccb07062dd2588c12d02b907de0fb8b0389de13cc683496187220e144b04afb8e0a1d9a574c7ab077d19c61cc950f02f2499ca64867095cf0b3406582dc959b55e4111821d16212b1e56383d507b22eca563ccfd07a62f8a28cc57b0a3215e23c9c76d032a1e4a55bc2cb07e20b6a3c9d3f90f252ac65d6838316292a0619e835a94f30b2c1f482da94e73774666459b834e166a531ca6307aa0f645db4a6397d20f4c6814a4f9ca20d724c4cc5315b124ce3e587c90cea0b5452780b904292416645831b1561097e2cf879c82c3087c989941c804b262401289d50f6e3ee40b041f180be097a0b0c1611266518c0b0893303e2241434c9099150234dc0128ad10d0e1f141108a6319b62efc688840b07ae06543b685bb1f563c541cc94552599298e110909908120e441878b9b18c631fc1ec81950eda16ec4888891111207ec0b28c5907325152499c4f502c107c6695830f1925058654089050d3207c434387c5158e05845698a65154e2bf453e8ac315ca380c1c88a73156e06543b685bb01ca24441cc8ce682c32b1c54089050d3207c43e287db2af2058452f8a5514b229745358a6314e603943b681950b6a24cc9b441618fb61aa413d8ae718a629e453a8a9f064a2b3455f9541081e217407281950eda2344953811926e621ec89d81611bb2398a53cc39126d229e256dd4f905b92a060f88afb09ea2a02563c02515a12a060f88afb120a1a6401287c515562ba40728ad1158e2c0c3b68a81032a2b5c3f183d92af216d456d8933a77e0dfc499945511a12b461f482de937315342bd4905920a26260128cf4920b1edc7dc802513aa07c44018989120a07c422a802507322aec66f8c8b1c5255b471d8cdd03e2115411087d118de2b44440881f137138a61cc8abb04420e441878b9d18ca0f64488888910f64d8a66fc31b156238ec18d831307322aec62f802526c6220440f819507ae52fa4c4c02513aa07c4401890512ce07c469684550d4e0e6455d8c5313122b5453f8aa9158a0e44488948715a126260f883991576314c69684550d4e38a49a38cdf07222a7c568887b122626229a3d08b14e92b460ca876d08161a1c3e28e63283a0c9c17292f706f22b440af85b90e2e4d1a66fc1f1004a0e6455d8d2d05ba07c462984550d4e0afc66f5363a7e65072714d2c5157d314e5398a7507ae2afa482c7b71f7224124c4c681298d241671481f108aa200c31c890507a20fa420089891916314c71d8cdd18de065489d92cd903252fa629c30f173a031c629498984420c6c3ec8e3b1562031c4c4513b90e221eca5282e32839337e3408cdf14ea2afc796d2cd2839337e1888911258a337c5374e2983e224141e8840112ce0fa44018d2d08aa1a9c31c80250d1229d455f82dd02ca0e2c15f867505aa507400d887f2a9a2054483818d27d23cb2344c71907161a2431a8165071638a2482c02505bd18e631c8904956f34dc5698ae515fa2adc56182230b761c641ea94cf111256323c4c951138e0c3c4fd40258f12009435e4d378fba34da84cc0db01b231fa78accad061e316257dd13b15f533ee02180d494e70f541ec8a7298e31adc35a92b28f1331c40f887890f6e33ec57a4e299eee504c8334d2d8446086453a4c8b95620c3c64b4c7183e200946d886c728892bae1f483cc95cf136c57547898f121a640f88e7a85f30afc17c49679a5a2b623c4c7890f6e3ee23c4c4f5004a1e240f892b915ce034c066832b0f8a55dc4b34ae78f1207c44019099004a08cc3e289671c520cac95c94450572010c016955302be4e2c3ed839126c5259e15e82b500ce55323c4c967073231c41bf81f11006426495c8687120a103438c8f1527160c443c484db15ce1a7435087bf12ae322a3c4c2250fb616d46969541093e23443c48f4698e3259c9c446398c720c6c638538987324e229c5c4f315a94e260f8802521320dfc40187db120a05949b1c2251b62) (ReplayFast.packedGroup 6 0x19f2458c6091d9a1af435b867d8b6a352232dc01d02b9155e1ed86090aae383430484bf1f11155e1ed86091cda3e242e98e190aae06c42588f751eae1cec0ed81df1ed6390c788878f0cf9155e1ed804b0c1239b47c48e190b7616d476486b50cb6035407d8501116a20e447b8e431eea155ca0a465b816e12c47ab43db8ba638642dd85b51e064e0cae28f31097e12c46fc8f1b0e763c8432d88bf117222dc4078839116223e472e83db1d721402ae1cb2b2b6e035429995c287b703ec2e985f1016e1cec7908b2b01aa00bc02183db048e02046e255c5a7063c92ae1c0491c5536966d28462ab8322dcadb55bf8a6a14e4add53839c323c0c9c155bb8b6e34ea9c1c4bb2b7515162a29382ab7b047c1b08dd8ab7717c473880412b764e9629793a4ab7712f425795baa74b11249d295b6ab77174cadccf7d1c263d7439d8f6eab6f16dc2dc86cb0a1518f631e8248ab5f04347074f3780864ca426580b70b1a085408680d49e073cdc79884bf096237e479295af1e352cae0ed81df1c562cac78155af8ba61cec790865b117e20e472e85f1269b23dc71595af269a37121edc02f009238ac29983da8cb71b2c2db85b90a26142c08d81210a5a196c71555af808615340ed815d255609ec12255ad86ca56ba7c8c0b700593e0e05a802c9d731ad475c4f37891211ec2ec85d70ba6174425e84bb095e384c6d08f491bbe3d7499684cb008601a47d99329016e00b46f6810d0131386670c95ad1e6d38667c884bf1c323e8c7c155b5816202dc45444638b7616e423155b3853239daad8c52d089d56be2db85b902421432097c12f005956b625d8f90865b1b4c19655ab8fd210aa057c605015d1a163c785fb0d0956a637b87011be5569e20a872b0f991f0611080810f81022e060808aab4301ccad055a58ca2192c2f755a38e521d9a95bd2b704f156863188474a97f176c2e9865ea8bb0654a0e945d297d538630194e0a8ef0654a3b941ca5d7088404092eaab3f4dc4312954f00e64b7aacec62704ed566e36b86d50f995666156938eab2f4ca43bf867b079956560a7815501dd564ea4383baab1b1fac98553cb9af20f54679472781ca4f2a392c7270e4a17ba703c7ed07464d725d4c20d09a923160b387170fba108c4468815118a241c7038ba90a661d0aa22c7ed1e8515b61d1842a8123195c15e40718ada01c423b408f812200040474bfbab1a2fec54a830f184541be837944505320a34879557f8c5a1f32921ce470cb131aeabf8660960f2c1c6354e259c4a490aac8c47f23cd5636ac6831b06222a12ac6cbef06262a2aab8c1b7060a1a94ab8558ba99600b40778067060945ae13e829122d5561611e8306a98b17a42f594c50059560636c8522aaff0acc3138658aa131784a84557d8bba553aab9d1e1240e14d485a40638136018c03484d4a0df472c83791049dc747f48f18531216d38d6100820901a23b8c71a815526fd55be026844eaad716943d255698f7e1ecc35d556789e62bdaab2c7052ac310043d2551d80365472aadc64d0ca64cc20a6c6050a62051e09094f0800b05340028146aaaf189432e5555855a3bfaaa9cb7f171e0c445c252138242047c909554b8c4236aa5c1c3d5170541ae21f906aaa9330445c383d3183152b606094f9295a00b2aa3cb85184e0f5c607553b87aa2f9a563cac72b15407e3ef87d51a5d26de80f89b6aa6714d444f552f9a9a341c1ec8bc895632ac491a847b247d19f6301867c965717ec5954efd8cea3bf2a2dc60528b509660ed82589a5b088469654c98e5e5322493c38b124d54ae3bd9532a86f1dd4a1b52678e6a499a818c63120610ec611d83b0893f1f4424f503f80d240faa22d15b04fe444a9f4cd09165a352286fc62b21bd3e567ca837b0086548a837c28322a141ae31485eea0cb41bc25d84bf096241aa82fd065097612fc82f5065a46e12f48325347896248ba955c015003a027293fc047208941ee1548845111928fe51c8a3f0a0a28c2837d06f096612f493c506fa0de12bc83d51ed985e13cc616401f802e007c04e50e580d238c25f4d34717d231e41848d0897d30c3418b8c6694072fa4501509589de311a5f4cbe9090e4254872518989de35aa877c47b090e497a5e9c4ef09da13646ae4bc7a40612048f648ff97a62f1a450c8a111fd4396955853121dd42562978535212a0a0c8724be994064fa45f4828324fe4a3284ac52f0a6a42525f4d093213a0a0c86c49a9a88a2fa44d44da99b1a13cc6d450fd86120c5c6424b77871e2dda5e3cbc709ba2f2a147d0fd051e0a6c1409188a75710043df87b7275554863158272a7130b2c575501fa7120c2418b8c8e9fdb407c7f6551f983230c41c88b1e936f26dc61054dd964a2c741888b16a97b300c5f58311181552d619883c8a95714ec96b4efd8c563bf2a37c34306f950467f7829b22294a6e245847f253543f67ea8fc7050640a2147d145051e43ea867c23f05b5407e87e946f203d2fd65fa8c1d062230ea44fc89f0c0a0104a0850c7a18a433c29790c6a9370a5c7e64b1186ba2c441aa548386ba0db41ad54638a5e4d02906c6032419408e25784bb2045516e2fe85f7229144fe25784bb227d51562fc85ff0c0a4a2aa19c62b04e9504e906853521714d9e1419432a6474c8c301860523cd492e9b385350a62492a9b3d2390a66)))) (q (q (ReplayFast.packedGroup 6 0x38643dd86830e722e8c6cc8465006e361a341c5b30c4a18b46cf87cc87b7176c250847083a705042db85b90b6a35ca0a0c05302820f6c0e993290956004c96a86828dd3350c2b3c4ef1af5074e1ed814103a6159c2d5c0bf0955074e1ed844100a638642dd85b70b6616d40ff8201040628ec6ad86ef0f3613542b4846b0dd235a429a852f1c72074c2d546e98b6a0f6c2db82010b76356c0ff86ef0f3613546a1848908d615a40a084410072014c2b886e916e635f432f880f071619c4664480f8f5e07bc0fc87a925d116ae2d587610af51e6e3e284c90add1bbe1ed85bb0b6e16d46ad82010ac614e426a86991af616a427b822d2acd159e1ed8141094a1bbc2b1856704221f2c26a45678dde159c0a085b3042a02ec72546ef87b6050470c85b70b661bbc2a69329094a1e6c29784bd1a76362423d8dfd0ad6132c10a46ef9c320f6c0a09329095602ec3cd84bd0c0216cc6f28d89007e08549d2856b08f637f2374c039097a4ca4706463d8912376a232c6011b36361c24493a487b70f6c377854d08ca12ec7244465888205041ed8e190dd21bbc2a68571101e11942d08601088a16342c5803f274a12ec25e847b091218f47308dfd0d8e372231ec0ab0ad615a42d9863d1bbe56bc70944658072014c2da877308ca12ec7c444658cb2540c2898464901f0f6c2c3880e88cb1894232463d8d32119431e87cc8ddf38641ed85870dde14bc407c4bb1edd1e9e076936c8f3712f470246ef87b612ec2c38f6f07b6386425e84bb2b6e22fc4078e130dde16c40d881db1c9200fc97a46efab6e22dc47c86cb0c021e1450386ee8e5b35ac2778d3c8dd305041ed932d097612f470946cf802e00a40ae4463802655121edc4630d9e118c70c80530072161c1ed87391e4214cc7158d991e56162c0a085b30b6a128c3b986e90e591dce9668a108e5b110428992d30ade189426487a70cb11ba602486828d9f16ec2da92bb1ab9118e1ed852d0b160504029844d0d9e36642d9869906390f6e2c5814107b6152423186cfa65a1a0e6fc8501897e3cc2231c58b07b6167c2a485b50a0235342318d490d023cc2231c0530882050401c858b0b1a0f6c2a48f2b0b6a140450885131b3216842b885b30d32118c3e6846501f618f63f7856b09963e32289c6230e5a17ba280ce190b0e162c1ed85491e4256dc45e86cb087600e4795859f0ae2014c2da84f109de118c32c8a411b02183c79886830cfe20a2231ce190b0e162c1ed85491e4256dc45f88390a9a38ac6cc80391e5616842b881410882014c2d9869908c61ed479884bf1bf21194312856b1e6e197c6e2827b006642cc72e4465975242a2231c6990b6616d472387cd0e5a15a42f78e61129d0f6e01c80530b7616cc2da8d550af61ca42268d3d1e563664277875f0f9a1a646b541418bb619dc33983db0b0e128423184651c3212ec2fd80390b7616d46aa85490a9a15c42d08f2b1e4238ac2498bd1297e56dc0a0827b117e20e41238e5c88cb176c23184bb00a616ec2d985b50a5a34cc2268bd31b320c72231c03900a638642dd85b91f123dbc39c8f310c0214bcadb88b91146118c9d28001006e11946ef8ed91e91118e23d84891e923c7c6ef43db8cf6176c01c80530b6e16d41ed8f891d5a1ce479884630ae21964a5f8d4309e2122457b8ddf27be0abc6468ecd05c63a42231c0530e723cc470c85b70b6a35a42d484bd0a6a384c0ed8e4887b70f6c2db85b509de350a1edc67700a638642dd85b70b6616d46bd8d5b097612fc39c8d991bf20f6c29685391e42350cadb84f1116e2bdc47c8e61165615a43b985ac87b7169c2d487e70f3500e670c83db097600e42318501096212fc78d8df9016e148c2898f208a47158c29c85871c96178c29145138976144c0ed8b2b1c5623e429995c08a2717d428988bf10724d3472e45138d9616dc2dc95b70a2614b4299811b29ae38aa2a2c069128114062a2846387b6014c23183db09763c9201cc3db097600e4792803907b6014c231c4bf25aa012c704403987b612ec02980390902123478b8dc90a92114a01cc3db0976014c2318f170a9212fc01c446387b61abc2588e19097617d402985bb0b6a10dc30a8463114e22943fa88a311e622ec45988e90a0218fc25f80fb0c7a1b3c2a480388d9f3c8478d8df9016e570a31ec5f50a7200e478d8df90b0e1cec09c95bb0cca3b5c374823b11b900e622980391b4e37f46f48da506510f6e7be83db0a8b014c39c43db9e6212f41ed8f311c3217d431a85450a5e4e9401f8e491d9a1af435b8f7d0a9a34fa2a2c545095e3d722a2c4911ede3df4adc85870bc61514adf8e488aaf14d47008f531e9e096471943db80a6121c2468f3125aa4ee4a6d844d1b4e03144fa40539c3217441ed86090aae014c7c48e71090212347a48ddf1a62011c0348f6f289214b42a895b71c92027445f803d04f61b3a029c63d0c1217544588f6b00a641147ba48b18a76113ca2480151bb6149c24185631e8918f624684810ba222c431e88b50a7612fc70249f58a76373a45ac44f289200446e489f51b9d19f62b18f648c7b17c4029844f0c7a19f2458c5f10096505433e88b10c7b411431e48b1a82a14ec02590451ec918f629686cb2b6e22fc45b883911f218f42a88e3c8c7b00f431e467da08a399a2abc3db0aae182445886bd0d5e) (ReplayFast.packedGroup 6 0x155437387ad03ea07bc3d487911236207c0e084bd0a01140e6ca834d1b2d0f6e29685030e6e0f6c2bb45cf870a173a336c6d70db239022bfc1ad0f020f2a281c5b507b616e45b883db1bee00e42dc85b50afe2f7451a8a370b6e35cc37387ad0b6607d40f787a90e0e1c1437c8e071af237cc68f85030cda4c6c67987911226247443d8893077a2444193837f071a0e0c61f8cc72b4e0ddc13488b08cdb1cac66383830cda107a281c5b90b6a28d451b85b71ae60f4428193ca8aff16e42da8a35146e16dc6b986e70f5a07d40f787a90e0e1c1437c8d791be61e741e883d719e6140e2bf82d10e4a4c6a251c62517450f6e2da85b70946350c25185030b6e16d41ed463d8912120c78b45898b1218f4795451f81da084410685b30f9a228c21f846b099616d44fa851f1161228e2b7858f099d203e5d68d268b13121c2468dc48acf0e2c93a45038ace128e296803911f6140c47087490eb21ba42518441007214b447d85b50d3213243b9867d1a9216247be85870f364b4c7b78f310a6212f472480491c251e76a2c93e28dd31ba42d987cd0b16229a374cd99097636822b3c56711521a642db85b50dd11bae30387108d731a8423584d48cfb228c24384811e2d159e296867d0af600e42db85b50eb2350c37586b90acd1e3677d84871dd91bae51d84410e0e37ca33ec0390df223822cec4ef25c635ea2c4c4bb0d5e3caa28fc0390c16140e2818f5d095e3cc2281c4b109763c6a24cc1a70059114e10484cb0b39074ea0d841e8283510420f4039828216ec2db85b50072356c6a181d311520f6e07684f115ed074e2da80390b6e16ec6ad8d430d32159a050c4cf09a21f14029c20d0add00e601c814107b6114c34c844300a616d405081d30ee623e2050c3db014214b43c644538b7216d445484cf01da158c203caf309e235021edc3db0072050402985b5080e22cc21f8453115222d41048a4b0eea1672229c1410f7e126401c8169014214b49d585b0880f16e42da8d791a821dd42ce820909de22a434c8d7487b7028429685730282101c02980390b6a22cc21f83db115222d407689f487b7028401c814107b6101c3df84990a5a3382203c0530282028401c852d0b6a110c2b985630a3e133cac386991be628444a784fd14850f6e29681690f1a06fe26784d10f7e514a0b4c5950b2e1efca2f40398142050401c80531c3216ec2dc85b51aae287c51081691ac21bb46af8729080e3dd40df85950b2e22c410386250add06fe70c8053007216e42da85bb1aae02840b48d610dda357c29684071eea2d9469981410a06147c0df845307b619f42418dd4837f16ec2da93e519d634cc5108a1f037e2f449f5877d2b4a2f4a203c5bb0b6a16e46ab8e19014205a46b086ed1abe1bac28f85890f3a101a2abd38d0639101e2da85bb0b72355c69987291442287c050814100a638642d98bd30aae1fac20341bf828606fa3cec0a10a5a014c22646ef835a502a0dfc1f503de07e43d483d70f2606fc46e93d68dd716d42dd8e19014205a46b086ed1abe34cc5108a1f0a5a050401c80530b6211345e984991176192c45841698142050401c80531c3250dc3ba81690dd6167439c81a70b6a16ec5e8852d16ca155c0a18f1b1c5612cc0ae80491bf11bae2dd85b500a602843ba85b91aae159428f86718b7616d45108a1f0a5a16cc699844d17a6111c3f38407a71a36643e641698eea16543ba8f7525f21d7c3ce40a1828216ec2dc85b5014205a43388d571aaa358428a859f080d19c637781690282014c45c446f945a34f451788b50d3246220b4c1410072014c2dd85b70b6616e42da8d731ab635a426985711a862dcc6be81690ce2311445487b70f7e1f2c34c802524863b22050c1410072014c2dd85b70b6a1bbc2378d5b1ad2350c2b88b731afa05a4622867109a2158c05046718b6a16dc2dd8d5b040203b457b84fd010635ec407837f0722399469140a18b6a16dc51d85bb1ab628f43d484d1115215a43df869d1be619c43728cc9064e4cfc050892688df014c0a086ef0f0a00e470c85bb0b6a290450f8d331aaa28842b8851516ca357c0b486eb1656165c2ca82070356069c3de88b10ade11bc312802d1ed639b401795b71d02091a595c5b50b7600e42b88d5f16ca05a461a85151442287c0a080530a9216845e992bd11761934458859d0b3606ac965944a9483014c0a086ef117316d445c88a9099e03b421f88b513eb2844278894e9173014c0a086ef007216cc3db87bf0f961a644fa85710a2a490c2ca8f570a9222e24fac6990b6a1cb247cc51f1be51bbe2dc85b5028216ec6ab8d410dde22a407684f115e51bbe2dc85b50b76355c34c86ee91bb12242588f1a91773d5c45cc4af1e55155e29784bd095e155a45ac4cf1152158c235820911621672459cb5b099d22c63bc877d0bdd05060a080391eea05040298e1911622d6471e844d0a5a14ec73395ad1ec922c60a088a79e4a12ec7be48a59d4a3a241718ec28cfb14cc33e8f3e91473d1423d8f2a82d3021c0b4446581da13521edc45316b236b471c84830ac638ba0b4c393101d05060a0816903a716ec2dc85b51aae350427784f11aea39845794169828211042dd85b90b6a074c2c3858b07b6355c6a084c908ca05a4377c4ef1ae905a62dc85b5146a014c2d985790e4a05a2232c03900a6)) (q (ReplayFast.packedGroup 6 0xcb22e5c4bd097e4a3a2dec2231189029618480a48b77195c35e45b3a4ba120492b459d8c9e19542f745898bc2176432c41b9897606e22bbc6050bf248d22b3c5fd0bee180495945658ba211da2a3c5db0ba6196228fc23f2b09140e20a8171264a12ce3958378895b18249e3445f8fba059ca72874488a34e3435d42279d6e0514113845f1b860a1c256845101560b6c1a58502844f12b40c08ed51d6e11441138e9b1e5e051420987cb0f76105420b8f290d761ac46328c5b075a0d847808eeb069602aa22fc45f0a060ac425945039e5e396c2ff845105b612b405581811daa3a6c3358eb7044e05147758361048a20bc1a8800702323cd4163800d1bb112ce22882db095a02ac0c08ed51d6e089c0a28415082e2fac1b0834b1dd512b622893c288bf3adc0a2827d1cb511467978417082653e42588f18844f05141718e9a837312f484341b38eb24f720d5c223044e2992052c381049e4542007c00f1cd1017635f92c080b308e405287f2801f003c4258f5509623dfa007ce0b001e1144793400f8356375c007861f0a8d003e0d58dd70b7a17042568f27001e20fc7aa400f8356375c2568f27001e180ca738f84801f382c0d58dd7095a3c9c3ca8f410f622074a738f850a3e00ec123883511e620dc406882f116e001c0538437046a36742d985c10a06003c0dc94f102961bd4a70805f00ba0164786821903661ff441281fb11a221f443a9541294a171c7708e630b964d7c7b38ea70a1e0f0422f8cea895b382c228c4c11efd06ae705803b046a16fc2de856709663e1430185651eaa12b475380a50aee091c4178837113a11447938435035611243f9852d0a5e046c2928f6688a316f42e084a5094e174c228456589663e143018e0b0aca15de1498ec48acb029c21c8567007608d4123882f0fe6140c3d844b39c1615942598f548acf16fc2e0805500ae213a2b2cf7f09821a3c79341ab8b7e1704245847f0cde06ac7a045578c06362c9fc45038242047c28145478cde0a54762451f8d9a1b2c281cee10b963d9a280c1210a661b2c28844cd899a430c29790bc899b14d4298921c8933012c06a41a7834e04ea116d03101ee56820fcc4170d461f320f3c22d01a2079a0fac21f266507be71a936c83c70d1c97b41ab8c4a11c20b4c1ab093102ee0218f90807302ec26685b90b6a16ec0b48d5700721b9c3d781ef03f21ea469995a103c6158c0fa854b0ae22d946af85010b1201dc93a837f0716499c65e45018b7616dc2da8d5b292656846998a21143e3c7c31288b10cb216642ca944b2b3e2b9463f94f9010636dc6d982e31b7507d601c92b50b6a16ec0b480bb1a66078c26680390b123b642ee850103ea2f4a280c1690176078c2da85bb1a66162476c85dd1aaa16e46ab8569099a16dc6ad80390a021c443ba86708a0302ec0b481e30b6a16ec699858921ca56842dc8d5700721d74933878d16ca32f41c38383186a34449a586c12581078e280854f007102ee2da81690b7634cc2dc8d5700721b9c3d781ef03f21ea45b280bb1abe15ec2a789710c7a159c65e40bb8b6a05a42dd8d3301762f4426685b91aae00e42b887591aaa19f40a194e725ae013471784831b5902ee28185bb0b6a05a42db8d5b03c616846aa84cd1442287c2d98e7b257634cc6ae84471b3202ec2f1877d0aad02ee06881691bf212cc78d936d017612a2281c1690b7616dc2da8d5b03c61684280c8fb0071078e45384cd00721a2c01c88a70ab216ec2da81690b6e356c0d181e3045a39ea266c0390c0e182c2e881690b7616d4699867d1db216220fac7eb0fce1c420b4c03902d2153c2a588a682d300e40fa816888df08c42144407880e0e441c28b3a880f2d441c58caa87b7133c22988a883eb1d542bd405380a613520b4c0390b6a0f6c0fa81690a02175420384cd0a9611ba203c03902d20f6c2db85b5080e00e40b4854b007214041ed85b50a061a6439645038daa1b6c2d985b52b364c6c20a814529f6363c6c98ced197e0eb41b085028a0305a40fa83db007216d428085470a9628b42b28df3116a12842f787310a3e1ae22b2c5b507b600e40b4854b0c0e4cac39645478886110421f88b28a0305a41ed84cd807216dc2da84078a9635a20b4c5b70b6a05a42ce8d4282d307d420381690ac606fa203c1f5080e0824266851f0f7a15942cc4407894207d401c85b50d72101c3de87bf0dae140411f823d0ee627d49ef88a51389140622080390bde182c37444078b6600e40fa85010d72128422084070bde182c453440787b616d42038a2c8a031b642cc820704161e6cacd440783ea16cc28a8599040e082c3cd87cd0ad213520fac3db007216dc2d985b90b6a35cc51b8a351ace07d42038d790df61dd43858df328c212842f7850109aa18b43418d410f9a121c2a38d988a0316d42dc83db1ace00e42038d790b6e35cc0fa877504125622203c1f507b616d42dc8d670b6e35cc2808bdd0346056420383ff03c9101e2da85b9045a101a280c03903ea0f6c2da85b90b6e35cc2808f0b068e0d441a685b90b6a359c3848d7707e6347c71e8ef71cce3b7c1c8838f0aab530401e811f26b507d61ed85b50b72359c2db8d730072167c2d08d7917ba07d4280c3d107b20f5c68f8cf3035a1e041e58343085507d601c83db0b6a16e46b385b71ae6167c2d08bdd1af2) (q (ReplayFast.packedGroup 6 0xb84034807708ae027c07d86bd26da1afca118909013a52e4256938f0f9e00bc16f83d10be22b3431a86a90f2a0dfc42182a7046a4bec4178833023221841918f47083e22344488889111622ac40f887b11ea04fc3c88be31a9a378425e848e827f107c448881f111a20547a38b49176627ac876813f03191e463b6947d077e1e440918dd890872124421884711ae21ec44793bf083e2efc695941d19b51e563ca8eef20724ef23cac29120bd0ee61da8c7f0d7e058c1da88c5077231fcac686a9082e0b843ca8069013e0274a5c80fb008a011c190885d10be22dc418802f0f661af49c7860704862bcc296831c95e715742b18af3212644dca6a912e95e712f47779050918b058c1da9397013d224ea4381c4877306dca338584876b23140b18f1f279a519c9e48625174619841cd92f70666292c16f83f307a2275467a832728520afc57983b5062e07da1dacacd07722b345ba8d271b0233e45ef838d07690ee64498d0116fa2f9c697819507724f4a449c89317822c4c5da93d30eda564a449c7d5277e234446d887b112650745a593d319b92bce5668af3188e527444088d7273a308a579caf309f230cc5c38c110d6a2dca579cb231826312c5c6941d032a220440f93e30ae230e2462c163082e1e54034843f013e0274a5c9491003e03ac331804717e2568431890df259e2bcc462839b05be27541a687f10c1a1f3445882ed115123160b1809f01d655c40348bf1259e05e4ad093cd013a011ca5c92f7059e23147d682de988338b48f64c29863630825f8d4671c620c12491d0cb246a14c4924416382c6027a235cc19061e2fc20c9cc41188d058e03494b9124611aa09fc13f0326058a3d4c33106f911ae23587a90d7a13b45f44af38c5a1cd45d1446b8f5211ac35e89b688d701a4a5c823108d624446168c3509c651d4623446b88d601a4a5c830d15e651d45e98d4895e708c4488446b80d252e44918bf900d252e43d4846b20620a7c2bc83a90e6a4a9c16f4a0389ce30a2488c0ed02291ea62358069297e1ea225bc4c1096e3d6a47cc62d0e522e8a14fc8f9053e2442459d4910951163e034949888d711ac3f58c7f0d7d11ae0348c6101da163c23595570ba61ea604e94b915a21ea22c7c2312a6911ae63080ed00d24dd43ca809d297252440238115040611ac3ae87630ea222cc2b884770bb618a445487cd0956162c2c7855a916711ac3ae8069013a011c5f49375206215cc2b18a0318c21d443d389b700d252e481889d5188911ae63087a700d22b344db809d008e2fa48188cab1166158c2b8846a916753745f4903100d201dc22b847715e618b47ca94bd16b613e4829446ba0622fa4034809d008e32ac63080ed2972045410187a7136e007c9ba8795087e15cc1ef846b191a311445987669957284447c8911090e41ca646cbe90eaa1f946228a03940628d2622cbe909f23112630c68318c131fe34c90e4988b554c6228c2326d20dfc7ca905298c326dc5f484e119be13e464083091b1931165ff8c4f0622309a620ca9306262fe261fc165071641da60fd36914d92fde58b831314ad2f760ff820d285e10ba5a7cb4f06320c5c52f4bd796020c54697472185961c825e8c317159d2eb618a8d2683d30ffc0f44b5196a22c925d4cbd71a3235ac9b48d7096f71ecc3724b738faa3cb25b8d56d16e22ed41ec8d0096e30f4ca9d4b65897612c48964b57a8ce557c5ab4a7f94fe0c3c5ce4b5b8e46059c982940496af04ac1804b5194ce0c545aa4b4f94ae2c7418d8b248e0353e41f494ac8be75154a2d91350be644ca37bc6f70e0217ba595c6b70d6a4a2a577caef165630ea59dd46702552cae18a8d1895ef0c6418d8c1c95e731045fb8311183d2b965fe8313152d292e11f8069087e010c7c1400985c619ac12e8009058d28ee25d8a3a94832904144829521fd29068a4827d231928ee2589276946b43f4634830d1a3128b62cd85ac9423284487b82892265284614a827d22e527d64fa829504fa45f24fad13d051243e2452c5e31149245648a89f506160c2456a49f595520c54637497189be30d248ec3f526d5246e366832e918b10fc11e8631118a4b3a488c8f921ea0a2489248f9852a45aa470c69b0049058e0b187f291bb0b7c05a82da8d731ae45a748c5a99217ba45dc60518c122e607583048897112c22748b581da1a6445448b3ab521c043b048a78e6a509a452c2cf164d142602b843b0fea1fcc28494f485db12ac45182ec8b1719dc2c584aa9147022c9e684a6909f17742ea8658907f09dc9b7806b0605208e3048738903b161c29447b184c20c123d7c19507ae07023d6c69908da13523d4c01300864fd23cec29b25cd1e6e3cd8a990636309a3cdc31706322b623c6c1e525b207823c0c559044d0ee6a4383b88b7f16fca1c472d8bba175432f472187d20b6238ec87b0eda0654a0e83d7299e531c9708de30e3a1c845ab470b90b62dea097c045025d137620681651045038e0718b7509ba2d92071c4db01c51bee0a28daf050e394a374c20707951b5625a91e0874f1fb41d386c187e610aa35cc3f3140e2db43f6856c8d1f1fbc215468b8ef653fa1fdc3fb2b551a0e11894b28cfb1fbc7a14671872e10a2337c27f05023f7a31ed49b22a117f692590c68b97172c84684bb20e104e609c825283cf0ffc0f3432d824e) (ReplayFast.packedGroup 6 0x36c10389d706fe0e3417893d109ce2772178c995194e00842ef827905e2277432b82b485e32564103c441116a277427989da81b70bc4653872b01b62534204844308821bbc1bf843f077204940af820703fe083417c8bdd1576135c4a48537143a2884a9c898685f30dfc4a6838d01b60bc4282844308821bbc1d582f9147a13845d942f9994e0cc41bb8261049a0ee4103815f0e56049420483ab0b6e24ec4a88691127e4e7449a88d107d6214c17c83c68b6f329c395812517ba0cc41bb8261049a0ee40ff820702be110c22086ef087e094c2db822308120eac26d8a37138e24bc52686910ed614dc4c5819707b21ff441288271002244c46588570e361c7c9708851120514de22184410dde0fac06881e7292e169a282cca706fe0cc41dc820702be1cac09284430812106422086ef0756247c4d089ab0fae14144d142f1994e1cac06d894d071a0dfc17883b9066204940af820706ee09844d589a30fae110c22086ef13421024282d53912fa0fac49242f185e2110c21f825301b625341bf850509d228da282c22309d2329c39581250772057c07d844308821bbc21f82530b6e106451e89c70f122934362898b07d632340ac8a2f0a0a14da247c09905790bc606d894d071a0dfc2478ca7087e11041dc820d1a66329c1988377049a0ee4103815f0e56049422184410dde10fc12985b7044626f450e8a2b061e1b144c383eb078e0afc1788855191a205409e81890106282a362c409032e1b1229bcca706620ddc12683b9040e0f1c15f82f110aa32341aa88c1027a14da247cca7118a264a06dc94d071a0e0c1bf8ca7091e231446480db13ae264e4ce826106620dda464c8c9129a0e0c1c6848f127a4f444ee88c512b3275c27189d2919325341c1838d091e231420c837f194e0cc41bb826126ee266c2c1c4e11345123e1bf8ca7135a1cac2c18125091d160e06b843f0882036406d8d331379123e65389ad0e5610fc221825303e6035c22086ef06fe256424787eb108e27342c180e5133a195c64487668b07329c3f589c31326270432b939d0ece234438488c90b0626fa4e6c9c701ae211c4e6448f935a035c1bf843f0882123c693893b139a34ce55d84d69a4f27244e389cd81ca28824e4c441087e561a4acc9cd12b203946938a2a891f26b41bf848f09e627240728a251a4f2aec5da448f994e1cac06b8419087e110495c893b270e03941e88949091e2ae24d6c43f088226b406c80e5127a561c4eb493f92b227ec49f4d258e560dea691c4fb198d347e3fe88190375279ea228ca6932f0f946f3494d86fe0fd41f08981194d24fe2208443129a1bbc49f491fa73e265c198891e9003103c40046d5a40a1b548fa49cf887e110c4f38253139d34063de87a099e74eac35f4ceba6c6266a670cdfb24c5337e808901908fa40a266dd3ab117133263f393ab0d75329e21f85790882110c0508ca6998f13d44a24cab89c213e45124bb5887e11045da45c3a762170a4d8c40b081e26c23d8c0eb0f6132361f4833106a5318621f88c51cc22662519c38f26d11e562d087948b6f16e42db8a32988b4f14a0e4c1387ae4e4a4e0c43f088626b412989c090031a444004be7887e1104273958714152f8e3e993fa97bb1f8c3eb8a4c977f271c1888a44976b03b426b4b7384fa3f4a5a5c2df05ba0f8c16a4a5186360c4c013895e945351040e2491f86fe0ddc48f4a1b8c0a4982437c6010d9a0cb443789012a2d20ae930852f29bd0dde3958376893b0fcc3474395881a10241ca445d846a00ec053942a88b71b2c3018235007a23dc090882f107222dc287851108b61174415849d0fe527fe11a85ff0cd2530c97d49fb8faa54e24f9c7d52665267e9d593e093230f4420d83f513031fb421546e9933e11644ce437586620ddc1ba87bd0dd107c630e81f092b71ef43cf494384c20aca14fc29f20dd1f7e38787a48f8310fc220884287eb10fc3e0954307ea39844ff47c193f613d44a143f589e627ea013c0270cc60fd226fc57307be15ba1fac9fb118a136c4f9402789be009c3e08a51118a0fd4a0f898709d2262a1faca51118a2efc52883f51c0e0d7c46280210bbe10fc221936b27461f7c1bf83a10f6a09dc5ee856f16962dca3e0c02709be29444ad87c10fd20fdc5da88c5072e0a9c5f1842c8f83231421f84431302094ca288397054e1f045a58a448f8323144c884eb130e286c4ce8e070f8228a24c8c7cf0fa64d744c84be3845e2efe5a5898a930323144c089d7045e0fd4275943513b9256e4b1802712b619c426f4bb587fa26025d9c441088627943778a0e804f06c4013801901aa10f4220906494a325444628d24949307f42164671845e0fd433847df976629243ef8a5097671f643ed8a4496e7268c5248a4512ea28dc31d92ea8adb1fb41f9856c969713a427f8a2496930f5c5b947c18c761f0226fc943118a137c4f94af386620d5216cc2cb05b127ae1eb94c6918b1a9421f844101ee135a455c43d088648cc923852f24a1223e10381ff03c921de43b8315061224ea43bc939061e264a423c43f08821a6426b48438d32133a3cac1a328d11e46242926a891f1efc26b43b9866212ca1dac5d10bba192c2284323844a550443b8926854f0fcc1cb868e82c74b3ca33413f8772058c1da88c5045a4f3c15f92cf18fe0d7c9fe824d2b1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x197450b8021087a006421f863c88b30e041e3c76526c50e060488fde83770e0407d81ba8703006401080fb013601fc653843d087e0e043b29363194e0c541d183f4870301ec00c802101f6026c048843d08823fd47fc84b51ffd02160488ca7087a10fc70d87651fea11ec7fb407f934a01fc49c899b09ca1f044ce407f933610fc7308583133901ee06d8091087a10fc220808500f60f1c03f8483091d01fe65387eb1e860fd401085df04ee4e5c4cd89d3014a26ea03dc0850042036c2ef8277194e10fc3ae87650702285c4cd896913a64e5c03f807b1376093c22c917b0542455222cca17272e26ec21f8e611416036c4e9824f125a10f424a845922e617d4234445981b6274c1278ca70e6e110c300846908b2460a234c24f0122329c39b86150c7e0a8447487270fea21547c98468892b329c39b8433087a11042219181230e463c8bb8495092e18542fb863f11d214244164381994e1d9421e843f1c39036e653839b01b502161c0895d010a25a21c0c381128a02044cd4381810e020c49c40db81b60e041e3c9a512ee024401085d7087a177c00c843f142e027432e8087040e3fd21c0c0db0a6e329c21f844304a616e41e38d25273e23141c04085810a24c21e3c20d108e10fc221825307034e04048843f0bca0e044ae893913361ba41e34381812210fc18a894b126225241c089448bcb4e04048843d087e402c7ef8945133602044b445b981b616e46538d252b1a4e7a2dcc01900420274a92448fa45a48ec25a92408703021c1c044598d96518a1e3c0831fed036e06d83c71392289406d871b142d0f1e06d895501b6291427d8a16870311647fb40db994e10fc22182530e56322406d42079fee11f47fe418788fe122c91f40918b72061c653843d087e0e0404886571a6d02460108019030e081c04c809112ee10fc2209587078d0be6365804105f1081e2dc8207030d0e062dc81870042175c21e85df003210fc04e83810cba4d8a1c0c091091e25741c08963030e10fc22182530bca177c2eb85e912de0064010809d0b7210f42208f150d8a02144988e6112d611648f484b523b51b1621e843f030e16e478a84411fce12d47f14687a3d611fc8ef448f87ea329c3438be1091e061c048897709fa24c2343c48f0b72061c01085d7087a177c00c843f0cba18f604e9362891f329c1fa87ed01220dfc7a18931004e0fd4247939f00320dfc65387ed1e8600840c3809b0122257c4ae8085194e1fb42dc809106fe10c47e681ff049e34944b1448f86fe329c3f68f43091d16e61bf85b90a6f14dc1fa45b98b721a1c048831512b916e62dc863c8d0f16e465380910d0e123e32b837f004200642474687926229444bb463d812224c22dcc4190c7a31840c380910b7118f60c380910c7a23144b582f109c625da178c2f1194d18f60c38091087e257c18889771cc216e64b584e112e90f1e271896a830f25a4048c1870d0e061c1bf8ca7087e110c04882530e5615cc38489e707ea0f1c1c68a4501b6268a1e3c43f0122061c1bf83f5071a0f1c4d2899b1cc213849bb43c7994e10fc22182530ae61c2439580db087e16e450b40db8fd6195c3b3409181b60dfc653863d07ea0e0c1e3809113b918f60c3837f13cd036e0c3837f194e51141fa838301b6008400c809d0c7a0ad436286e126c2277438fc7eb27511b8665380210bbe09e439586e10ece1edc3f58bb5142e289438dc4e114891b16354863d0032008404e818706fe329ca2283f5070610f421f86c51426276c9b08bbf1a6d1b1636281868dc3329c21f84430dce1acc38485730aba094c4e789db13c20f54a8d46c58d822f9a31ec019004202740c38ca70cae18f4343c6870d8310fc22084e309f2561c510468797ce284a31eca17148a10fc2dcc44109c2561c51245b7ab4615ca282c7e515f50f1e1c1838d13290ee6337863c830f061c1e383b907ea0e3449c808313350ee665383b90ebe0dfc36043b986fe329c1dc850507e90ee61dc81870042006404c843d087e0e3443b8cea878f0ee40c38021003202642eb843d0bbe10fc1e3865d0b6e0fd44cc838d19d516de1bf8537994e14163f686c0878f0dfc65387eb078e1b041fa43c7830e0ee49cf8021003202641bf8ca7087e110c1c1838d10ee26544cd8fe504a63494374820d108d0ee60c388c5004e10641c69377127213944cd418786fe061c0138383077223141e389d709ca24f21e3c021003202644a143b9918a329c4e9894514161caca0b84eb142d061e0c381bb928a348c5094187830e008400c809907720dfc653875904f606ec6538737087a110c7f48fe31fe23ef499186cb10550ee6010801901320dfc21e843f26c606ee65382bd0cae1d7c7dc92b8830f061c49d80831375061e01080190132329c0c381bb040e0e9c95c4207887a10fc9d641bb994e195ca184187877209340bf8187030a10fc221820704a6036c4d8837f194e27944a28a0d01b216e41e38a170a0a07ec3fe8859103214dc4c8810113e206eca0f89848a6f329c17b86870dc114160cd8195141e26143ca8572878f13fc50943b986fe008400c809905650be629794e0840f081c1fa83a7194d081e01080190132329c21e843f070624f44e984fd1c36195c4ee40db929a0e0c06d8207127a348c4ed42f18d361b82103c94d0706036c4ed894d0706) (ReplayFast.packedGroup 6 0x3c723431d801e0c7236ec00f0db904ce00781328f93003c9a847b9801e4df20e7c00f039d1d3e007874e8e53003c3944129801e04a22e0c00f0f990856007821484270dfc713829d2215050610e83d302824e52007c00f097612f470a84af10963d7a102c7f5112e374202ec067055e4fb2007c05d107a003a02ec05d1e3a12c4799405d90961f2410987b9040a170408a805c8cbb17742ea865c91d3187441648e790621fdc55a48db8c0236d2467c68b0bdd232e36588e682db0ab40b648c9850e3db2463c6270cb91fe630187f8918323045e748c5807a4d9a461c44f089a0044980468984461a22370ce170dc123065d78bb883c70d340f148b18ec22162216c3d51e8d0bde1cb82f715720de43d9842c91571c1c37c85ee902b1f9c40a41ef87fe07ba40ac8150d7d2296187831517f10fb607a802c85cf0fb416882e70bdd21de000800b0291144609085108e8f1dd43cf4701997a289c6af46498f8a1edc3b346478c4e08f430387530e8e566c33c85ee8b8b19242e286468c5318a4abf401980321c0237bc0190ded0ed600c83b490b30064a35485780322292097c019025d167600c859c8177006405d4855803222c2289c0190a25114600c845082d300640b448518032562a423c019287d211600c8e3490570064aad472580321c92413c0192b29208600c940c902f00644c7425b8032096a40ac01913ed06a600c81a8833b00640ce4801803255da3e0c0191be51eb600c8e3e8f2b006474c479380324dfa3c4c0191d2d1dae00c94b08ec300649b24755803250223a4c01927191d1600c8b26839f00640e7472980321d82393c01926711c8e00c93308e37006496846fb80324b4a377c019259500b600c802c8bdf00642f746e985fa0b721bbc241047a0e6c1bb43b1823e1b341d846e1828a39ac1468e568d8b17642f0865e8d83087c4f9466f84fa19ba12fc77504bd02be02080ae8d23181caa5463f816a4c4228fc5170a3d18f670886fa8c5703d43d646158fde4c2a2fec5f92b6517b62a788fa835708ac0d545eb8fc6407a2f4c3ed296903be00c82e107ea03ba2f2c40d1f55177ea9b957a8baf0e1ca0c45b987ae1e4a28ec5eb0a3916063ea8580893f089424f458397a633f22afd1f108c914de20c85ec8a3f1774a8345098722419a275c2192a8113963159320892f0e2c73e449587063dda145c3b921e644141458fbc891f03b44544469874a0d5222dc38b0552235222cc76506a910f64b0843d13bd110e4f18195130510fe4538578887b0e0c1c28978885b07fc21643f587ea08f411f92f307ea10f47278443087e254c2748a2288870fd47278a43087f0fd421e8443087e253a221c3f5087a13fc2758a1e887f139c4a3443d81ee1a9428f43f5a19e27141fa840113950fd621f897f087a26cc1f489af2036030c6f0882107e9110621f9049203510fe1ff90ce887b0fcc8674433924e328473143f5843e236c98e43c9848208fc1f683c8878f0064076841502f21cd45e68e0f2b1e02cc08a438184324c4c73142f78f7a1ed41f08a4907950bc659d8f0483df00640f742a98e32059440a8873120e062c4938743027a3002127c6a52abd07b62b181b6837703b408b416f8e8a230ca50415f8e921d543e640e583b6036e05b94008143087c10e821b15a5026e48a8bfa812330e45c48c1d26d230f2042c1790e6a42a203fcaef15ee2f44548407b969e2d42015c02b2006121492e402b88fe11f480340278c02112200cc02b0032009c509402b803213e427e86c112a1009e5f38cc68043121491640198042036c65383a50032009c50b82b505e24b22013c091087e10f46538021074a2ac400ccca700420e94048843d0cae1d6450b80192472009c01590c5087a329c1d28091088648c4220922f087e48b4219845b223900ae65380210cae009c5188019074a024421e854d2465009e65380210cae14b403d8a448033329c0108759074a0244015843d0032110c013807f0a5a17f479c88aa80f7285c21f8441088601ec2b9407f994e008432b8a1701b627740488a310ae228e45228977044a01fc2448b5a80ff329c010865708f6285a013cca70042195c50b80db13ba02441938027146215c451c8a4512ee1c8ca32822510ea231c40b940508fe0392013cca70042195c50b843f0882110c2968027148a01ee0508caa804f110c22080db005617a419e86ef064e27740488a39147e1c8c0b7855e8043008400c809d01b601ec03f81bb004e021401085df04ee175c32e8fec810b057c4a280190042026c042415f994e1fac01085df04ee10fc730939702be0fd418482a91375057e0f68ca681cb0244a1e402788d206ec03f807b0042036c2ef8277194e10f400c843f004e03940af809b08b1057e01085df04ee10fc730939702be276c27089d682bf0aa4127815e8553271c27089bc82bf0aa40af89c68553024421e843f263e22344228bb70551057e0488ca7087e110c510872710aa20544398cb1146e1ca42b7897502be088c0c640e5887e274c4a28e61272e282c4dd80e50d22093c17b88531112233c50940278042177c13b8019004e0e044e989bb049e02747e6438187ea009c01085df04ee329c21e8019087e0f1c49e809b12760e0412787651fa63f5c23e8fd0878f329c3f58021087a006421f8f43013a0f1a234c5d70bbe)) (q (ReplayFast.packedGroup 6 0x233e5ae8cb51a961a2468347479792507467145a98f4a1d1c2d4488398962e3461083d919c1110e6838c7717a230b20cfcbb7033e110c32b85bb8802433c4158882888733240cf42a98186282c4d2419f976e281460e80d10886067c867837f0b761af4a2589e90c9a0ab49cb82db136222d415482d1119d0aa6abc948f1a72124c3f18f47273a4da42168a6311aa0aa45d04a318f962aba502c44305bd26c651894f888db0f4c6744443a8ea2f9c5db8c01183a033c06580d101860f441bf85790d7a1934221846c930705a401685ad136111b67a3948e88870fa41e8837f1cc211b42b18fb3289628040168f47140a260c22186c0983b0ac435e4c01976e1af4158811297f7025437786fb026615ba5f3c3a5176d2f7605e82d4939f285c7f5915905024442497d0bb139e4e444974bd1861224f25dbcbb7179f51d41d44bcda84a16b25e1c29322892efe58e93691609211677883ff10892ede3b286bc976b09849cb48838fce220a5d9c3271cc52ebe02e926709452e2619a87488b7f16fc2e048839106428a36cc291220a3efc14390f48cdf1b6409d43b98d365482148c3b90cde0a4c1488fce96ef3acc13e8e5696a3447413e9166817f02fc2534b4f8a7215340b84b3f8962403250bca171faa09f47e34b27810a04da524d1c108f6470a488c6cb02422c9a0ddc9111cc229240dd47a38f7e1e8a593d4f311ed05560a7815500592bee241912a95ef0114955815c95e3452c97d4aef849a09cc3dcc1450f712bb6453903104a52b3e2ed932893ff10e44ff4a4d949a2d341c78b608b5705a42d54abb9ff6493414d912291d723ac1244ab5964630841c18c088427084c9974ab398a22ca46138c3d188616f61c885bc955f205c01681330f592a464958fe28def433c37b879e811300d40444a7b896241e2042c0850af1297638d83a894a30e4c1c68bc2949b0e4c1c68d0a949301a4a5c4a4596ee2d4a521c39b06ee0ed63f583b529521aec3b38695115528fe30592d4947b441c8eb829b1fc128e60bc87350f5128de7de8489221128c63459384945728ac5b08b37070a2d32517c7e719e528ae62e94d2944b00fc8484a2390b60de2510c2af0d79287e2ff920c941f04345074a1d844229f2361c20d0d860c1250bc293050e43ea509d38f2251283e08581290ddd2836300860521324532505d3b7015505360c2814c94070bf41594a01867e0d2c09d412f825e02ac09949f78e6a20024f9c77b0efe16724f8c1530059279e29f93c10a7a0d624f2c1a90df608524f1ce55274244e24f0c7e70d7505ee00d817a8b9f1c642e745af8a9216ba4efc39b11561d9a4eec06b04ed261600d898493b70dec19f837c93af295c1c18a8693a734ac26d8d1493a3309c5948c512a7e312a4e7c92f0a6a42ea4e6ca5d07062aba4c2c011130916fe2df87310bdd272e53d8acf15da4da457849ad995a26b469449c9844a297a4e3c77f0bdd27160ca81f49387075c11946299a322dac1c18cc088eb18a423a49c18e661cbc2f7474b8fca0b841fa874b03f21bda4dfc6770b8126f628c813a8eaf1d2c3ab85c0937714d4943417b804605ea4d9c12906b126c6099855a8ea31d443b185c0892b342465b8d4f092a2d7a4d7c82b0f4526b61c58b529317433c391898a9357499c2bc49a58f761f2c35d49a3844e37042458f0e8b6743bc2d949a18df638da23ed02f1e9a405423e901c92d326844b49006934325a4241925e92d312042469004805700ac4b49256933b469425791a2933704ac8324999931626563de850493270d7c7544991a19e1f9c12d86ba931f09340a282150e36212a4c5c705130f1f943cf484784ee211c38d8214930b0074428497f8ae206da4becfcb091a45224bcc209040207924bbc7bd0f661d9a4bac9751f8212348994975890e12247e4496f83aa072c10a44798ac611e24b5cacb09ea341a4b4d25f09164012394c41705fa189c32c87258e4a1ca24b2c2ab27dd258e023942c92c30e6473a495f846204524aec7b904f12566096802c8e030824106813a8a6f1c046884407880e529c29b8bb8880f101c6a3495595662b841c28aca92a7080c1088114887b10f45008965071627424a8d4450cfa19822cac8550b29188e220871b06f6188c42dc7b50f8a1afa311c62300ca0262385c85b167e1c2a311cd2506f6188c32c44e189c213e24a7caa706122b4a3adc75b0cbe0ea4311946e929b447c8b4827d2385247e2b8856f0f6a1ef43e287c70d7e247a4a5c6031ced2526a4994f8928f2a8456583091519138663d89b706120c5c5f484e11901251683d84229287197ca5f87cd08260b5249fc6992a5924f671d91f7127712bc8f2417182e204ea49cc6251f65236694294492051018e232806289f3236427c8a8d185a119450144f989f2138c5498465186923666178c47152a13842328c3687c310340b288d885ef0cc41f082f6926b01bc0358214926318049d748cd8a6a23349ac8026925f339c87543e78eee0f9c3d0422f8fb64cfc9728c3e83c302f410a41a1845e06841f281e090030e64400492d8952129c33b8598924b0bf4aba462d8f8a18b424784748c8f17fc122400f801e191a314c00f0c51057e007815e915b003c45641f9801e07e2281c00f0a05247e00792429207003caa848fb801e566a425c00f256d20f600795a68f9b) (q (ReplayFast.packedGroup 6 0x12bc922436d82b2500200cc67b0b560062142c94706160c5463341e38db619ba0bad4b9255606bc3e440e98a9a2bda02ec05d01d2290c0ba405d82ea03a4395805d03c6192cac6839b2a4d05d60748175019e032c1b690cf0e360dbc02e81e328961af4747885b079652fc142837d0c0e0d6c16d94ef124a51fc3ca81530af50db635e836d046203a40ba82d727be032c067805d03c61b1438d82850ba201740f180e910b64ed21b6c36d0d790f3e1bc950f0e350b4e28c82d286db03a40f1805d02ea033c06586c50e364edca5f82d727be0f441b780d10186512c747885b14460f3c1be837f20622054730932d08863d1c1b687d513a5110e22193ad291e13643ff8c3486df05d402e81e301d2216c7d494b886db136c410417582ea1af2142ca130cbd05d6089805d2a4603a442d81e306fa189c9f788cf0c3e05d40f1828482eb078c33e8e6080bb01743f5824101d21af435f86511711017602e81e31cc203a435e885b116a0db40ba9031279a0b34039824106de01740f18e610d7a12b4089867d827e124e249905720b5124e25f84bd23c90dbe067876a82eb18941bd926702ea11da1b6c36d06de519c4ed87a929f20b6a02ec24100ba03a41998755019e032c38d868b0d7a19f40f1885b06f601cc24948219e8e2eec4e28cd68fff0c245058893032a318a249d3b71042124c3ff48218ffe51c416947ff810a1a523b7c39117091a2e02e81e301d20db49cb86bd06620cfc16d94bf29dd150e00d827487830b741e082de8a3f04ac16e405d8a8603a4a91811310b61af41bd861f1e3e01749ef812b164d1466522838d072634a2169cc2118920e4459141e381d20e640f142538af2146412941e381d2078c06780cb05a6288442d8407aa1e2082169c1e301d21dbc06780cb10b620020f1d01b080e044c04a8093203603a45da82dd05be0fa4a7c88b50af215ec933873502f2078c28f805d04d256844008ddd0c1a0b4a203c657076906ee9db82bc81d328bc45981bb0d7a194c32687ff01d215ec2bc84070ede0acc06580cf0df603a4a25868b05ae220cad0891f0a7e14f41ae48838196033c37d88b50c564e143aa815329891a2e74780e927be2bac73a89e7123d10f6919923d08fe3fea203c1bb0ffe03a433e8407219e10f41e8897309da433c1e88f4713dd101e0dd86bd055e4e5c459810b021a1ffc2bd857901a203a433e93b7019e032c06186530df61bbc28c891f18fe3c7c35f88b50f9e1eec4f28ded29f20b6c1e8868b110613b4203468b8b5a1a2c2d6924e935b473425d91c0933b4a2494b847f205922ce08981bb0d7a194c32687ff20360b742bd857911663b644ce9523123d26762bc857b0a32145c37782d385a617ba459c5790af60b7416f901b055e4e5c329864d116a39849c294f9018215ac2b485631d1e397c1e086ef0dca154c4de488394e626b23ffc0e90376195c19583b48b770e0c65f4537996a2d741c18d0687e30fc416a41bb945e22cc0dd93970d7a567400e862727be0b5c9e885bb01d21cb432f833d0c0e0d520ddc5bb01d219f448b85370ffe1af42dd88b301d252fc068867d276e260c0d38e8f219e033c2bc81bb28960f344ce932d179a220a4ced44b1d1e22d43158018837715e42bd885b01a219f408694b9207e06ec29c932d110751c44414983a45612ec91447ff916614dc1e886bd0b76034431a80e90cfa2b344e88983177e3d1c6128c030e321ffa4c1cc091842289c6244695a49e1a2e25d92328a6f1af49b780e90db2187c29b84bb22da449c13e91cc826b04d410a45bb8fd64c2c3f592e30b7603a433e868b26f213b455a468b81d219f4249d48f071a124a2ddc5bb0d7a4dbc459865101d21b6434a82db0fd6433c06586bf28961d2434595748d2b22cc16b83d10fd64b8c35e936f276e032c074867d0d7e557c4c18bf91e8e2fba2ddc8b301961fac35f86950f961af4085810d0ca2033c07487590b76433c16d8a3105aa1f241e183548b7722cc16b80cb0fd64b8c35f955f0d7a3c7c9b793b701d219f44c18bf30b7631d42214983933a24f4171916d0976459a459c8b30225233e16793de9167233c074867d1306245a142c8b320c909fe0a2827f050a394a4c1c7eb25c61af430f894d93360b72467c6bd0c3e03a482f477b96ee05122ddc53708f6253229bcb51238107f6a4892ab013a15e43e4903f25f206ba0d3c1fd034d144e8e58487238103a60748bb70a261d942dd4513999203a20fed54707b20f4c60b41a797262e0c5c2419f93ea12bc50840e9a8ea300435e8a4701d2067c06886530c9a0ab49cb82db219e4edc3b285790af6069c16885130bde1dec37f85172a61069e2bd8ac729de53e42f1867919c2153479e8a2d150103a61e8834b067e0d3435e8a47055a067c3b289731802032c06785790df627e49db80c3015607f4074857b01a2233c56681a683fb032c06785790df615ec0688755137a07f41048982834f300435e93b70196033c37d87650c6a03440cf85630ab616b40d387550c56136429b4a47aa221af2505ca0b1126071410e9442834b06943aa49f985621d945e749d9843a074a4b9c97313b227e43448a4694c7312c5918c39184254a45c641d38fae074a505c3091925224e5cd830917191d1e6a68bc91a0e224c3a348cfaa5e233a502c1a917b926c666786891b05) (ReplayFast.packedGroup 6 0x82418341d782620cf2094c12929ad07361118ccc838f056c4f841b9810e3f7a0d6c68113d5067e0cf89251a3a0f5c66c40e9837203a20cfc92507b20f4c678417587d24dea074d287097e41b205fc169017d019604584d280c7075c0e68214803f027c02e8065082e03a4208801f297201a402187cb00c603ec27040e9803e52e4034809f008601943e58063082a104402e80e904fe3acc9bc905309c62712074c0651ca6007ca5c80691d76027c0a287cb082a104402e80fb07521cdc074861f1d8e0a0c27c40e99ca6030c1138181015611ec0208eb1069e3b3c36693410a5e3b0404bc2591d7d01960cf801f013e0434a5c87c9038e2bdc2a8809f012e528c04b81ad003e027ca5c806900ba05d41f1801f00862194a5c80651a4a027c0cf810d0f92071c9bc80e90d2905d64e981ac812f05d43b2809f003e01740d694b9033e04340ba94b300d21f240e383e3012d06b60cf801f013e0434a5c87c9038e2bdc2968065008601a402e8865255606b41028737296615c43848d2503fa19741788a49085f13b4277880e85e34de48e0910522a2470c8e786db0082225c9a087f50d96131c8e391c50b2214aa0fecd3726f207f2102c1ad033e007c04f810d29721f240e38af70a5a010c034805d10ca198469b81fd2946224a0fec933238106b60ba8765003e52e4021809f033e04340ba87c9038e01a457b8737069e4c8c1a0852d009e2194a488d3701d21b542c784a9098a119c44f911082eb067c00f94b900ca027c1a5810d0f92071c57b806902ea10bc3da92ee833f067c00f809f021a07f40d694b304090a7e2769094840b007c04f94b900d2187c02e83e30409067e00f81ad0c3e067c7d1801f297201a45e3419f803e06b430f809f00ba3e8c8f6801f008621944674097813e007c02e804310ca2fa4782809705e20b5c0cf8c2f2a924b0a0d6c1fd003e027ca5c80650086219495581ad0eca1d64692805d0cba293a0d6c01f013e07f408694b3003e52e4034809f03fa06b414f805d07c72f4c276948b136d0a7e04f801f021a52cc102c09f003e0174021886517d20bc44df91ec835b07f400f809f021a52e43e4809f003e52e40328069021a01740218865255606b432e87650eb2349452741ad80ba34dc0d6829f23d906b669b80d100ba0dfc0d694b303ed06b602e80c3165a35245e485830fc2157c71481ad19c507f610281fd003e027c08694b900ca01a402183e30af21cd46ee41fd840a027c00f810d00860f8c04f801f01a2214402e8661021a52e43e48069008615e439a81fd035a157c5e989f48e6b1ed439a8a2293eb027c00f94b900d201740218865035a157c05f819f23d92146102809f003e043402183e3003e010c04f94b900d2019410280d1021a1f241cb8a230f6a1edc85481fd00c61b540d680be840b08144fa801f0086027c02e94b900ca01a407d92ab292237743e2806310a213824fac20513a705d404f801f01a2017433094b900d2043402188650af2499c48b8ab117d2274c04b87c503f9081604f801f00ba1984a5c806500d203ec0218865040a05d414f8ddd0f8a13e20bac09f003e03440ba4205803e52e4034809f00ba198469b889301a2010c43285790af605d42ae852d2382472c8a891c3215a081498b41758af2007ca5c8069013e0434021886529220ea4a2b88a7066205d2450c4f3158d119e8ed915323ce46d430e84671142536204bc01f00860b2c04b46cfa19e076436749bf948212c44fa4985882a04c4a394139827215d209ac181026304c409a4933853e208645d91048ecf1f1c3dd8766894b19e425247939c96178c40e43e3882211bc7a1891d07c61ed40fe47518cf212aa260d1e1240a130482c46a197ee2c9233cc673137d19d62279045095614ec2cc458f8ce619dc3a845258b0e14922c2c58517461a84247450789a2133ca458201041a24ca216c6790cea1d5a04ed4670a0d007e5188047013a0194a6d85d3003e027c95588652922539c2c7861f10421e4c28389851e0a519c3e287b727563774165876706fe4aec5e9842c946328c4a488a438a0e0b7451ac67b20c928c6249813f1425288e1d48815269d28863f287a094270b74a45899a94232d5c2bf4a0b95a253e20b1c16329150f0e1e18805900a0cf242bc2cf10ad27e6200899893cf1cac28c442d9a1235446a4842d19c927961a582de928f0c644a349db946a2fd24e9d491255621445f4457f811615fca7c47938f26257a4e8c7bf0dca1f024e2cb21180e0e0c60d49a187b233524b9d1c1215a14c48e34947862e2b4a492cbb117b60f545de48cfa2b2480c1419110918b232446248cd86262faa186c8cd061a0c6455648cd96020c2c64b48c991920c3418c8aaa919332541858afe918b2b9462648b58f821352459c7610609224e526951e910751fc3ca485990b20f6464b8309189d2166aa983091739215e13685ee9043017404f481587e60ea23ffc05511911fa6a8489a08f7300fc46647a9a99621623c4c5d310ad117e1c8845e8ef71b143c447458d8a1d1213fc27f0ef51dae10f931c87cf1fa41f346db808252da362ce4f088114a62c385410ba612ac01185d50a511a2e12687b888bb10e422e467d87ae51da337c3d728b91466a87876a84b7433c12d44db8a7a5452221c61711890f2e1c98ad681f303e410a436f8976)))) (q (q (ReplayFast.packedGroup 6 0x4f849e6802d0d3e557c50085190b3611e490390b52222465c6de91f488f3017463d80e3049a03ec23c8ba19e8e2aec9f386b50bbd2ceeab9833da6c62cec19e8f3b11761e748ed449580ba12525cec7bf05ae4f82300c3a506ce1e9430090a897371ac41904b99a89a0c825a5c05d0b0513462688d2a92bf1edc3df879e81cf257c0738b4a916b174c45a4b97ab0204ea526c725149921be0a28ef51dba3d8c7c0836110dd139e2738d16941b28349a24b93847a01cc0164abba056451c94a879d2559139e68784e71a3128663ac866085330a6455d456f943215ba3dec08b05b91cf616b83528d932f2c2798bc88c031ed43de86c92875044602e811088fb180439e41118222160a151c78f08f90a7e54082a284530a7c8f640bd842a04c405e41ab835608a259fc1ab167e08845694b719f4a22ec5954b53a3ca22ec88a48cf8432233a1becc1517da0c4c54442d185a20b6a07cc4410e3603e41be4b3f835608a45a947fb90ca1fea319c79f0c660f8a548d40309d5272659f901492572a444958fc104fa3f42392c725202508a611489c895ff24b42cb49dda79e27741804a2da3ce42bc8da8c8b2211146e7018b0a8a3316c428d8a2c85472f0c814426f84de14620a8c151039d040e5c9810285330a8c81482991f8d263e2fc8b9885130ddc4c74009851200222c1cbd30b050f0e6d88afe817b02f41e149e78736279a459c6c51165294e0358b708f131b143c449598482256250ac44100ba294a4c6c44100ba26324f6c44100ba27b24efc44100ba285238ec7d50e3904be014812e908f08f44234729847a1ca23adc6070eb5263e39589de879308f44c742e787920b9a37bc7e50ded055e0ab815100592e4e08481051f3d2e3627a938a90cb0894432472f8bba1cbca934b898ec20c0a5c1d47f04d61f142034b1786262afa0e7c24d028a073a50cc7b514312b2658b8bfd07222fba547d11b113e48a236ac6d522352a0e1668a8e931326246298ac907a62a0a5bcc2110f9622a25bbc31b1b09146e011813b0a3612aa07ac4d3206203d227bce2d09ed1e6e3cd8bd7189d040e7f5810320b12dc617d8270955f098c5574b6184c61e525a8c79504f128c600a92548acf28c42b391370bea44ca59dd1e31176444a59bc0cb141d2c9e1d2802496470f645cb88e296431c6458ac16524e92ad61668ab4803300643bb94f896030e9400f49ef87ea285418889ee95ff110415c80ba95f726e4055413f827e4394a33802495ef47ccac88ff0884f109c3f84aeb8eaa01d42bc4ae58e8a39d24b3c961056d241648289668e8b4f343a24473aae203cc07b84728e8b1d14ad085d121c12b4688b915f05023fc2283d4f90a0d2b1e59d94f8956b03bc17f4aaf85fa1e52547c263005929a618c8a6895030a8414a8fc689ef4afc27b84f315b929ce879889f22a523364668c0a94d32e741858b8e8e871f6c3a14a6586320c2c6474a579a1a35441888c7c8e4b0a8414a8fc0867b0cf47f14265847e099417e8724949b44248f1829b1fc5160e2c184f31a6920fe1268145107d25864b090309493441c8eb8fe123a60ca402b8e82936326c45bc44d1ab063602267c7e1028103d626884cf01ea50ca07cc93506e203e24d0cb3101022fe23a2d3cd2b421d14abe82fe909709340a2439f856e0e7c42548c181de0c0a236d11124060a6c7f543ab918211b44d083ab07ae2302471cd091aa20f645e548a18d1a238a1f6c8a116e103c607883ec948f01ac26a4a458f6a3402511ca2314d9290638d837c9463159c30185f9251911b62368d0c944f345c5ea83d91ad9196e008865a94472a641eb8a8894331ef43e287c70b7d28461c78b1493eb018c2d842a3852e0a8c8a249f19f6a4a6c9388485251926be02e844107691c8e46e94008b9f454c0f891da87c71c8c3cf425b8fce096c35f42078fce26ba0f0cc19186230146198b870b9e30aa05cc0b903c1061e0c38afb1f81061e23d84891f8500860108187040d0f2e1e583e2935f017422089ae93af330c1c18d1a93a70e2c1c88ca8905720ac98346d98db21af2407cd0d16c60e0c65d417793ae2a2a03ac17700e91b6636c805d0fd6195c971828b101d27160418b1c93570ce41f483548db30acc24e86d91356245a4e0c0c114211b6636c86bc937f076ca00497195162a4c60f8a988db326fc4b8857924ce0f4431a849d00ba1b641598f99151606ac5458a97144e2a1a4dfc97105bd01d607a807492e30acc42d8e8f093a01742bd8579297e1a541b785391be24ca499685a10d324b8c11980530f7615ac2298214926728646834021a46a00847fa46dd89e213b454943578dba23ec1ab49258a9a16c2319c7bd0c65233e10d8a6490cb08a410f8a5488d715342a5835c850b0a1423543cb90ca0e341e5486594be0e3c534485186aa372c1ae446b88d62a3241fc14f039d20860088476901f2a3c4b88a928feb452c123436f86de4d1c91b41af803a06ba062cf97018a3fa23e6c15906b91cd60db83748dab22ec914458fa9164b02295d59d051513e6a01876a8523135407a93ec85170a2c36c82911f75138e3e685ee89c327041bd44c7951a13d4616438987122c7a233c387072632e21f1ca57152e0e445454389980a0e2c618433d91763ef2183c627107d0bc641091c0840b2cdc1c48b60835f006c0d7893483fb) (ReplayFast.packedGroup 6 0x46f4082810920ba3fcc025809881c312ec90b408f811e3fcc00f80e5244a46f491386b1011e3fcc88c8295047a3b9c35e80e124321204746877915be417459b90c281c3023c7f982ab01ca48948de92270d62019c88c82950bf218c423b92f725fe39d2047c0e5244a123403b822d01ca0af4032837f223248948de832910621fdc41b8807006a0a54047922701c21ac42e486130b8a148424f8adc845b44640729225237a1e7490c83291066218414a903105c22e6c91340e581ca073e82e84bf244d039620d81cf237a0c7c116921900ae489c88c82930bfe334407d93b7242e22ec25a852d243648840ef80e50572133440e85e30e7508b603981cf0c4e11dc11682ad08b10c7e0e7831f24321b3c156822da06208b486f82d706051b3e18f921900e6189c23b81cf08b34bdc16b8ae4863f11fc18f41cf839e0d6a20dcff3055e007a0e7d227039e0c7e9db9216839f0c7c1aa82ad2aaa4fb402e801d096a073c06d921a863f0c7c1568354863f0c7c7f9889b06a90c7e22c82e1223201042ff9211237a0a4c12388330cc22184354805d063e106c367920e890b17e414d8329090a239a3bcc5f911ce39da3b9c48319a11c8e0db92f715c91c2e014809e8dd70aac00f46cf907e0d2c39144e38c0e1d642a584e30dd51ace36785a50d651b3e20287df0d67096c4fc857a8d2b433c42246778cee0324305854f0cdd19de20282df080a55aca0a464f92be278212dc25b080a1acc1f1956b0af50f8e86787e50c9e19541f1425b84b6286433b46798f6a256a33bc0c9080a1e940ed825b0cc21d941ae4675a6ae0ea2271c7990f2e23ec271466f81a64b5a31fc415069e2bbc36c425b880a096a300c34f0db1170e02e938f0b3b027c36c45218bfe1fd228ec609271d12de226844f0ba22082250c2b5003d10c613d801f0425108e21d88ca86f71a94269808b06050cee495848908f6061c5b993ac851327cc1444255862e0e34211419d8126007a0c5c01f022504ee00f8116826b08942e1818a81cf104420a89168053007c04a80e70caa4b54014412f896e09546ff40bb8c06181491c40299696039c3ac833b0186039c00f8093005204bc3e58b790156119405d86cf0ae2128a097c01f012a039c5f0833b0052193c0869309012600b402e812f259a27ba097c05d13fa433c1e893870ee500a619d810d018603b409a801f01da024c19d810d0046030c09780e7012a1954014837b08ca128c37d88f9091e10c40ce814f027510c6073875f003e024c076810d004600a4061812f0e6e0ac421887c3044e02ac372859d094225ec4374431803e024c0868029012a085433c85aa86f71f1440b89d08677007c0738655012602541bd802300521d6421887c10a420cec28e452180521f043e285730a420cec4e84431803e039c4a9837b0052008c24784310bc622b43bc84aa8863254c247859d0cee22b21bdd01b003e1bbc16e80c120c9039e02e858301ce187c02e85890a8e007c1578093012a0ac4a3380ed06f6128c4d68025091e16ac82f869501861d540b98afb2b5d0dee26a80251359039e00f82af012a0ac45a580ed01ce561c26a87c50f6e3d0c300840706f602dca9140e7969603b400f82af28ce01742c4854701260ac42518baf0c021044073823108621d543db8173091e37b4994460180ba28ac277870a8bbf1edc3d1459b9cea291c13c4497892e51e4493456798222e1c546866f186515965978a61061e2d3228ccc23165a311a262cb53092b504c8f243c594521eba032c3a500c90dce3da8b7a80eb17041b9895c80cb01944f28495055a01941e2857b0196433c0e3805d00ea15e224ac06506820f142bd944b056e0b6c06590cf009201740a98b93150618fc2328582878b0d2c032c0650eca0f12219c6251bb90f1621983c505bd10ce03283c500ba0b6c2a390cf055a0d6c5a5946729de0cdc57543c582260cfc03282ad00ba0e942c4952528960e9402e8579137a1d5403ac0750b050cf602e8b5f09e62d72071c56525a9019619e80e3067e1e941b3859f07320adca9286012b4225840328ae481c70cf4219833f07420e941cc89670226032c15b824d289609040f7940f00ba0b6c3f880e307da0b441e2868b067217bc3068b4b0cea561a071c9692586038c2628465004a2922071c05d18f6038ca40953f0bbd10ce08982b704c60934779833f064e09041d083a5073201743aa833707da0174961849509da360467c8ccb17be35fc2198b7488f333046b7868916d50cf61ad83d107420e941cc827b01f60adc1ff8401049a11e44b085190b6214b42a485671c360cf45b884948a330adc23c896106b609341e883a1074a0e6413d80fb0b36159c70d84950a322cea2cdc2b708f2258408980cb06b610041ff83e92896503c1e883a50b3626c450092f90abd28064b0811301f652ac2e9932d157612c48fa49b186b60f4415b944b07d20ffc2008113019611e42cd8961049a0e841d2839906fe26c4232947b0abd26c602e80fb01c631ec57f8b2d27ce26c455d86810bbd166e4b0824d07420e941cc837f00ba03ec012846501c631ec2cd8aff0a763d1c55d956313621ad4a948fc48b37017463d80e301f62e8228ccfa51f622caca998c7088f30d6c08982d701960adc11e952508020ffc1f4944b281e0f441d083a507320dfc1708263173a)) (q (ReplayFast.packedGroup 6 0x95a21cc3650872112c226907f0a52421221cc54921090d9625886d481c73e8c37985ff046a1b5425c84b50cd210e4942908500965054434852d0a76153c97690e725464abc01e88f706ca1b2c417849b105a22dc3f9850f009e157423080e32525002ea78800b01111bce8a286d5096a44cc36a84b9096a3e8c82787388dc321dc04446d594761b54a0a8a3b0a924a721b2c3650a011b5625f8a7a8da3003450745818e0a16021bbc3770621057621d815c8bef17dc58442558446095200cc419003106ae0d58b3e8d9f087c467464784ee177411e85d1171209c2311c0290c450e7e1cf82bc8c7f16d438e454588322162132c41704c90aa600682a888d309ec534423f847e2812168c23f10ad0a16142805d00322f146844019850a017400c8a5705a211a45f283912ab23d649b493488033275400c828500ba033c2008be90c8e18fc2b280650a890066142805d019e10045f48469004a27bc049810b05b6006445485828c8f558431fc70f0af611a62348705050a01742348be90b030e9420082b88acb03440644469850a01742b280cb019e295caac84690dce18fc16889ef17d20c442c08f470d02425a2b2c28500ba295c31f84690dce556416882df07d23a14279876d19c911a6142805d14ae556431f82d1044627bc5f483a508d20ffc1f484f319ca2f2c3b681950aca191c84b8381064e548c259464789fe4f6c4ec456580ba030c06780cb0622425ca2184fe88d30a1402e8be9074a18fc168827b13de11a41ae812d1eb20b7c06780cb29ae1bbc188852d0376159231fc2851eb20a1402e8b2314ad159636a909707063152188c72b10010b46597831116bd0a1658382850c8e2c1c36787e712d640d482a86d1061e2b8c1688a772a7a1592168c2d10d9e25ac368830f0f6a0a1481a844107fe33d446e80d3100225547a342d1960e1b3c3f3896b0da20c3c571828508820f441ec83d514ee2b04a9582d10c7d1b464b5903509ea2a82367cb07050a1ac647086be8cdf1daca018cd48c8f110432b83a5076918fe35e89e90c9a17ba2e3c2252639171602e8e7a8b5353f449345698ad211ca2a2c46b162113fe64c88951a91120e5ae8a6109fe2d7a1f8c2df07e20b7223fd4670c62522a1d6d0f1075a12ec86e446384f6007a1d6c463075a411a231c4bf21e111663b28358875b012c82290ea84b309340a28db100d601bc4b742378cae15ea0abc1570af5060e37d856e83034a1c815847f252905de8d78fdb08fe46a20aec23b1d0d04a666283831a39046e0ed87a481b7153423140af8ede2e4204bc8cd150d023e5e08b7714e9003600681db011e1004492408f801a09640a2809710d2089c0618183015e20d44798605008200340ed8181011e036c08d80091e2608dc1d68eaf29f63e3c25a8f608237181429780b527f1036e0a2809710d2089c0c180af105e046478380c310d2060476d808f1ee200340ed87c30f76082c024854d02ba046c48d83ad1d4253ec3cf90d0812f00344348227011e036c767852f012d036e4348183011e3b3c061886903023ac400681db10d2089c02080db28da20d447987f9016b1e14492400d9d8202d4434818305ae05144348227015e20bc003804101b6030c0c0808f1f023b7475182e31ef60d2c3358ef5058e0d8400685c6816b023c05a8f091f021eec3e187a1082e104409489050f1e3dea094c0d11e121eec3e187a1082610441f640db84f6007c31e40b58f961eec35d80b5028a093420a84110e162d64a8886d8816b09ec02e93b7044e060c50d882f000e036c02e8145025212d47bd8ecb137e02d462b8eaa825305147ad8f511d7a26fc05180b51d3e0b8c72640db81b653ec0ec82da811f171404783510251023e1a785a91df2395c0a28dbf1d66023c3c04129869215142d48129069e05dc37087c308261eec3e384170822039c28287070e12069c0ed866f003e18fc04d8ec082ef1b840a28415082239647878ee91da6185c59a817706c2263c58c8083013e3702094c5450906039c384834f0b521f1c28283510dc203ec0a28413082203440d381290ab239644d184591b81120e1a885a90a8a0d3c37080fb0826104477c8ee901a2069c2ac870f044e04a4241848b1b7d17162a2801e8b5315143e187bb082e1c2c5ac87590c7e19822a2cf4b069e52340a244a18bf223b44da4129821a042c094884b094113362a8944880cf019c250449f81d604ea242c4732915120e0a28e571b7e116684f88088837019415e43e3866a1cba1dbc94715f10c7e3658da285730f8c4cc422d8e0a1f942d441cf8a6a24c20a6c297029905be3038daa8293012c368410585b60d7c39b881481c31b2c090880b11e64fe40a486f30fa206140b74047876e0cba004d119008e459402f92250506489c323805f244a011c91391bd22ca20bc003883b001212c48d080e12435017e02f852d020a4e9c90b41058976489a02fd1bd00be011c8b29119020a485c30287ff097a3fcc82e80290a89041630493b9039d017e88c804722ca486402f91bd04fa041490b861f1fe60424241930e820b11ec45d40e582121dca070c9c107d22b1a047c617015e20c43fb882f1076181413e848b16863a74404404781ca48948de80470d62489a023d22701c244640729225020a48642428ff3008e019ca7b808e820b0384039808f01f6) (q (ReplayFast.packedGroup 6 0x13cc5ea8d6d035a33b2273cc8300ba13cc64244e380ba00a4032866082c3281c27186831a2e31a47ac8bbd09ce1a949e693ff057e336428d81611a39146e200822c89cf281c271868300ba139a288c0eb04c20e649b088b905fe00a450144e39a36198c64341d7856e258415e417f82fe061468f400d801a075a05cc00d0171137600684e280eb003403a40f9801a03e205ec00d0179129600689f4873f00341cf4475801a25ba1abc00d06ad06be00681ae88c300343a84131801a04c2031c00d00c510b6006842c88bb0034252445b801a2fea22cc00d0b7d10de0068474886700343ab4417801a24d220ac00d108d057e006815e88270034ad74411801a240a1e6c00d11f50ec60068e0e870b00346f6431d801a0c72099c00d02650d8e00687c886c300343a74323801a1c9a17ec00d0b8108560068214854701743f592e31a0a3f72007c00d05fa003a015c9f1054600aa137c62f04dd0bbe00688ac85b317142c142c98da2007a15dc0ed0275008e00980230405082e009820a85530fa4097429180ba1a9477e8a0300520ad2113c3a5044d0a360ca8283911a2224439887b15d20daa13fc8d31036234443d8c450f5d092638685ee825f03ac362812e844f003407582ff04c64f8434f86a30d8a22ac16e8ae7019e1d5440b89b2842303ac362944f04c2261416688b90dde280a107c83f19e9082e0118ab482830874204876d2a0a05049ca836310c5080e5b087a883e319840ee413588b613aa070c76b11aa241c34688d711a216d43ec838b06461c640b28e6f267e533c96d80e1026a185c31b87690761069e00690cf0da2042c08681a6828b0e941f4814483bb09ec00f8fec83a71a64a458290836318249dc82de834f1bbc098835a834b00a40894199a4da17da0a4c7090f990516867872b06ea2bcc55c82690e0e1be44e3412f85960c0c17f82630f7e0b640d283cc821f1db43eb810f06fe074a087d4c70b72244c09e887b17660d62073c09f26e5038620788a081bb03744e98b39070a1ae206ec9d716d902ae2ff85f9241100560508d2d0a35003600682110406037400a81150f9639e45a588a92b6a4c0c9dc40158f9600543dd86bf001a0514126821101560adc4b184d5258102ae3e580150f761afc0068145049a083c3e3860901560acc3b284330cb102ae30f800c802b03840558411082e026c154800d0f86104c3e587bb082a1aec16e860925ba2d6400980151286201406e800d0a9e1162070c211040604ea06ec0ab001a105c20880e101ba026c00f9415266d037606e800d028a0934a2482b681c3269406ed3a7001902ae0a28e5301560a0c0978ec681570374767800d29ce0384073873701563acc0a2824d082a104415b83a881cf02ac75980dd1d9e039c00640e181563acc06e8ecf001a0384073c34d02920b7a070c1451d8e185c72985f901ce38840558eb301ba3b3c1a18eb1007a092441887f70c8220bc41d811f001a182c126821104061044a7394af0eba36e415b810f1bde01545a189a7184a2a5c02c8e7281bb394c0738e21007a00340a280dd1d8e185c0708ebf2a023ac43668ec11d9627fc2308ebc81c3051472980dd1d8e0a0c0738e21007a092441b880d105e22dc00686cb0a66155c28892f50f0a15f40d885af1d81037672980e71c42180c01e80ab1d66051431a812f2a26252c6dc882f106a20ec45b88f301ba3ac4a808ebf0d9604842998557063e143ca7887d101c216a40f840dd9ca6039c710812f129620d44798837101a20bc45b8119107605140558eb32a2636e402a86350c0600f46c8811f0d9a3aa40d38ebf0a66155c0ae851129d24bd418f94f10fa20664070821909ba037416441a7828a02ac75995131b72015472980e71c4204bc4a5882f001a1824301803d0826105c29d950b25ae37bc008845d29da3af475d94f9086e016474a412f801a187c31e40e790d20032055c00d06fe02ac76380e701563b1c0978ecf001a0dfc5ac8e210e6e0514729827f0c06252c4178835023223cc18f8ebf2a0256f4758412f81563b1c3ac80ab1d8e00341bf80e7828a0934073861f056502ae1bf800d028a093420982030416104431a828d025e3ac405581dd068e0ad475a878d034e1c1407341dd8c6a04bc75880ab1c42540475f8ecf0bea1d0418f8901107217f472940ab86fe05141268349056a02aa097c00d025e15640a28361051a18d41bf824d082a3b3c3b38741056a3032097c14506c20c9c1bf812f03ba0d62097ce21028a0a3431a837f025d0776a73800c825f093420a82bb03ba36e2006c12f01860032097c2270826105c56d812e81571d9c073400d801a02aa11ec05d0b39073e3cb87990d15037e11e87490d361cbc1dc40a98ac6037a013c5fb0d9a00cc01381cf22761e2c3c388970152226211dc0570c3a0a1c30d40df8a721494011852281531ee446d821902323b440ca8ea90d9a047c11d8535007e10d406f83bf0cd620b402884dd0c221792028c05101521fca06fc719081a059408f823b007e10d443f888110fa21cc48381fb11ca2d0499f80df0c221aac33382ef0d251c76070850e89bb1374486933e88fb31cc613830b15b1009e23e80268de710dc47446d5996e0bdc67245298736349225cc7150ba234c224dc8f3125110e625f843888c314a42a092d7002600543c942578bfe) (ReplayFast.packedGroup 6 0x14e402e857900a639ea031c85b046e14e432b80630b8a1a64029857880c7028442d82370a96018c3f3825f25c6117449e40638c9a028411b806325c61fbc34c8fb31d1e14e402e815b03920374045893c8393017429c8e8f1f661a6497187ef0b5a056e2d083db08a608cc2c6821480c719340508fb300ba4dc4aa780631b62124a031c47500c60b7a0abc00d0b4d043e4a5883511e620dc406882f116e180c09086cb0aae143c97a8561063d040e09086cb2182143a050c05d0bda208c9db8e7b00ba1104415815325c61fbc02e810302ae056c57e82df05ba0f4415f8cf507d229f456180a1021e50740ca93d91101056e9ce822b09da2b8c16f8cf507d229dc13f8ac082af017456984ed1595054e42d81d5055e0ac4329865700ba3b9451881530086188c2bd857903b214fc28b8a4e82a7195c02e82dd10b6194c2bd857902a6055c0ad906505ba075415786530c9a4e141b983c1158d056e29c8515011604da0abc715207e410a0a9c6570d62187c24940bda35a469c29990a68173195c32995990c9a0174220857b0af214fc2a9849d017201240a8823302ae054c05e87ad1b622d4205ec15300920d1446e82db038e2abc03580bc82af0124133817925ee10444ac40b98af614fc2bc89b908820b7c16e80b904663e2c0ad815307d22abc13c94f90b2a06ba05cc1c903a2055c20b80b9059a2e7c13c41578392074420b815683ab075495a854b0aa614f402e87590c0e0b7c16d88dd19f6223c5188a4b123e15e20eac05d03aa3b941ff8cfa83b340fc4a041d5a56a152ca7380e8839f445425d910883971d643488547109e13720d6cb77211505fe1498287211d053e02e84410e91050617083f50ec100e601c817e827300e40a040278072009a07cc03907c103be01c882481a700e40fd40cd80721ff2064c03911bd01d603a8a25221101d6020803d215d0036359800d02721e5c3cc85a50b4603e412d84050aca11041fe82df11ba034c0ed81cb00ea032406685d10bb61774228809b0e9607e44588a5d06861cc45cb40cd819204e420282df0396076c06982db11ba00343cb856508820ff40d68a5d08ea0334167814f01dd03361fe80c90aca03e412d86bd0135032620282db001a04e43cb879906fe03e412d86e70aca0ff406480cd035a00944f082fd15ea115438987431216235c9ce8b8c835b10b437b40cd8192101446e856508820b7c06981390396075412d8075056e0d8c01682db0bb60cdc16a40c984b601d415b8139080a0b7c0ed80d305b600343cb87990b4a168c2b28441059e03242e885dd0d4611641a195810199032609c8565001a101416d82cf0f2e1d2c46e844105be034c0e581d506c600b40ed85a5019208340a7c1e3049103262208363064615d203ac139080a0b7c0ea81cb01a60b6c46e800d0f2e1e6407c825b0aca073c12c807505f60a44064407584ea259403a839f004904e612d84050bbe2784a1d837f01f20034373856508820ff437e87050e1a0d3c1a182df11ba25e40698139148222cc31c809b15ea115438c82b70fb606ac4018077162904e6202800d0686538c1a7897905b6096c2ef89e10aca0ff409c94f912c2135c96041398e1a1c1437e813881f3101400683fd0d6603e416d8df50116177c3ba866d08661c341a7834312f215fc4e08139852206b208dd2050976478207cc6771279003600686b281e325641e7400d801a33fc993400d874a0032066c77b0e02080a064c2fb082901b620b8276801b0324069800d0806096c327400d8806046c1ad932703aa03c4036856507fa19dc12d82db1ca203e406689870eee04e400640cd87fa100c03680f1264e159416d825b019a110452e84750273294c0ee8c4081f317744c583a881e301b420180f103b6053c0ac83550ee228842bd40f188060d72036c4030aca11040ec836100da0d74058840303b60554522806b080d01b61b081d90162080410484030aca110403681db029e0d044138a4501e203e2036c39b06c2076405882010412100c2b2844106b6079419985a30b4a00b4036813886c3076410682010412100c024948303ca14a467f41d98aca110406680d3264e1c6c23a411b83b2046a19bc33729c5045608a80ed1695095e36582570a1d0bfe30383cd0bdd0b464528c21061631b2072c3ff0d2902f603782670179015e02b80e4855312fc2589074845b0d84a5f40dd9f0e0b7203fc9db00fe0b8406e419f8b6247220b0c63503b9037606e819f02c106b616883a8833f03ac00f8ef1080208b42bd416182c20aa407580dd003e3bc40cf841900ba13cc5b5838d1751067e0cf841900ba35ac5b48a27062e0e342d891d507d206b2154c0dd187201742798c3a833f08ac1118b6881bb139c0b0841901ba0f4409780eb1eb2067c16f8cdb0196033c1488b11034e0ab420d42918e1a1bf43bd412981d622e414882fe81bb139c0b0805d0a220aa47ac8129133e336c15f824d0b02106456680dd08f2326428d84f316d1146e28d8cc32a7e32fa28dc1650d1233bc1468bd882533d64273851102c2106402e81290c522ea2094c16109ce3d6420c8acd0552144428d852302c21f849df938711a2234c40d88f5025225b45b78b39161e2d1c31f86ad13d504a620c838302522e9c13f8c9e8a4716ec5b4451b9eb2106456682a9035b1f8464c888b11ea))))) (q (q (q (ReplayFast.packedGroup 6 0x252c231902a8077048421d9147007608d40db81e523160a3c8158055129620bc45b80590fe614048d880a70afa022c94f41fb8ac614ec25b4069806217b495891472892133425c81e50a5a43a4952855d122100c601880c500d207e635e84f680d301a408480310a92154429685ed03f2157425f904d20824224090803d04ad07e6034811303cb536c2e88ba280d300c406286bd277217442ec85d3009615242a8853b0bda0794258806883cb13dc00f82292896273c14c807320624b3c86f933d02e21e52034c4f705b23ecc20d80691746079420985ab0ae21a9401291f483d31b7426341e59f6601a476c84f7082616ac2474109806203142a4853b0bda07940f491410d7a47ec35a92a3204a0a542468109185e106c56f41e9a77217447d985d90ba6012c2a4853b00d2007c5d18ed90ae2258c0858413021a0f1c0b485ab06f6123c73a813f23f5079601885490a7607ea062c6090c4a4b740f180110ae253aa018c5ed282a1134227844b118655bc9d39449006217442f880111f6611dc2b181e903f203140f281fb897e41f20fcc4bf209507960fc81e50d5e12fc8418329106620c447787f70c861724290868505521e1483484cb094907e625f907e818b10e414d8295018907a622593a72892113c008844d0ba211dc2b19415087212340f2c4bf1f39078e32f80050cb1076ea45850683b306dc15941d180860b7a0e4c27f0ed5034e0ca80d311020efa0d9c40d0812102c64d4191852a17e4475418596521a04592416f830a05bc86241858976433200cc321064a0b8400c41818c4a054a0b7d0cd097e43247d1903682a705bc00281b2829b0334478414b872e0fea0a3c7651301038e07194ba823b14d48f1410f8d7a037e002837f01be0ffc0878147003e047436c94830c0e170a06fc14b029a052c328837f000a007c08e86d900ba11043a4833501bd05363f58e8f1079052e32887eb028e0dfc002801f023a1b64313805d088209cc1dc8307059e0ffc1ab85ee828f001400f837f023a083c36c411d96b2208c9db81e8821f0dfc48e891681df511c0774107800a1af206ec2d1129e2a4a05cc005056d028632381dc81130194159405f84d6279a029c81505b5002e17e885508c1001602f80050112181400582ad00a602840a982370a5a046c8c587ff2055002e005808980be014c8a3400b801609ec0028a1b106e201c020815301421b64029805f21d240ac927814d030a4a940f6818112424a52005c00b0142054c05c86008017001400580530976451a02fc4bb0009002e00284bb01422834002805302a6195c13d800b240a43a481592b10172017c8c592a500aa14bc7b6405f8a7e15ea005c6570af6001413d852d1176014c050813d0ab6054c00585630301002e32b8578800b0284044805301424a1c00582370a7a09ec326800b0392037401e8005046e0d0c29685ff1cee20dc406882f0232014c050865300ba1104354805f069a1bfc0a585ef0cca148493e921524b61b4c5c0405f8686484a005c053014244c4002800b0a5a0d9a005c0dd04f602845068e77106623bc41a882f116e20ec01e8005055a076402981530d524044005867f021e45c492d805f04760b5c8d4405f80a602849448a0d0cae18d493581d124fa158c2bc400b81ba09ec0508a0d1cee20d4479803d000a0ab4329864d00ba110435485210b9a1994334866b0dea17bc93d91ad016e2d5c16b8ac7067215fa002c053014248cc02980a1226202840a38a0d02a61b640ec80dd027a014c13d9011000a24bc0f6805724d5001606e86a904f6054c0508053028e283473b9011030a20dc40681d90186194c32680051966048493e40059cee20cc477883510f223cc41b880d007a0614659855500160e54002811d0322041c07f80cd1032017c33f810f0381017e29085cd0cca1bd4a66805e828f014c0a38401040d051e02980a1046e14b40a385ff2261051e02980a12466014c05091310cae194c26d80dd00a602840a9827b202249f40c2814683b3014c05091e08393014c0509130821f1a1494440dd81420374087805321ad043e05081530cae017405c86d90af60d2c46e836c81bb0284044c05301d1018e25a910c80a7028406e8089226a2d9403180a1011208dc32680531f66195c35887e70fde2384747805d0391022606e82370a9a02840a98089020700d4871408981ba19340298fb30cae018c35887e7014208dc2a58a0d0a721534296827b048e20bc45b8089251e0eb494181210af21574286857d0962172c087927a8113195c0a980a1046e14b42a685390a96018c35880dd04f62834123882f116e040c41988610c9a014c7d984570fce194c35481d921aa436c08483250d960424123882f116e18d425894e121a6076c2ae845f29d6013c04441db8a1615f425f810f2075076613d82471066218441b880d105e22dc41a863503a24a0408484b106421b8493982e1030a48c4156916f05c6469c9c294f906720dca0e8c6cb02421c72081cfaf201e040c80b40dd80c608dc2a585390a9a14b40a9827b0d52074450d883310c2010445d84bb091213c47db90272066037419241d18c9a014c7d9865700c61ac43f387ef11c20284747823700ba44fc0e4c539207a043c2d08db102b64dc2087c0b70b5a129c265847481bb043c487405380c6195c470885b046e) (ReplayFast.packedGroup 6 0x46445b8861064a0cb405e8dcd1d1653a410e8b5a817b14b4a24834d017902ee02591a6816b0b5c2bf4059a9d221042ae857d159e2e8a00cc10d0126042c01480fb016e09ec021832b056a00b40ab86d102660164025816f0aee39dc419886100322ac427781b70c625684264832125ee0b842cd401982de15dc73b883310c2006435b9235124622ea02cc27b0096144c07140178d8e012c00b802900930d9495084af2515005e025801700920136243848124d212c49374049803e1b1c31a804b002e0434024804d091e542476c80930556042c5f8810d00ba010c06587550fd20e1410a931503520b6c200878300b210da026c01f0d8e18d4025801721ca1a74049810d00920aac0858bf10b0a15ac0268413047e0b6a026c043021a024c08580cb102e18b42c2805d0ac60d34872869d0f7e183437292cd20d501260498ab1056a1614ad0848f09a60f1caa640178d8e012c00b80491276007c0258017009209ec257836f055645d430b84a08093005c00f804b00920aac9224049803e024c085863504f60ad410191f70d6e0a141708bf124f245fc0cc9290802f012c00f84b106de12ec71d82ab04060a14782802305ae4962009c0490042013400b80130022071c0aa89d50b62130202bccd5168a0e0c64e4045a2123ef424591128043011402481130041005600a80570f35008602480110026005c0e3825700420b7c1a2825e80af00e433e8b85171e0c6c53640399512303c18d8c14805f50a41f4873480430124008804504ae078412c856d046e1c8401c8f990022011412b81e104b215b411b80490e4200e400b801302aa013409e80b5005e008491c84892001008600b804d008a095c0f08049002209642b682370e4200e409e801302aa02d4017802101fa0b3c455870506a218944c491dc8043008421e81cb1c4900be0088017002605540f082590ada01240228257046e1c8401c80fd038e00bc02b858e816b2b0453b8acb099e2b7a02bc2cf0ada1cdc239856300ae4484297807f13960acc15e865504c9015e17c84bd20c100be3738011008a095c07c804903c209642b682370e4200e439b801700260554026802f2466447405d92fb106a23cc02b84730ac648c405a86e280af3fd402b922c81fb012416e40f984f608ea01cc01103c209642b680170026055400a8049027a099c01c80fd0636275407f8383175603e466940ff962603e45be40fd883a15b400a80fd14b6299c52a89d514d604e435685b881fb15b400a838314e2275455e80f9a7e619f201cc13d0022005c009815503c209642b68267002a012401c8a7515aa07ec4ea8ad8807304f40088017002605540f082590ada099c00a80391a122d545e08caf010603e201cc2590ada00e427e8ca4807304f40088017002605540f08259009215b413381b30ada005427e8b4d1772065450480f901fe040401c40f982ca0624409881b032a03e407e81bc84cf15b41338abf19ba13f466a426799460c6c4e642598022004c00b81c70af5078612b8011002e004c0aa81c7008a0134024849d0db2096416f89d5068a097c11d959d259e0ed40f0425fa5ee15ca0f0c9170042078212cc0050579095e02489e4826f164c09b42498eca1c7a11dc52b053908de04d82bd0566189c13c422b8d361a5c34c85432abd003e31381bf001e0a12097c05d0d91008e07583d1025e0eac1d293ab05220b7c2718023034e106a109d2cf110640c20fed389059607f2108c72b080d083e27b88431cf5081e2378203846207941d0813b80ba04ec0768da883cb08c413d81e483f71f4c34085b883cb0aec16c41e3a062548426a41c380960b7a0dfc60703c50076312856329da11c400e85270baa1b7c396893f05dd0616a448d4e82d332dc2798cb482af1bbc08581308243189c0f140e3a20a47044b988ba807f00fc01e8f68818b176c2e981e2812323f4108400b8ebe1d34005407d80aa4e9c35e8e2c80d32b845718add159628cc53b40558a92012c01880550c3e0694034800505b207a40e989ce80d3015402581a509ed015602a853b0a92524c025803105b2076c16e40558d7a012c01882d909ee1ef4ac3404b8062012c034944924fe4ee429d85d30bb201f404880552b0e0b62053c8ff09de13646ac8d6316ce35942b08d1281230f0c994801f014e024c0b44069a76e07e403481bb00ba4edc109822880d33e8c0258a3f2ac201f4034804b147e0154032837f276e030c01884452a4a512c053853b012211b45408bc311b1024602e8da900ba06fca4583b10922085c1188a63012217ac9df88d3103622bc26184f3030a2e3c28c8c230a8a070a053c5990b2e1efc05b8465125901f6068805480d3015401893b7009628fc032807d0abe4cec02e80691b5101f62a48157123101a62368a8101c501663b1842680ab4edc0fc403b86ca4ab2019c23500664bec41788370fe6203403e8876806300ec7d1806900aa00c42f68059014e52ec14a9410814f17b402a86bd09ee106c11440598d7a45247e5897d222a13dc7d282a1083630ba01dc03103f6015401d854924fe4114009844b089a174c954902722860ca44198861053642048ff810100b20b8435b832080b30fc41f785b080ab03149d3403b83f600c42f69087228e4ac4952844b0d9614b42a880c521d24ab4090803b0aba143c45f88390652)) (q (ReplayFast.packedGroup 6 0x2adc3a282cf0e5217540c1402f82fe05cc20082ad1cea0ae416f82db018a00bca77417f82e60ab40bf818508020ae416f82db018a0124a77418582fe05cc156862704f201bc20082b90cf242a43d2417f945e05cc1568261156e05fc4278183880221420bfc58102e728bc77f88c70cc2096cab28957080211ac1ae8355025a196c9f680130f2905c681189c882df07542f686d882d734fc2768d6a818f031c0714163853e11b2080c10103d1057636788651439056e3ae806482af0bfc3a981be829f4e3c9b787eb07c6053c41e406b84e201ac0f14155830a2b820a6c4a303b103065858a1116090276060867b013904d601484f68247311c0808a9509f630ba047c7d1043204d203bc077011d03f60af87108193011c69b4077835a29fa033d2c518ca0c3c562404780c2386c03b8941008e019c70d407785ba0b7c1f481db1335018670d8d37003e024c023832b00c207bc4f182b50012548c16f8a13019212cc1a3864900ed0326aa6807788ca2532030cd371c36007c023832b012607bc4f180610013042c086875502660022012d48b004a1192023ce1b1602011a030c5790af6548c70d801f065603a479e853905ba183451a856e808f011c027d48b0d7a160a023c6bd1c36007c01289e30dd6118c1bf81551dca17cc1cc83a1048a18e422a8803105e20ec08c80fd0dce18340308a4300ee2504027815702ca1c64206818d102221c41b494a50d9a4c3412e82e905d605340648123008d01863e787d1120a100403040fd9c36118c00f85f313c6091441a88850742200c1cc863902ca10341bf80771c460d342d9815701fa06343ee87d10fb21a9c40883dd18de125c06c83af0199055e110822309de2b520aace1b003e009423289e306fe2534098c0d10001049e16c8131024e1d9434d86c3000a01742429467279a522c269847f0c56030425682ed037e3a3c30a834b027315ec0f6815b0ab504c600281090eca031416c8699023a15e446e82db12120b5451c83a8824f0cfc00283f305b204743b2843f07510476002903101750426081869b000a3a3c16c848528ce4f340b1862b059a520c02e8441038e0c72081c6070d361b0c3b280052b324b7c10094350eb5040602e822881ff0fac1ba83312a3209a4963877f051103f61c58b20802f031c00b40fb8b7a2e1207cd20b023a42da050c27b0141038e0e283d9288502fea0882a1052a3f2a05ec949011500460088b82817700140e940b584062542001c003003d01060208102814f08c424f40798fc20952038c07514590186867863280b705fc99a40598d362772026cc49009a13d454b404d80ba13cc6264049880233dc09285e90e660b9a01ec055289100b602a93a680330b6423284f6802f1a045f14009803e00041bf80290656005c00480cb0da1005e1bf802906560434049810b02621d52004c0cb00020dfc39e801f00020dfc014832b0086024c01682b50e4600241bf810d0216140c1294009803e00041bf800700520ad439195870012010c195809300ba09ec13c85d10bb6183c96a8183002e17cca4f8401048a20c43fb80190e6e00f43228048807b01340244019814e28aa00bc37f06a5002600f800106fe00a419582b5021a042c00384d32b42002418187c508b6089c2bc400986fe1cf2003c043016e0f0c014810b01260434001832b056a00b43688007011604ac05a838502e61212003c723000e093c1814007800e176c2f183c9116a02fa003c02d095216ac232817109c9000600f8043002e02dc1e1810b0126043400c82ab16ae000c05a82db000e0d2c0004007816e04cc3aa85e10bce176425584a90e764b542c8821500e21194593811a8007043412081568003005c1e180b7003e00641558b57005209ec05a82db000202ac0018007214a466c8c89195007a39dc25d8079105e02f407c9192800f02ac021800722ba426c8a79157007a39dc03c882f22aa22dc25d80592b62454a003c0ab0c2e016c73b8007105e46dc8dd842309760024a5791b480b742e425d804b215d001e30b80b7046a39dc41788b7000e47fc21d86d3105a1994255857d108214b4298944923c9001e73b882f0c2e08d433584bb0096477c21d8e7e800702ac11a92092332456c8dc91fd216e530433586d3105e1bcc45b91ef00b214b4a248ee28003005c05b83c3003e00641558b57016a0b6c1e882030052017407d827b00ee0a1427780030002488c85f9163233e17fc73b82e3173100062778487000e0004025919c800f012c8b04003802e0f0c00f80b70032080c1558b57050a13bc05a82db07a200a402e80fb04f608d403b80bb01c617e42408487000203f421d81270da6000c1728007007a39dc4178119065a0cbc16082c302ba20b40b580610c2621d41b5400780964272001c32110ba217c0038831048e39dc00190a08003185c17181b5166631bc000805b0a12064207ed179230a04248b740e3816e2d5c14284ef01c64aa48c185ff05c64bf2071c0b716ae0a140718a1b08f612ec223882f253203e645b805881c70a1427780e300964362071c03d048620cc430832105c6012c8b940bb802e0f0c00f80b700320aac5ab80b5005202ec8d984bb009646aa05dc0170786007c05b801904060aac5ab828509de0b6c07d827b0902121c05d80e30096429a071c5f900ee047c73b882f1066) (q (ReplayFast.packedGroup 6 0x19e409240cd83922b7c0c18d0901d603346a840eb95be2d7c06081a30b42079a066c00f0b3e1dd49a98d09019a0f440f5806927d103369a98d091a92003c9c340c184461f5c00787850832238c210889111ae2f2c3b58d48813b012c01e40559a922f2c3608d50805f000c97840298052017401785890cc2008c001940f02264eb406589f7029900be01e802f0196033c1bb402f807a00a431a802300ba511406580d1019e084412688c70c0e00bc27784ed03ee2b346c08b750fae04040fb8087071a251201ec003022500a6011800326e50026942848d2021001e24484872051000e003801f007a000c16e82ab20ca02740954007800e007c0148055038d001e01184930007007c0658003000e00a4004832b05920d62004c04b00460022003c023018252bc003800986fe04c40e740078182007ca57819d0216043406880230052002419591090eaa04cc00393428183539c0118492816b0e242338204815f0a8451e407da4ca02d4057807d0976497205ac02323ad02be00791d6814f049c34740958a82542a048c0c114a202ba039c24b02a620d42e6849a80d324cc4498069072201cc083815480e701746814069867a224c083848280c3337caae848b0f21015e064800e808f522c03540238046011c0898b4b28ce1bac0c581b3012a4eec02e800f085e0604822905e808f008c07593f10d8a017400780c30196033c27784ed05b2519c352847f279a134ca458485033201cc3ca82bf059e0b5c45186fb0b56081c2098385042e07dc5ef8cf907a6065402591dd02ae07040178819290a3602011c0230316044c04a82dd1416419402a844e804b008407840238046009408a8206804b017402b806103ee4c6400784ed01a2558c0768117042e008c2778123019e032c0618089036e01a40488e75008e009426a82ad1ee616043e080bd09a226ac071819519f102461bb818c80d313bc276805d085e0ddc0d4406180ae0174011800f09de048c06880c3021a01a45aa8bc118de0864207806107d2100466e8d2f032a1ebc40c887b283a0b94066816502ce32bc1e38d2080d3003c277805701a202444c680688123015c014805d0046003c2778123018601841f4840100d208741958a1513da0dfc1e2406980ba008c00784ef0246018416b810d0196000c01480ed01a21bbc0998069056a001c391958680d30174011800f09de048c03083d109da0622030c0cb000600a4076800f219e069c16494af06a6018437583a5027e0b6c4e088a880af01745e9800e80470174007827b09da07944db400f80d2003c13d8023050a080c05a8430804701a4007827b03160344061805d014e0b6436481f703320c5c6a48ce50fc606541e981f4801f015c16f806902760afc02b8207050a06d407593f100ba003c1bf812f03b209343758117042e0b6419e81f7020206cc156802302d24b0c27f8165051a3392007c06900ae081c142805d001e519c0948da8801f01a402b8207050a033c09d82cd059e433c0da93f100ba0b6419e81f70202134c242809104c616ac37d816908260e0c0db82bd1306003c0de413b80d2015c10381da80af01a409d828503b2015c375811305ae075202bc06902760a140ec824d00ba06d49f8840103c20b5c02b81a503162ee45e58b0d27aa2e9492941e18276076e0ea828480af01a414283d100ba0afc16b81a503164d549ea821703b6425c02b880f039614da0edc069050a4fc402e874724a617ac5af8ce51a1232dc20f819502ca0a0a0ecd46705b107569e682d8836b066416c413b80d20456a4a87b7040608c402e813b07f2045406582d92632123c0768117036a1bba034c4f700d2127427b86bd024e13da034c1d509ee041c14280692846076c1248a7903d207640f18a8c83ab0ffc27b8069050a042435e409f820e007a034c4f7020e007c27b810700d207540ee828525e60afc165809f0ace4b7c100820908821b6441383ff0f1a37aa0eac28509ee041c0348789003e4b7c10684410db20a2c30493b7151a306458f84e127363e6204fc285284613da034c4f7050a01a40ea81da80d307a427b810703c2224c04f81f90a3a02f42bd852d00d207b460c8b4d01023efc44f8ff483db0c549b481ed170d01a63c28a8d00d207b60ac8dea83d313dc0838add185a0c5468341e389ee041c0f18315170e13e460841e38cde2ee20f0c4f72b1a0a120edc4f7020e30cc686831515c5076603483151a0e2ee466a84f91a19075634d89e103a702f401741cb8d6a2d220e4c4f51a91071ea2482bc82a71e3c0a941bd805e0eaa044c089056d06dea5793b7083506d6099800683671a943d84037806e11220d6c0bd00c906a602e8d7f07222dd20ccc6a527fd06467e580bf1fde4dbc13e8fd8831b27dc2bc418980ba2dd41d283991afe1a2466540bf817e52ea0c2c04b26c50486304812081fb1e0c07e401380262562049ca8b138a3062004c0d10052024c19580088307080ca514089805202f40444181a0c612fc927417f832a031a0b9c21f0391019e0338c5f162e019c66e416f80824bea0a9c5ff15e1040e5c2830b14e902f60c081530c4202f402e8018817b1d6405e834d02de181c09a8c6a817b13dc0a986210bc21d6406285dd09ba0604303816f020628bc26d82db017a083a0b7c1530c4e05ba017ca2f02e60ab40bf802f04c2) (ReplayFast.packedGroup 6 0x227451b8036807f18d488a866b06fe09349f6816d2b3a0a94170910306be2124754888710da21ac45e884d10ce0b1c162910d27ee028c17685010b0e443a00ec04b02160d2c00f834d05ae00fc7d38495135214b450f829b01f200740b7882f0232016c9d6805080b7016c495853515a1014619f959d06be12ec85791e72a663aa48da403f8216007c50f8033050205bc4178119007e29cc44f8a4d215e479c0b6959d132646d201fc10b003e00cc07393ad09123bfc9b88745023a24aa019cfef09763f8a00cc2d707a2012c19f834d06960fcc00c811b003e042c0258033007e04040b18a1727da0b849e69371001e03140bb899d265a3c8c6de8293204100fe02584bb21ad00ce0258a0d256243a4025803f018626ec8a3921f236240ac7bc9287046a4beca99811f052610d441780330aaa387c02880ad021a05f407740198eca1af41f9804b05ae024c00c809a8127012c08d40038006024a0b4c0031d25040e001810282cf000c24c415d8006057209cc003027100e6001820e802b000c01c400b80060052003c0070015056e001836c81bb000c06e40e78006039a0acc00308f9025e001809682af000c3cd415580060eda0a9c0030355053600187fa828f000c1be4145800613da09fc0030d4104ee00181928267000c5114131800625c2097c003079504ae00189468253000c18641258006232208bc0031189045600189c28227001c45541118006245203dc00300f5026e001809a821b000c696410b800636c206ac00301a903fe001823281f7000c54e40f1800624da04cc003013103b60018a8481d7000c53640e580062a2a071c003158903660018abe81a3000c54440cf800629ba065c003153503260018aac815f000c54f40a580062a9a04ec0031545023e0018a8c8113000c56a407d80062a4a03cc003154901de0018a5880d3000c555406780062a62032c00314e901760018aa88093000c52f403d80062b5a011c00315b100663a280568013000c03b890515ea05cc03340078882000e001811301a200640018009035a019401e8023295e3cf400340238032000c0ad8009820200f400480790091002653c8023020200f4001800903a6011e05f84bb00962932004c18300120404034807900060154057807c8047011c011810080131004004402380ba07c2004c009013a008c08d4009807a000ca2580cb019e00640c18047067e0ea408085b100f207740258009169e2e4a03cc05d0cc2011e00c8765008d01a602e83ec808f011c00c404983ba40c40258008808f04041cd81dd259e011c16c40098192006402e8008805f013455986ed075a050c07d8b8a801300bc047400780320174024808f0006001c004404989de00be16c8003022600641018b0306fe008c19e81cd1112214c448881f09e61e9c0248c770d1a030c01740498f4e030c0cc8b3c805f2cf41f4805d0d92030c001944b067a088c011801904060dfc02e82db057e0bcc17a824d03e6022407182291a9a077433a8777017a261a014d1c122120a5c7f14019804600a44d6802900ba528c00c84ef09da2dd40118003005e06e4080402f800600ba014c05d2946006427784ed16ea07dc001842f071a00a4114802f8376044a00cc05d007a07dc03c806900ba00bc27980d10d920364080805d2756006420082d9004646fc1e98ce30332012463b9031014a05a206cc023000606ec4d6406980ba07dc19e8069071a1604114407980ba00f498c81f7067a032c067807901b201a41c1831102d1036603c803d000606ec13d802301b214b4178407980ba00bc01e80d101ca07dc19e8101071a01e4448881f01b214b407593b7086103ae02e802f01a2030c2798b3d07d22a3a072c4f32a5d036601e80d10046067a066c0030d8d0306083802e80ab015480184bb20110156804804b097e3e6a017c055011e00bc1ef80c1019a35441fb81470a090336066802f1a922d7c06080d9179605ac3ea950d27660f5c0b286d481b3381c02a40c1818203366a48055001e2d7c0668bcb01b2342484b838d2732048c0a28ce481b3352402a808f005e1fb406c8d5107ee1c140a385b681b301545af802f02d603345e58143044a171c469881b1826339417b8cb7070e0e9c09140cd80aa381c0068d5116be015404789df001e342484b838d270e048c1ea80ff19c9030600793e8811f0dfc007805507464fa202ac57b005f03945e580cd19ca00bc6a883d700a900be01783fb018100be07580e5179603040178d4907460e5c3ef8d4f16be32dc0478d50819b03ac0728bcb018200bc6a482f7196e03b46a880cd0746353c0478b5e819b0304a108c7901d60bdc65b802f01da3544214840f019a35140728bcb1a9203041188adf16be03640b289fa81db1c3c1f340eb87a201560668d4501ca2f2c0cb80c11a9213dc00182310222030c6e380551a9e1c0c07540e582b200bc072920109ed03961fc80c189ee342400192f116be03346a28f59018235445e581971a921f8c017800f1ba60f443ef402f81da354427b800316be00bc68480e5018100be27b80cd1a8a080c2a6802f031e065c0cd8bcb19ca0f940d0899705b2565c3db848e805f13dc076802f0006044c10383d103be0152017c02f09ed03b62d28bcb1a92152c27b80eb81d64d4c68440eb801e10649c38b2d07a20f4c1bf909719ca)))) (q (q (ReplayFast.packedGroup 6 0x32c04d8011002b052c09440138c7608bc1438e6e8023033c03b82250012045c006839300ba18ec3ed809b09d62354468814d0bae21ec3d58717019601e41cb82f725ee03ec193819507ae0ef2006cbf901da002e27d800e800f0024003800b0022065400980ed04360fcc2008bef001a2b24063401387e6002c008801500260c3c20081588023001c1f983ff0021002e1f9800707d2002a00ac3f300260024003804d061e2c7454880dc8027002400383f307fe10040978130800f0fcc1ff83e90802004c00a8315172a05640038c5e802b004c20083ff0012033c05780c900d20e3c05781c51122235c3b580a480270ffc1848103061610040ac80dd07d205cc06c401196fe2e1418780ea801b309c5ff830f00cd002e6078bed061e0342004c019001215b404d4009802200241ff839b0032381c0068157003e1d743b2800b001e00ac967946717a500462b680190022048c00e807b002600243b2800b0032015c7d8814300fe15c42394013801200841a5816905bd00460048765001607741cd92cf00ad002e00580191dfe0022005c031009d0026004800b0df21c1c0a0815e80130064004801128ce07746d440118012002c008854f12fe015a008ca79002e002c004801100261c1c36b87bf01fa3e8400a40178012002c3be81130c6200562f680568027002c9e682cf08fe044a008c0091329002e00580190ada00244fc81570c9210c4091801106aa0d74193813d004204b4109888311821e54165806f002a4f040a980130292137a009d5050039004600c80090862048c2b689f902ae19241f483ff002a00740088303057e072c00b4011803203dc6d4400b803215b403d800913f2055c324897704160774180830503fa048c15f80d7041a03cc00a8d2508161db400583d107fe007456680d303960594604400b86aa004c1ae4009801600241a282db001600241a2834900320b3416580130022197442840098012009c16b80bd06b9005e614807c801300642b680bd06ba10040ab83d11bd61c840058327159a01ec16e82bf002e006c017831519ba2f042b68381001100be07180890eda0eec1c683b28037006418c831700ca03640e58008802f15b45668019024600742b68019002a048c0e5807d0ada006400a80170245002e00580bd06b1002e05e801b00160d5416b8027a79a00642c1401b8e0a10041aa400b96b2006409a82dd057e33d4390813d0ada006400d828b0015006e16e82cd19ea1c84010856d00be006a00ec0eb06362e1200dd59d0dd2196c07f959d0c4e01b40d782ef0a9a04da00cc7eb26164b8c00781010ada0a8c184831509b20272003c4f905a100160938b59000e19443af80050e161b6435f87bf0d36053a003cb59000e00143858b590db215ec0a88627093a15e407f815b003610440bc8276800f001483280e900321d94325865120be08f406f822b01b6001a00cc9b901d100260aa812b175900061ff804b069a006400480c1000209ec1a583d1098a00741f98401074a1a046868d5319761a245b1401d87320062004c0010012033400c82b705ae06141cc8ae4801300640028144800310041f980010086012c00c82d707d200740028008803b0e6415b800f15ca386a000c3e901aa0064000801d073205ec07f8410803b10941ce817b0821000606a801d069a0dfc000804b0696010400c827b141a091c41887f707e6012c5068019016e02cc05882d702160e6401380098b064f34004402784f61aa49e780052ad202e40eb940704f216b4307803b00c2190a00ec0d5016e012c791810b003a026401381150821009e007856b030d007602580d5021610942088099001e061c49c89748033012c00e8eff003a009c00c801f0eca003c062818702020a4c19d817101764cb2013c03f003b040400f80468033007c00e802f003206141bf808f170e086c1f483f30802304460c817f1865006600e8027005e0d2c0258019003e0b5c0738045267a4b3c1af834d006e01c2022c0ab00ea091c417883b069a00dc7f190af23c6454c22181050c3100de45d8495135212d405490b12a6647e2017c04b004e02f450f801d0032007c1a58075048e20bc45b803f005e2bdc77f8a2f0b6216b429685390afa00cc34388410a020cfc855402f807e007401380bd143e0d2c03a8247106e201c41781190032007c16b810b006e011424a876500a200bc0298fe32a663fc2029c6f1011900be2968053067e0fcc20088a7005d011605e8a1f00ea091c41b889d105e20ec36d876500a60d7c038816d0b9d00fe16b810b0eca53b4029874529d60cfc5764037817a42e485784b5117642c44d480b700b5009e00f834b212200dc9db91091f7a28dc05e91170a6a44541e88026806f007c1a5909100963ef48848045006e14d401f4037a21244541e8834d004e445a00ec01d006e00fe1a69116806f0d2c00e9091003e3ef488a82d702160f4401b803f02ce44240228535004f009c049403f83ba02c405083710822109407f4037803a445400f834b21220b5c8808019021600fc03180b7221a02549db8036812b025425a910880c7007c00e810b00320b5c880834b212200fc88a8167221200dc031805b8e76162c339822c806f442421a86e71f7a016c87991150bf619ac11c9091221e1b2c01b886d105209447548093867e440a01bd1091f7a) (ReplayFast.packedGroup 4 0x2e007800b001a0c2c1898123000e1a3c27d80dc801b002c003800900220134078800d08321a3c215891d002604ec09187b50f6603ac09f80e1012e2ae40b98146801b00240068007013602f438581b1018a1b649b793ed15e65472008c00b061200540888011145e008a008c0150222002c184800d000e004404f810f009202f4007808720023ffc3c7805480230034004801f002204841454011802a044400680070db200449f64015801a001c004868f0cc100360038009001a005402681250d1e00f200ac0150f0a00340058007002e03c435e80e5024610ac48e842902761ed43d980eb027e07fc27580e111a2025c43d8ab906f2051c099832723b1005e0ee800711ba0a740e893ef04de534200ac00d000e004c00a81111322008a00ac68f2b5604a2009c06707f60392006c4190d7a026a005c00b014a13b4007400b80160032008c10b05bd0036008800d000e002406e8c91145e507c347801f16622684649815d06fe01543e882a718b2064438c81650f1e49d2008c00d0022299405240118012045c006801106322ccc040801318b613a41178c8100d60582009c00d01360054003801f0022003418c8b330102015404d839705ee247463283d708d1004600481170136003402e80770026032c338800d0012045c02e80770026)) (q (ReplayFast.packedGroup 3 0x1c32881070f7e1a6c0a793b70db1001e4d780038012041c0018893054e02d2001c0070d7a041c02586d90c4e06fc004810f0af614b406186a9001600a47f191e72212479402680350e7e12740398091025e000c8e8808307d238a458d400b800e012c24480328013001c02589ac800f012c36c86bd0c4e041c00380bd0012016416b82cb0e5a2142004c107000e002400781070c2a0b4c27d812e8013012c36c8107000e09ac34d8e450d7a02f40078009010a10f2004c0070e8a15a416b802506b9001e00486bd0012001c00f800b0e4a12ec05f400b824613cc09d40098012049c005400980121982003c0070385) (q (ReplayFast.packedGroup 2 0x604f80090d7a001c000800b020e40c430a86bd000a4b3c01884cb017a1a649e78e8f2b1a000c045400b8d7a02ec0004009824e1af2000c0010a3d001e01686d88007522c1368fb302710006083801f0d7a000c3b280c50002042416d94ef000a02f40ba8107014e0ea2000c0010007000c3f586bf0006) (ReplayFast.packedGroup 0 0x1450d7a049c0008107000603d416c40038002027c36c80310071)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34260 : (runProg 6 (evenMask 217) (s34260,get4 s34260 0) p34260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h46 h76 h82 h86 h88 h90 h100 h102 h108 h112 h118
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u104 := (R u40 Z2030 40)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34260 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,Z6828,(R u1 Z3 1)⟩,⟨(R u79 Z744 79),Z4546,(R Z7556 u88 88),(R u79 Z744 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5235,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2549 49),Z6071,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z158,Z3595,(R Z7025 u118 118),Z158⟩,⟨Z973,Z4766,(R Z7757 u118 118),Z973⟩,⟨(R u40 Z1824 40),Z5485,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u38 Z2767 38),Z6258,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z365,Z3849,(R (R Z7188 u82 82) u88 88),Z365⟩,⟨(R Z1177 u88 88),Z4902,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u40 Z2055 40),Z5706,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z3002,Z6494,Z3002,Z3002⟩⟩,⟨⟨Z576,Z4140,Z7376,Z576⟩,⟨Z1399,Z5060,Z1399,Z1399⟩,⟨Z2313,(R Z5870 u112 112),Z2313,Z2313⟩,⟨(R u127 Z3166 127),(R Z6698 u46 46),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3458,(R Z6859 u46 46),(R u65 Z27 65)⟩,⟨(R u15 Z763 15),(R Z4636 u112 112),(R Z7629 u46 46),(R u15 Z763 15)⟩,⟨Z1630,(R Z5264 u112 112),Z1630,Z1630⟩,⟨(R u113 Z2621 113),(R Z6114 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3642,(R Z7066 u118 118),(R (R Z193 u76 76) u100 100)⟩,⟨Z989,(R Z4803 u100 100),(R Z7815 u118 118),Z989⟩,⟨Z1911,(R Z5594 u112 112),Z1911,Z1911⟩,⟨(R u127 Z2849 127),Z6326,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3881,(R Z7232 u82 82),(R u1 Z415 1)⟩,⟨(R Z1205 u22 22),(R Z4929 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2125,Z5740,Z2125,Z2125⟩,⟨(R u63 Z3036 63),Z6547,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4236,Z7422,(R u79 Z647 79)⟩,⟨(R u90 Z1431 90),Z5115,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2381,(R Z5947 u118 118),Z2381,Z2381⟩,⟨Z3226,Z6730,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,(R Z6897 u46 46),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4709 u112 112),(R Z7658 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5300,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2669,Z6158,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z239 65),Z3710,(R Z7105 u118 118),(R u65 Z239 65)⟩,⟨Z1037,(R Z4839 u100 100),Z1037,Z1037⟩,⟨(R u38 Z1943 38),Z5635,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6386 u46 46) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z470,Z4006,(R (R Z7279 u46 46) u82 82),Z470⟩,⟨(R u90 Z1317 90),(R Z4989 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2167,(R (R Z5775 u100 100) u112 112),Z2167,Z2167⟩,⟨Z3086,(R Z6588 u46 46),Z3086,Z3086⟩⟩,⟨⟨(R Z695 u46 46),Z4348,(R Z7502 u88 88),(R Z695 u46 46)⟩,⟨Z1478,Z5145,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5986,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6754 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z113,Z3547,Z6976,Z113⟩,⟨Z948,(R (R Z4741 u76 76) u100 100),(R Z7708 u46 46),Z948⟩,⟨Z1785,Z5447,Z1785,Z1785⟩,⟨(R Z2698 u100 100),(R Z6202 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u15 Z317 15),Z3771,(R Z7150 u118 118),(R u15 Z317 15)⟩,⟨Z1129,(R Z4866 u100 100),Z1129,Z1129⟩,⟨(R u40 Z2035 40),Z5662,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u113 Z2956 113),(R Z6436 u46 46),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4070 u76 76),Z7322,(R u15 Z513 15)⟩,⟨Z1343,(R (R Z5019 u76 76) u100 100),Z1343,Z1343⟩,⟨(R Z2214 u44 44),(R Z5834 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3115,Z6626,Z3115,Z3115⟩⟩,⟨⟨Z718,Z4468,(R (R Z7527 u46 46) u88 88),Z718⟩,⟨(R u90 Z1527 90),(R Z5188 u112 112),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2533 113),Z6026,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),(R Z6795 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3378,(R Z6837 u118 118),(R u1 Z8 1)⟩,⟨(R u79 Z748 79),(R Z4558 u100 100),(R (R Z7564 u88 88) u118 118),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5243 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2570 113),(R Z6087 u46 46),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z162,Z3614,(R Z7033 u46 46),Z162⟩,⟨Z977,Z4772,(R Z7765 u46 46),Z977⟩,⟨(R u40 Z1831 40),Z5493,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u63 Z2811 63),(R Z6279 u46 46),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u40 Z372 40),Z3861,(R (R Z7205 u82 82) u88 88),(R u40 Z372 40)⟩,⟨Z1187,(R Z4908 u76 76),Z1187,Z1187⟩,⟨Z2099,(R Z5714 u100 100),Z2099,Z2099⟩,⟨(R u90 Z3007 90),(R Z6518 u46 46),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4174 u112 112),(R Z7392 u46 46),(R Z587 u44 44)⟩,⟨Z1403,Z5066,Z1403,Z1403⟩,⟨Z2327,Z5879,Z2327,Z2327⟩,⟨Z3184,(R Z6703 u118 118),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,(R Z6878 u46 46),(R u65 Z31 65)⟩,⟨(R u15 Z767 15),Z4644,Z7633,(R u15 Z767 15)⟩,⟨(R Z1653 u88 88),(R Z5269 u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2632 113),Z6130,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3649,(R Z7080 u118 118),(R u1 Z206 1)⟩,⟨Z995,Z4810,(R Z7840 u118 118),Z995⟩,⟨(R Z1920 u102 102),Z5601,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2859,Z6338,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R (R Z7246 u82 82) u118 118),(R u65 Z434 65)⟩,⟨Z1248,(R Z4936 u76 76),Z1248,Z1248⟩,⟨Z2134,(R Z5748 u112 112),Z2134,Z2134⟩,⟨(R u127 Z3050 127),Z6558,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4248,(R Z7449 u46 46),(R u79 Z658 79)⟩,⟨(R Z1445 u76 76),(R Z5123 u112 112),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R (R Z2396 u102 102) u112 112),Z5957,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3235 63),Z6735,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3514,(R Z6907 u82 82),(R u65 Z66 65)⟩,⟨(R Z888 u26 26),(R Z4716 u112 112),Z7675,(R Z888 u26 26)⟩,⟨Z1736,(R Z5308 u112 112),Z1736,Z1736⟩,⟨Z2673,(R Z6163 u118 118),Z2673,Z2673⟩⟩,⟨⟨(R Z268 u22 22),Z3733,(R Z7114 u46 46),(R Z268 u22 22)⟩,⟨(R Z1048 u22 22),Z4848,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2015,(R Z5643 u112 112),Z2015,Z2015⟩,⟨(R u49 Z2917 49),(R Z6391 u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z483 u26 26),Z4020,(R (R Z7290 u82 82) u118 118),(R Z483 u26 26)⟩,⟨(R u90 Z1324 90),(R (R Z4998 u76 76) u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2173 108),(R (R Z5783 u100 100) u112 112),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3100 108),(R Z6595 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z703,Z4360,(R (R Z7508 u46 46) u88 88),Z703⟩,⟨Z1495,(R (R Z5153 u100 100) u112 112),Z1495,Z1495⟩,⟨(R u49 Z2514 49),Z5995,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),(R Z6761 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3555,Z6986,(R u65 Z118 65)⟩,⟨Z952,(R Z4749 u76 76),Z7733,Z952⟩,⟨Z1789,Z5457,Z1789,Z1789⟩,⟨(R u49 Z2706 49),(R (R Z6220 u46 46) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3793,(R (R Z7168 u46 46) u118 118),(R u79 Z331 79)⟩,⟨Z1135,Z4881,Z1135,Z1135⟩,⟨(R u40 Z2039 40),(R Z5671 u100 100),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2968,Z6450,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4084 u76 76) u100 100),Z7334,(R u15 Z524 15)⟩,⟨Z1364,(R (R Z5038 u76 76) u112 112),Z1364,Z1364⟩,⟨(R u108 Z2223 108),(R Z5843 u112 112),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3126 63),Z6662,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z722,(R Z4498 u112 112),(R Z7531 u88 88),Z722⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5192,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2537 113),(R Z6035 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3294 127),(R Z6800 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3432,(R Z6844 u46 46),(R u65 Z19 65)⟩,⟨(R u79 Z754 79),(R (R Z4574 u100 100) u112 112),Z7587,(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5248 u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2595 49),(R Z6094 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z167,Z3618,(R (R Z7039 u82 82) u88 88),Z167⟩,⟨Z981,Z4777,(R Z7774 u118 118),Z981⟩,⟨Z1871,(R Z5504 u112 112),Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R Z6287 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z401 u104 104),Z3868,(R (R (R Z7211 u46 46) u82 82) u88 88),(R Z401 u104 104)⟩,⟨Z1191,(R (R Z4917 u76 76) u112 112),Z1191,Z1191⟩,⟨Z2108,(R Z5728 u112 112),Z2108,Z2108⟩,⟨Z3012,Z6523,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z619 15),Z4188,(R Z7398 u88 88),(R u15 Z619 15)⟩,⟨Z1413,Z5071,Z1413,Z1413⟩,⟨Z2339,(R Z5899 u88 88),Z2339,Z2339⟩,⟨(R Z3200 u46 46),(R Z6711 u118 118),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,Z6882,(R u1 Z36 1)⟩,⟨(R u79 Z792 79),Z4664,Z7646,(R u79 Z792 79)⟩,⟨(R Z1657 u88 88),(R Z5275 u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2636 113),Z6138,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3690,(R Z7087 u88 88),(R u65 Z221 65)⟩,⟨Z1016,Z4827,(R (R Z7851 u46 46) u118 118),Z1016⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5606,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨Z2872,(R Z6350 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z446 65),(R Z3976 u76 76),(R (R Z7253 u46 46) u82 82),(R u65 Z446 65)⟩,⟨(R u90 Z1262 90),(R (R Z4962 u76 76) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2145,Z5752,Z2145,Z2145⟩,⟨(R u127 Z3061 127),(R Z6563 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z671,Z4324,(R (R Z7484 u46 46) u118 118),Z671⟩,⟨Z1454,Z5131,Z1454,Z1454⟩,⟨(R (R Z2400 u102 102) u112 112),Z5966,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3247 63),Z6739,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3525,(R (R Z6915 u82 82) u118 118),(R u1 Z89 1)⟩,⟨Z926,Z4724,(R Z7684 u46 46),Z926⟩,⟨(R (R Z1761 u100 100) u102 102),Z5312,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2684,(R Z6174 u82 82),Z2684,Z2684⟩⟩,⟨⟨(R u86 Z287 86),Z3758,(R Z7126 u118 118),(R u86 Z287 86)⟩,⟨(R u86 Z1058 86),Z4853,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2025 u104 104),Z5650,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2930 49),Z6402,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z492,(R Z4036 u112 112),(R Z7308 u88 88),Z492⟩,⟨(R u90 Z1333 90),(R Z5007 u76 76),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u108 Z2177 108),(R Z5787 u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3107 108),(R Z6614 u46 46),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z709,Z4426,(R Z7512 u88 88),Z709⟩,⟨Z1500,(R Z5168 u112 112),Z1500,Z1500⟩,⟨(R u113 Z2525 113),(R Z6013 u46 46),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),Z6769,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,Z7000,(R u65 Z129 65)⟩,⟨Z964,Z4755,Z7740,Z964⟩,⟨(R Z1812 u100 100),Z5462,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2719 49),(R (R Z6227 u82 82) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3816,(R Z7172 u118 118),(R u79 Z341 79)⟩,⟨Z1150,Z4888,Z1150,Z1150⟩,⟨(R u40 (R u38 Z2043 38) 40),Z5692,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R Z2987 u26 26),Z6462,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4100 u76 76),(R Z7358 u46 46),(R u79 Z550 79)⟩,⟨Z1375,(R (R Z5043 u76 76) u112 112),Z1375,Z1375⟩,⟨(R u108 Z2271 108),Z5851,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3151 127),Z6670,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4516 u100 100),(R (R Z7537 u88 88) u118 118),(R u15 Z731 15)⟩,⟨(R u86 Z1535 86),(R Z5212 u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2541,Z6050,Z2541,Z2541⟩,⟨(R Z3316 u112 112),(R Z6805 u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,(R Z6852 u46 46),(R u65 Z23 65)⟩,⟨(R u15 Z759 15),(R Z4584 u100 100),Z7604,(R u15 Z759 15)⟩,⟨Z1606,(R Z5258 u100 100),Z1606,Z1606⟩,⟨(R u49 Z2607 49),Z6099,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3633,(R (R Z7051 u82 82) u118 118),(R (R Z189 u76 76) u100 100)⟩,⟨Z985,Z4783,(R Z7794 u118 118),Z985⟩,⟨(R u38 Z1879 38),Z5508,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2840 127),Z6302,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3876,(R Z7226 u82 82),(R (R Z405 u88 88) u104 104)⟩,⟨Z1201,(R Z4924 u76 76),Z1201,Z1201⟩,⟨Z2113,Z5735,Z2113,Z2113⟩,⟨(R u63 Z3025 63),Z6538,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4212,(R Z7408 u88 88),(R u15 Z633 15)⟩,⟨(R u90 Z1422 90),Z5095,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2344,Z5915,Z2344,Z2344⟩,⟨Z3215,Z6719,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,Z6890,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4684,Z7651,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5294 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2664,Z6147,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z232 65),Z3699,(R (R Z7093 u88 88) u118 118),(R u65 Z232 65)⟩,⟨(R Z1020 u82 82),Z4835,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u38 Z1934 38),(R Z5615 u100 100),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6363 u88 88),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z452 65),Z3984,(R Z7262 u82 82),(R u65 Z452 65)⟩,⟨(R u90 Z1268 90),(R Z4984 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2163 108),(R Z5767 u100 100),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3073,Z6570,Z3073,Z3073⟩⟩,⟨⟨Z688,(R Z4330 u100 100),(R Z7498 u88 88),Z688⟩,⟨Z1468,(R Z5138 u100 100),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5974 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),Z6747,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3542,(R (R Z6955 u46 46) u88 88),(R u1 Z101 1)⟩,⟨Z938,(R Z4736 u76 76),Z7689,Z938⟩,⟨Z1770,(R Z5439 u112 112),Z1770,Z1770⟩,⟨(R Z2694 u100 100),(R Z6190 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u15 Z308 15),Z3763,Z7134,(R u15 Z308 15)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4858,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u40 (R u38 Z2031 38) 40),Z5656,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u113 Z2946 113),Z6414,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 Z504 90),Z4048,(R (R Z7316 u46 46) u88 88),(R u90 Z504 90)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5011 u76 76),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2182,Z5825,Z2182,Z2182⟩,⟨(R u108 Z3111 108),Z6620,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z714,(R Z4454 u112 112),(R (R Z7520 u88 88) u118 118),Z714⟩,⟨Z1516,Z5176,Z1516,Z1516⟩,⟨(R u113 Z2529 113),Z6018,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),(R Z6777 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z146,Z3585,Z7013,Z146⟩,⟨Z969,Z4760,(R Z7746 u118 118),Z969⟩,⟨Z1817,(R Z5470 u100 100),Z1817,Z1817⟩,⟨(R u113 Z2744 113),Z6242,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z349,Z3842,(R Z7180 u82 82),Z349⟩,⟨Z1155,(R Z4898 u112 112),Z1155,Z1155⟩,⟨(R u40 Z2047 40),(R Z5702 u112 112),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u90 Z2995 90),Z6482,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4114 u76 76),Z7364,(R u79 Z557 79)⟩,⟨Z1390,(R (R Z5053 u76 76) u112 112),Z1390,Z1390⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R Z5859 u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,⟨(R u127 Z3162 127),(R (R Z6693 u46 46) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4538 u112 112),(R Z7545 u88 88),(R u15 Z737 15)⟩,⟨(R u86 Z1540 86),(R Z5218 u112 112),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2545 49),Z6063,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,Z6821,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,Z6829,(R u1 Z4 1)⟩,⟨(R u79 Z745 79),Z4548,(R (R Z7561 u46 46) u88 88),(R u79 Z745 79)⟩,⟨(R u90 Z1545 90),Z5236,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2550 49),Z6078,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z159,Z3596,Z7026,Z159⟩,⟨Z974,Z4767,Z7758,Z974⟩,⟨(R u40 Z1825 40),(R Z5490 u112 112),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u38 Z2770 38),Z6262,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u40 Z366 40),Z3854,(R (R Z7202 u82 82) u88 88),(R u40 Z366 40)⟩,⟨(R Z1179 u88 88),Z4903,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2083,Z5707,Z2083,Z2083⟩,⟨Z3003,Z6495,Z3003,Z3003⟩⟩,⟨⟨Z577,Z4146,Z7385,Z577⟩,⟨Z1400,Z5061,Z1400,Z1400⟩,⟨(R Z2318 u46 46),(R Z5871 u112 112),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3175,(R Z6699 u46 46),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3460,(R Z6861 u118 118),(R u65 Z28 65)⟩,⟨(R u15 Z764 15),Z4638,(R Z7630 u118 118),(R u15 Z764 15)⟩,⟨Z1631,Z5265,Z1631,Z1631⟩,⟨(R u113 Z2622 113),Z6118,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z194,Z3644,Z7067,Z194⟩,⟨Z990,Z4805,(R Z7837 u46 46),Z990⟩,⟨Z1912,Z5595,Z1912,Z1912⟩,⟨(R u127 Z2850 127),(R Z6334 u46 46),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3882,(R (R Z7234 u46 46) u82 82),(R u1 Z423 1)⟩,⟨(R Z1206 u22 22),(R (R Z4933 u76 76) u112 112),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2130,(R Z5743 u112 112),Z2130,Z2130⟩,⟨(R u63 Z3037 63),(R Z6554 u46 46),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4240 u112 112),Z7424,(R u79 Z648 79)⟩,⟨(R u90 Z1433 90),Z5116,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2384,Z5951,Z2384,Z2384⟩,⟨(R Z3227 u118 118),(R Z6731 u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3508,Z6898,(R u65 Z62 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4710 u112 112),Z7659,(R (R Z885 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5302,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2670,Z6159,Z2670,Z2670⟩⟩,⟨⟨Z247,Z3716,Z7106,Z247⟩,⟨Z1038,(R Z4845 u112 112),Z1038,Z1038⟩,⟨(R (R u38 Z1949 38) u46 46),Z5636,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R Z6387 u46 46) u88 88),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z472,Z4008,(R (R Z7281 u82 82) u118 118),Z472⟩,⟨(R u90 Z1318 90),(R Z4991 u76 76),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2168,(R (R Z5779 u100 100) u112 112),Z2168,Z2168⟩,⟨(R Z3094 u44 44),Z6590,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z696 u46 46),Z4352,(R Z7503 u88 88),(R Z696 u46 46)⟩,⟨Z1490,Z5146,Z1490,Z1490⟩,⟨(R (R Z2477 u44 44) u46 46),Z5990,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3256 127),(R Z6755 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3548,(R Z6978 u46 46),(R u65 Z115 65)⟩,⟨Z949,(R Z4743 u76 76),(R (R Z7728 u46 46) u118 118),Z949⟩,⟨Z1786,(R Z5450 u112 112),Z1786,Z1786⟩,⟨(R Z2699 u100 100),(R Z6210 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u15 Z318 15),Z3773,(R Z7159 u46 46),(R u15 Z318 15)⟩,⟨Z1130,(R Z4867 u100 100),Z1130,Z1130⟩,⟨(R u40 Z2036 40),(R (R Z5668 u100 100) u112 112),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u113 Z2958 113),Z6438,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4072 u76 76),Z7329,(R u15 Z517 15)⟩,⟨Z1345,(R (R Z5020 u76 76) u100 100),Z1345,Z1345⟩,⟨(R u108 Z2217 108),Z5835,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3116 108),(R Z6658 u46 46),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z719,Z4470,(R Z7528 u88 88),Z719⟩,⟨(R u86 Z1528 86),(R Z5189 u112 112),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2534 113),Z6030,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),(R Z6796 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3417,Z6839,(R u1 Z9 1)⟩,⟨(R u79 Z749 79),(R Z4560 u100 100),(R Z7565 u88 88),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5244,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),(R Z6088 u46 46),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z164,Z3615,Z7035,Z164⟩,⟨Z978,Z4773,(R Z7766 u118 118),Z978⟩,⟨Z1834,Z5496,Z1834,Z1834⟩,⟨(R u63 Z2814 63),(R Z6280 u46 46),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z380,Z3863,(R (R Z7206 u82 82) u88 88),Z380⟩,⟨Z1188,(R Z4910 u76 76),Z1188,Z1188⟩,⟨Z2104,(R Z5715 u100 100),Z2104,Z2104⟩,⟨Z3008,(R Z6519 u46 46),Z3008,Z3008⟩⟩,⟨⟨(R Z588 u44 44),(R Z4176 u112 112),(R (R Z7393 u46 46) u118 118),(R Z588 u44 44)⟩,⟨Z1404,Z5067,Z1404,Z1404⟩,⟨Z2329,Z5883,Z2329,Z2329⟩,⟨Z3188,(R Z6704 u118 118),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,(R (R Z6879 u46 46) u118 118),(R u65 Z32 65)⟩,⟨(R u15 Z768 15),Z4648,(R Z7641 u118 118),(R u15 Z768 15)⟩,⟨(R Z1654 u88 88),(R Z5270 u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2633 113),Z6131,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3654,(R Z7082 u88 88),(R u1 Z207 1)⟩,⟨Z1004,Z4811,Z7841,Z1004⟩,⟨(R Z1922 u102 102),Z5603,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2860,(R Z6342 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z437 65),Z3886,(R Z7248 u82 82),(R u65 Z437 65)⟩,⟨(R Z1256 u26 26),(R Z4953 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2135,(R Z5749 u112 112),Z2135,Z2135⟩,⟨(R u127 Z3051 127),Z6559,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4252,Z7450,(R u79 Z659 79)⟩,⟨Z1447,Z5124,Z1447,Z1447⟩,⟨(R Z2397 u112 112),Z5958,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3237 63),Z6736,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3517,(R Z6911 u82 82),(R u65 Z68 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4718 u112 112),Z7677,(R (R Z889 u22 22) u26 26)⟩,⟨Z1758,(R Z5309 u112 112),Z1758,Z1758⟩,⟨Z2678,(R Z6164 u118 118),Z2678,Z2678⟩⟩,⟨⟨(R u86 Z276 86),Z3735,Z7115,(R u86 Z276 86)⟩,⟨(R u86 Z1051 86),(R Z4849 u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2016,(R Z5647 u112 112),Z2016,Z2016⟩,⟨(R u49 Z2920 49),(R (R Z6394 u88 88) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z484 u26 26),Z4028,(R Z7291 u82 82),(R Z484 u26 26)⟩,⟨(R u90 Z1326 90),(R Z4999 u76 76),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u108 Z2174 108),(R (R Z5784 u100 100) u112 112),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3101,Z6598,Z3101,Z3101⟩⟩,⟨⟨Z706,Z4366,(R Z7509 u88 88),Z706⟩,⟨Z1496,(R Z5154 u100 100),Z1496,Z1496⟩,⟨(R u49 Z2515 49),Z5998,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3557,Z6993,(R u65 Z126 65)⟩,⟨Z960,(R Z4750 u76 76),(R Z7737 u46 46),Z960⟩,⟨Z1808,Z5458,Z1808,Z1808⟩,⟨(R u49 Z2707 49),(R Z6222 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3794,(R Z7169 u46 46),(R u79 Z334 79)⟩,⟨Z1136,Z4882,Z1136,Z1136⟩,⟨(R u40 Z2040 40),(R Z5683 u112 112),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2976,Z6454,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z529 15),(R Z4092 u76 76),Z7340,(R u15 Z529 15)⟩,⟨Z1366,(R Z5039 u76 76),Z1366,Z1366⟩,⟨(R u108 Z2224 108),(R Z5847 u112 112),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3127 63),Z6663,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z723,(R Z4499 u112 112),(R Z7533 u88 88),Z723⟩,⟨(R u90 Z1532 90),Z5209,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2538 113),Z6038,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3295 127),(R (R Z6802 u46 46) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3433,Z6845,(R u65 Z20 65)⟩,⟨(R u79 Z755 79),(R (R Z4576 u100 100) u112 112),Z7591,(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5254 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2596 49),(R Z6095 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z173,Z3619,(R Z7043 u82 82),Z173⟩,⟨Z982,(R Z4780 u112 112),(R Z7791 u46 46),Z982⟩,⟨(R u38 Z1873 38),(R Z5505 u112 112),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2829,Z6290,Z2829,Z2829⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3873,(R (R Z7212 u82 82) u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1192,(R Z4918 u76 76),Z1192,Z1192⟩,⟨Z2109,Z5729,Z2109,Z2109⟩,⟨Z3018,Z6530,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z620 15),Z4196,(R Z7402 u88 88),(R u15 Z620 15)⟩,⟨Z1414,Z5072,Z1414,Z1414⟩,⟨Z2341,Z5903,Z2341,Z2341⟩,⟨(R Z3201 u46 46),Z6713,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R Z6883 u118 118),(R u1 Z37 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z4676,(R Z7648 u46 46),(R (R Z810 u76 76) u112 112)⟩,⟨Z1659,(R Z5276 u100 100),Z1659,Z1659⟩,⟨Z2645,Z6139,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z225 65),Z3691,(R Z7089 u88 88),(R u65 Z225 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4828 u100 100),(R Z7852 u118 118),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5607,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨Z2874,(R Z6354 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z447 65),Z3978,(R Z7254 u82 82),(R u65 Z447 65)⟩,⟨(R u90 Z1264 90),(R Z4963 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2146,(R (R Z5764 u100 100) u112 112),Z2146,Z2146⟩,⟨(R u127 Z3062 127),(R Z6564 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z676,Z4326,(R Z7486 u118 118),Z676⟩,⟨Z1464,(R Z5134 u112 112),Z1464,Z1464⟩,⟨Z2401,Z5967,Z2401,Z2401⟩,⟨(R u127 Z3248 127),Z6740,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3536,(R Z6916 u82 82),(R u1 Z90 1)⟩,⟨Z934,Z4726,(R Z7685 u118 118),Z934⟩,⟨(R Z1762 u100 100),Z5432,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2686,(R (R Z6178 u82 82) u88 88),Z2686,Z2686⟩⟩,⟨⟨(R u86 Z290 86),Z3759,Z7129,(R u86 Z290 86)⟩,⟨(R u86 Z1059 86),(R Z4855 u112 112),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2027 u104 104),Z5651,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2932 49),Z6406,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 Z495 90),Z4038,(R Z7310 u88 88),(R u90 Z495 90)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z5008 u76 76) u112 112),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u108 Z2178 108),(R Z5788 u100 100),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3108,(R Z6615 u46 46),Z3108,Z3108⟩⟩,⟨⟨Z710,(R Z4432 u100 100),(R Z7513 u88 88),Z710⟩,⟨Z1503,Z5169,Z1503,Z1503⟩,⟨(R u113 Z2526 113),(R Z6014 u46 46),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),Z6770,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,Z7008,(R u65 Z130 65)⟩,⟨Z965,Z4756,Z7742,Z965⟩,⟨(R Z1813 u100 100),Z5463,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2738 113),(R Z6230 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3820,(R (R Z7174 u82 82) u88 88),(R u79 Z343 79)⟩,⟨Z1151,(R Z4890 u112 112),Z1151,Z1151⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z5694 u112 112),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R Z2989 u26 26),Z6470,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4106 u76 76) u112 112),Z7359,(R u79 Z551 79)⟩,⟨Z1376,(R (R Z5047 u76 76) u112 112),Z1376,Z1376⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R Z5853 u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,⟨(R u127 Z3152 127),(R Z6690 u46 46),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4524,(R Z7538 u88 88),(R u15 Z732 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5214,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2542 49),Z6054,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,Z6817,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,Z6853,(R u65 Z24 65)⟩,⟨(R u15 Z760 15),Z4628,Z7611,(R u15 Z760 15)⟩,⟨Z1617,Z5260,Z1617,Z1617⟩,⟨(R u49 Z2609 49),(R Z6102 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3637,(R Z7054 u88 88),(R Z190 u100 100)⟩,⟨Z986,Z4800,Z7795,Z986⟩,⟨(R u38 Z1880 38),Z5587,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u127 Z2841 127),Z6310,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z406,Z3878,(R Z7227 u82 82),Z406⟩,⟨Z1202,(R Z4925 u76 76),Z1202,Z1202⟩,⟨Z2116,Z5736,Z2116,Z2116⟩,⟨(R u63 Z3030 63),Z6539,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4216 u100 100),(R (R Z7409 u88 88) u118 118),(R u15 Z634 15)⟩,⟨(R u90 Z1424 90),(R Z5098 u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2345,Z5931,Z2345,Z2345⟩,⟨Z3222,Z6720,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,Z6891,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4694 u112 112),Z7652,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5295,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2665,(R Z6154 u46 46),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z233 65),Z3703,(R Z7094 u88 88),(R u65 Z233 65)⟩,⟨(R Z1021 u88 88),Z4836,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z5616 u100 100),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6366 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z455,Z3992,(R (R Z7268 u46 46) u82 82),Z455⟩,⟨(R u90 Z1271 90),(R Z4986 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u108 Z2164 108),(R Z5769 u100 100),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3075,Z6578,Z3075,Z3075⟩⟩,⟨⟨Z692,(R Z4332 u100 100),(R (R Z7499 u88 88) u118 118),Z692⟩,⟨Z1469,Z5140,Z1469,Z1469⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5975 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R Z6748 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3543,(R (R Z6957 u88 88) u118 118),(R u1 Z102 1)⟩,⟨Z939,(R Z4738 u76 76),(R Z7693 u46 46),Z939⟩,⟨Z1773,Z5440,Z1773,Z1773⟩,⟨Z2695,(R Z6194 u82 82),Z2695,Z2695⟩⟩,⟨⟨(R u15 Z309 15),Z3764,(R Z7135 u118 118),(R u15 Z309 15)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z4860 u100 100),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z5659 u112 112),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u113 Z2947 113),Z6426,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4052 u76 76),(R Z7317 u88 88),(R u90 Z505 90)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z5013 u76 76) u100 100),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2187,(R Z5828 u112 112),Z2187,Z2187⟩,⟨Z3112,(R Z6622 u118 118),Z3112,Z3112⟩⟩,⟨⟨Z715,(R Z4456 u112 112),(R Z7522 u88 88),Z715⟩,⟨(R (R Z1521 u22 22) u26 26),Z5177,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2530 113),Z6019,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),(R Z6789 u46 46),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z149,Z3589,(R Z7014 u118 118),Z149⟩,⟨Z970,Z4761,Z7747,Z970⟩,⟨(R u40 Z1819 40),(R Z5471 u100 100),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2745 113),Z6246,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z353,Z3845,(R (R Z7184 u46 46) u82 82),Z353⟩,⟨Z1167,(R Z4899 u112 112),Z1167,Z1167⟩,⟨(R u40 Z2048 40),(R Z5703 u112 112),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2997,Z6483,Z2997,Z2997⟩⟩,⟨⟨(R Z562 u76 76),(R Z4116 u76 76),Z7367,(R Z562 u76 76)⟩,⟨Z1392,(R Z5054 u76 76),Z1392,Z1392⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R Z5863 u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,⟨(R u127 Z3163 127),(R (R Z6694 u46 46) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4540 u112 112),(R (R Z7553 u46 46) u88 88),(R u15 Z741 15)⟩,⟨(R u86 Z1541 86),Z5219,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2546 49),Z6066,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,(R Z6825 u46 46),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3355,Z6830,(R u1 Z5 1)⟩,⟨(R u79 Z746 79),Z4550,(R (R (R Z7562 u46 46) u88 88) u118 118),(R u79 Z746 79)⟩,⟨(R u86 Z1546 86),(R Z5237 u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2551 49),Z6079,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z160,Z3602,(R Z7031 u46 46),Z160⟩,⟨Z975,Z4769,(R Z7763 u46 46),Z975⟩,⟨Z1828,Z5491,Z1828,Z1828⟩,⟨(R Z2775 u22 22),Z6270,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u40 Z369 40),Z3858,(R (R Z7203 u82 82) u88 88),(R u40 Z369 40)⟩,⟨(R Z1180 u88 88),(R Z4904 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2084,(R Z5709 u100 100),Z2084,Z2084⟩,⟨(R u90 Z3004 90),Z6498,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z579,(R Z4152 u100 100),(R Z7386 u118 118),Z579⟩,⟨Z1401,Z5062,Z1401,Z1401⟩,⟨(R Z2319 u46 46),Z5872,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3177,(R Z6700 u46 46),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3462,(R Z6870 u46 46),(R u65 Z29 65)⟩,⟨(R u15 Z765 15),Z4640,Z7631,(R u15 Z765 15)⟩,⟨Z1644,Z5266,Z1644,Z1644⟩,⟨(R u113 Z2623 113),Z6122,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3645,(R Z7068 u88 88),(R u1 Z200 1)⟩,⟨Z992,Z4807,(R (R Z7838 u46 46) u118 118),Z992⟩,⟨(R Z1918 u102 102),(R Z5598 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2852 127),(R Z6335 u46 46),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3883,(R Z7235 u82 82),(R u1 Z424 1)⟩,⟨(R Z1208 u22 22),(R Z4934 u76 76),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2131,Z5746,Z2131,Z2131⟩,⟨(R u127 Z3045 127),(R Z6555 u46 46),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4244,Z7426,(R u79 Z656 79)⟩,⟨(R u90 Z1435 90),(R Z5117 u100 100),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2393,Z5954,Z2393,Z2393⟩,⟨(R Z3228 u118 118),Z6733,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3510,(R Z6899 u118 118),(R u65 Z63 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4712 u112 112),(R Z7665 u118 118),(R (R Z886 u22 22) u26 26)⟩,⟨Z1712,(R Z5303 u112 112),Z1712,Z1712⟩,⟨Z2671,(R Z6161 u118 118),Z2671,Z2671⟩⟩,⟨⟨(R u38 Z256 38),Z3719,Z7108,(R u38 Z256 38)⟩,⟨(R Z1045 u22 22),Z4846,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1977,Z5637,Z1977,Z1977⟩,⟨Z2912,(R (R Z6388 u46 46) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R Z480 u26 26),(R Z4012 u100 100),(R (R Z7287 u46 46) u82 82),(R Z480 u26 26)⟩,⟨(R u90 Z1320 90),(R (R Z4992 u76 76) u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2169,(R Z5780 u100 100),Z2169,Z2169⟩,⟨(R Z3096 u44 44),Z6591,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z697 u46 46),(R Z4354 u112 112),(R Z7504 u88 88),(R Z697 u46 46)⟩,⟨Z1491,Z5147,Z1491,Z1491⟩,⟨(R u49 Z2509 49),Z5991,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),(R Z6756 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3550,(R Z6980 u118 118),(R u65 Z116 65)⟩,⟨Z950,(R (R Z4747 u76 76) u112 112),(R Z7730 u118 118),Z950⟩,⟨Z1787,Z5451,Z1787,Z1787⟩,⟨Z2700,(R (R Z6218 u46 46) u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u15 Z320 15),Z3774,Z7160,(R u15 Z320 15)⟩,⟨Z1132,(R Z4879 u112 112),Z1132,Z1132⟩,⟨(R u40 Z2037 40),(R Z5669 u100 100),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2961,(R Z6442 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z518 15),(R Z4078 u76 76),Z7331,(R u15 Z518 15)⟩,⟨Z1355,(R (R Z5032 u76 76) u112 112),Z1355,Z1355⟩,⟨(R u108 Z2218 108),Z5836,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3117 108),(R Z6659 u46 46),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z720,(R Z4476 u100 100),(R (R Z7529 u88 88) u118 118),Z720⟩,⟨Z1529,Z5190,Z1529,Z1529⟩,⟨(R u113 Z2535 113),Z6031,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),(R Z6797 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3418,Z6840,(R u1 Z12 1)⟩,⟨(R u79 Z751 79),(R Z4568 u100 100),(R (R Z7566 u88 88) u118 118),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5245,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6091,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨Z165,Z3616,(R Z7036 u118 118),Z165⟩,⟨Z979,(R Z4774 u100 100),Z7767,Z979⟩,⟨(R u40 Z1837 40),(R Z5499 u112 112),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u63 Z2815 63),Z6282,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z390,Z3864,(R (R Z7207 u82 82) u88 88),Z390⟩,⟨Z1189,(R (R Z4911 u76 76) u100 100),Z1189,Z1189⟩,⟨Z2105,(R Z5716 u100 100),Z2105,Z2105⟩,⟨(R u90 Z3009 90),(R Z6520 u46 46),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z590 u44 44),Z4178,(R Z7395 u118 118),(R Z590 u44 44)⟩,⟨Z1411,(R Z5069 u112 112),Z1411,Z1411⟩,⟨Z2330,Z5891,Z2330,Z2330⟩,⟨Z3190,Z6706,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R Z6880 u46 46),(R u65 Z34 65)⟩,⟨(R u79 Z786 79),(R Z4658 u112 112),Z7643,(R u79 Z786 79)⟩,⟨Z1655,(R (R Z5273 u100 100) u112 112),Z1655,Z1655⟩,⟨(R u113 Z2634 113),Z6134,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3661,(R Z7083 u88 88),(R u1 Z211 1)⟩,⟨Z1005,Z4812,(R (R Z7849 u46 46) u118 118),Z1005⟩,⟨Z1923,(R Z5604 u112 112),Z1923,Z1923⟩,⟨Z2863,(R Z6343 u118 118),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z440 65),(R Z3934 u100 100),(R Z7249 u82 82),(R u65 Z440 65)⟩,⟨(R Z1259 u26 26),(R Z4955 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2136,Z5750,Z2136,Z2136⟩,⟨(R u127 Z3056 127),Z6560,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4320,Z7452,(R u79 Z660 79)⟩,⟨Z1452,Z5125,Z1452,Z1452⟩,⟨(R (R Z2398 u102 102) u112 112),Z5959,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3239 63),Z6737,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,(R (R Z6913 u46 46) u82 82),(R u65 Z70 65)⟩,⟨Z917,(R Z4720 u112 112),(R Z7682 u46 46),Z917⟩,⟨(R (R Z1759 u100 100) u102 102),Z5310,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2680,Z6166,Z2680,Z2680⟩⟩,⟨⟨(R u86 Z281 86),Z3739,(R Z7116 u118 118),(R u86 Z281 86)⟩,⟨(R u86 Z1052 86),Z4851,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2019,(R Z5648 u112 112),Z2019,Z2019⟩,⟨(R u49 Z2921 49),(R (R Z6395 u88 88) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z485 u26 26),Z4032,(R (R Z7292 u82 82) u118 118),(R Z485 u26 26)⟩,⟨(R u90 Z1327 90),(R (R Z5002 u76 76) u100 100),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u108 Z2175 108),(R (R Z5785 u100 100) u112 112),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3105 108),Z6606,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z707,Z4368,(R (R Z7510 u88 88) u118 118),Z707⟩,⟨Z1497,(R Z5155 u100 100),Z1497,Z1497⟩,⟨(R u49 Z2518 49),Z6006,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),(R Z6765 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3560,(R Z6997 u46 46),(R u65 Z127 65)⟩,⟨Z961,Z4751,Z7738,Z961⟩,⟨Z1809,(R Z5460 u112 112),Z1809,Z1809⟩,⟨(R u49 Z2712 49),(R Z6223 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3800,(R Z7170 u118 118),(R u79 Z335 79)⟩,⟨Z1141,(R Z4885 u112 112),Z1141,Z1141⟩,⟨(R u40 (R u38 Z2041 38) 40),(R Z5689 u112 112),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨Z2977,Z6455,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z530 15),(R Z4095 u76 76),(R Z7341 u118 118),(R u15 Z530 15)⟩,⟨Z1369,(R Z5040 u76 76),Z1369,Z1369⟩,⟨Z2230,(R Z5849 u112 112),Z2230,Z2230⟩,⟨(R u63 Z3128 63),(R Z6666 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4502,(R (R Z7535 u46 46) u88 88),(R u15 Z726 15)⟩,⟨(R u90 Z1533 90),Z5210,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2539 113),Z6042,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3297 127),(R Z6803 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R Z6846 u118 118),(R u65 Z21 65)⟩,⟨(R u79 Z757 79),(R Z4578 u100 100),(R Z7593 u46 46),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5255,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6096 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z179,Z3620,(R Z7047 u82 82),Z179⟩,⟨Z983,Z4781,(R (R Z7792 u46 46) u118 118),Z983⟩,⟨(R u38 Z1874 38),Z5506,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2834 127),(R Z6294 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3874,(R (R (R Z7213 u82 82) u88 88) u118 118),(R (R Z403 u88 88) u104 104)⟩,⟨Z1199,(R Z4919 u76 76),Z1199,Z1199⟩,⟨Z2110,Z5731,Z2110,Z2110⟩,⟨(R u63 Z3023 63),Z6534,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4204,(R Z7405 u88 88),(R u15 Z621 15)⟩,⟨(R Z1415 u26 26),Z5091,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2342,Z5907,Z2342,Z2342⟩,⟨(R Z3203 u46 46),(R Z6714 u82 82),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R Z6884 u82 82),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4678 u112 112),Z7649,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5288 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,Z6140,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z226 65),Z3696,(R (R Z7091 u46 46) u88 88),(R u65 Z226 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4831,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z1930 38),(R (R Z5613 u100 100) u112 112),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u40 Z2875 40),(R Z6358 u88 88),(R u40 Z2875 40),(R u40 Z2875 40)⟩⟩,⟨⟨(R u65 Z449 65),Z3980,(R (R Z7255 u82 82) u118 118),(R u65 Z449 65)⟩,⟨(R u90 Z1265 90),(R Z4980 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2156,(R Z5765 u100 100),Z2156,Z2156⟩,⟨(R u127 Z3063 127),Z6566,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z677,Z4327,(R Z7491 u88 88),Z677⟩,⟨Z1465,Z5135,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5970,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6744 u46 46),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3539,(R Z6947 u88 88),(R u1 Z91 1)⟩,⟨Z935,(R Z4733 u76 76),Z7686,Z935⟩,⟨(R Z1763 u102 102),(R Z5433 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2688,(R Z6182 u82 82),Z2688,Z2688⟩⟩,⟨⟨(R Z295 u102 102),Z3760,Z7131,(R Z295 u102 102)⟩,⟨Z1075,Z4856,Z1075,Z1075⟩,⟨(R Z2028 u104 104),(R Z5653 u100 100),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2940 113),Z6410,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 Z502 90),Z4040,(R Z7311 u88 88),(R u90 Z502 90)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5009 u76 76),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2179,(R Z5819 u112 112),Z2179,Z2179⟩,⟨(R u108 Z3109 108),(R Z6616 u46 46),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z712,Z4438,(R (R Z7518 u46 46) u88 88),Z712⟩,⟨Z1504,(R Z5174 u112 112),Z1504,Z1504⟩,⟨(R u113 Z2527 113),(R Z6015 u46 46),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),(R Z6775 u46 46),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z139,Z3578,Z7010,Z139⟩,⟨Z966,Z4757,(R Z7744 u46 46),Z966⟩,⟨(R Z1814 u100 100),(R Z5465 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2739 113),Z6234,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3823,(R Z7176 u82 82),(R u79 Z344 79)⟩,⟨Z1153,Z4891,Z1153,Z1153⟩,⟨(R u40 (R u38 Z2045 38) 40),Z5699,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R Z2990 u26 26),(R Z6478 u46 46),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4108 u76 76) u112 112),(R Z7360 u118 118),(R u79 Z555 79)⟩,⟨Z1388,(R (R Z5051 u76 76) u112 112),Z1388,Z1388⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),(R Z5857 u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨(R u127 Z3153 127),(R Z6691 u46 46),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4527,(R (R Z7542 u46 46) u88 88),(R u15 Z734 15)⟩,⟨(R u90 Z1538 90),Z5215,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2543 49),Z6058,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,Z6819,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,(R Z6854 u118 118),(R u65 Z25 65)⟩,⟨(R u15 Z761 15),Z4632,Z7622,(R u15 Z761 15)⟩,⟨Z1624,Z5261,Z1624,Z1624⟩,⟨(R u49 Z2610 49),Z6106,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3639,Z7058,(R (R Z191 u76 76) u100 100)⟩,⟨Z987,Z4801,(R Z7812 u46 46),Z987⟩,⟨Z1891,(R Z5588 u100 100),Z1891,Z1891⟩,⟨(R u127 Z2846 127),Z6314,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3879,(R Z7228 u82 82),(R u1 Z408 1)⟩,⟨(R Z1203 u22 22),(R Z4926 u76 76),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2119,Z5737,Z2119,Z2119⟩,⟨(R u63 Z3031 63),Z6540,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4224,Z7413,(R u79 Z645 79)⟩,⟨Z1425,Z5099,Z1425,Z1425⟩,⟨Z2347,(R Z5938 u46 46),Z2347,Z2347⟩,⟨(R Z3224 u118 118),Z6725,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3500,Z6892,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4696 u112 112),(R Z7656 u46 46),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5297,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2667,(R Z6155 u46 46),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z237 65),Z3704,Z7101,(R u65 Z237 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4837,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z5628 u112 112),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R Z6370 u88 88),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z459,Z4000,(R Z7269 u82 82),Z459⟩,⟨Z1287,(R (R Z4987 u76 76) u112 112),Z1287,Z1287⟩,⟨(R u108 Z2165 108),(R (R Z5770 u100 100) u112 112),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3082,(R Z6586 u46 46),Z3082,Z3082⟩⟩,⟨⟨(R Z693 u46 46),Z4340,(R Z7500 u88 88),(R Z693 u46 46)⟩,⟨Z1470,Z5141,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5978,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3545,Z6970,(R u1 Z103 1)⟩,⟨Z940,(R Z4739 u76 76),Z7694,Z940⟩,⟨Z1774,Z5441,Z1774,Z1774⟩,⟨(R Z2696 u100 100),(R Z6195 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u15 Z314 15),Z3765,Z7136,(R u15 Z314 15)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R Z4864 u100 100) u112 112),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5660,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u113 Z2953 113),(R Z6434 u46 46),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4056 u76 76),(R (R Z7318 u88 88) u118 118),(R Z507 u76 76)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R (R (R Z5017 u76 76) u100 100) u112 112),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2189,(R Z5832 u112 112),Z2189,Z2189⟩,⟨(R u108 Z3113 108),(R Z6623 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z716,Z4460,(R Z7523 u88 88),Z716⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5179 u112 112),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2531 113),(R Z6022 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R Z6791 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z150,Z3591,(R Z7023 u46 46),Z150⟩,⟨Z971,(R Z4764 u112 112),(R Z7755 u46 46),Z971⟩,⟨Z1821,(R Z5472 u100 100),Z1821,Z1821⟩,⟨(R u38 Z2756 38),Z6250,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z356,Z3847,(R Z7185 u82 82),Z356⟩,⟨Z1168,(R Z4900 u112 112),Z1168,Z1168⟩,⟨(R u40 Z2049 40),(R Z5704 u112 112),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u90 Z2998 90),(R Z6486 u118 118),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z567,Z4124,Z7374,Z567⟩,⟨Z1393,(R Z5055 u76 76),Z1393,Z1393⟩,⟨Z2295,(R Z5864 u112 112),Z2295,Z2295⟩,⟨(R u127 Z3164 127),(R (R Z6695 u46 46) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4542,(R Z7554 u88 88),(R u79 Z742 79)⟩,⟨Z1542,Z5220,Z1542,Z1542⟩,⟨(R u49 Z2547 49),Z6067,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3345,Z6826,Z3345,Z3345⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,Z6836,(R u1 Z6 1)⟩,⟨(R u79 Z747 79),Z4551,(R (R Z7563 u46 46) u88 88),(R u79 Z747 79)⟩,⟨Z1553,Z5239,Z1553,Z1553⟩,⟨(R u113 Z2569 113),(R Z6086 u46 46),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z161,Z3613,(R (R Z7032 u46 46) u118 118),Z161⟩,⟨Z976,Z4771,(R (R Z7764 u46 46) u118 118),Z976⟩,⟨(R u40 Z1830 40),Z5492,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2806,(R Z6278 u46 46),Z2806,Z2806⟩⟩,⟨⟨Z370,Z3860,(R (R Z7204 u82 82) u88 88),Z370⟩,⟨Z1181,(R Z4906 u76 76),Z1181,Z1181⟩,⟨Z2090,(R (R Z5713 u100 100) u112 112),Z2090,Z2090⟩,⟨(R u90 Z3006 90),Z6510,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z582,Z4160,Z7387,Z582⟩,⟨Z1402,(R Z5063 u100 100),Z1402,Z1402⟩,⟨Z2326,Z5875,Z2326,Z2326⟩,⟨Z3182,(R Z6702 u118 118),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3463,(R Z6872 u118 118),(R u65 Z30 65)⟩,⟨(R u15 Z766 15),Z4642,(R Z7632 u118 118),(R u15 Z766 15)⟩,⟨Z1645,Z5267,Z1645,Z1645⟩,⟨(R u113 Z2624 113),Z6126,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3647,Z7072,(R u1 Z201 1)⟩,⟨Z994,(R Z4809 u112 112),(R Z7839 u46 46),Z994⟩,⟨(R Z1919 u102 102),Z5600,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2855,(R Z6336 u46 46),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z426 1),Z3884,(R (R Z7236 u82 82) u118 118),(R u1 Z426 1)⟩,⟨Z1235,(R Z4935 u76 76),Z1235,Z1235⟩,⟨Z2133,(R Z5747 u112 112),Z2133,Z2133⟩,⟨(R u127 Z3049 127),(R Z6556 u46 46),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4247,Z7447,(R u79 Z657 79)⟩,⟨Z1438,Z5120,Z1438,Z1438⟩,⟨(R (R Z2395 u102 102) u112 112),Z5955,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R Z3229 u118 118),(R Z6734 u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3512,Z6900,(R u65 Z65 65)⟩,⟨(R Z887 u22 22),(R Z4714 u112 112),(R Z7674 u46 46),(R Z887 u22 22)⟩,⟨(R u38 Z1723 38),(R Z5307 u112 112),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2672,(R Z6162 u118 118),Z2672,Z2672⟩⟩,⟨⟨(R u38 Z262 38),Z3722,Z7112,(R u38 Z262 38)⟩,⟨(R Z1046 u22 22),Z4847,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 Z1978 40),(R Z5639 u112 112),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2914 49),(R Z6390 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z482 u26 26),Z4018,(R (R (R Z7288 u46 46) u82 82) u118 118),(R Z482 u26 26)⟩,⟨(R u90 Z1321 90),(R Z4995 u76 76),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2170,(R Z5781 u100 100),Z2170,Z2170⟩,⟨Z3099,(R Z6594 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z702,(R Z4356 u112 112),(R Z7506 u88 88),Z702⟩,⟨Z1494,(R Z5149 u100 100),Z1494,Z1494⟩,⟨(R u49 Z2511 49),Z5994,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),(R (R Z6760 u46 46) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3553,Z6981,(R u65 Z117 65)⟩,⟨Z951,(R Z4748 u76 76),Z7731,Z951⟩,⟨Z1788,(R Z5454 u100 100),Z1788,Z1788⟩,⟨(R u49 Z2701 49),(R (R Z6219 u46 46) u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3787,(R Z7167 u46 46),(R u79 Z328 79)⟩,⟨Z1133,Z4880,Z1133,Z1133⟩,⟨(R u40 Z2038 40),(R Z5670 u100 100),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2965,Z6446,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z519 15),(R Z4080 u76 76),Z7333,(R u15 Z519 15)⟩,⟨Z1356,(R Z5033 u76 76),Z1356,Z1356⟩,⟨(R u108 Z2219 108),(R Z5839 u112 112),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3119,(R Z6660 u46 46),Z3119,Z3119⟩⟩,⟨⟨Z721,Z4492,(R Z7530 u88 88),Z721⟩,⟨Z1530,Z5191,Z1530,Z1530⟩,⟨(R u113 Z2536 113),(R Z6034 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),(R Z6798 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3420,Z6842,(R u1 Z18 1)⟩,⟨(R u79 Z752 79),(R Z4572 u100 100),Z7577,(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5247,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,Z6092,Z2594,Z2594⟩⟩,⟨⟨Z166,Z3617,(R Z7037 u82 82),Z166⟩,⟨Z980,Z4776,(R Z7768 u118 118),Z980⟩,⟨(R Z1842 u44 44),(R Z5503 u112 112),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u63 Z2824 63),(R Z6286 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z400 u88 88),Z3866,(R (R Z7209 u82 82) u88 88),(R Z400 u88 88)⟩,⟨Z1190,(R Z4914 u76 76),Z1190,Z1190⟩,⟨Z2107,Z5725,Z2107,Z2107⟩,⟨(R u90 Z3010 90),Z6522,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z618,Z4182,Z7396,Z618⟩,⟨Z1412,Z5070,Z1412,Z1412⟩,⟨Z2338,Z5895,Z2338,Z2338⟩,⟨Z3195,(R Z6710 u118 118),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z35,Z3488,(R Z6881 u118 118),Z35⟩,⟨(R u79 Z787 79),(R Z4660 u112 112),Z7644,(R u79 Z787 79)⟩,⟨(R Z1656 u88 88),(R Z5274 u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2635 113),Z6135,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3672,(R Z7085 u88 88),(R u1 Z213 1)⟩,⟨Z1006,Z4826,(R Z7850 u46 46),Z1006⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5605,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u40 Z2871 40),Z6346,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3958 u112 112),(R Z7251 u82 82),(R u65 Z441 65)⟩,⟨(R Z1260 u26 26),(R (R Z4956 u76 76) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2144,Z5751,Z2144,Z2144⟩,⟨(R u127 Z3057 127),(R Z6562 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z669,Z4322,(R Z7457 u46 46),Z669⟩,⟨Z1453,(R Z5128 u100 100),Z1453,Z1453⟩,⟨(R Z2399 u102 102),(R Z5962 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3242 63),Z6738,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z88,Z3524,(R Z6914 u82 82),Z88⟩,⟨Z922,Z4722,(R (R Z7683 u46 46) u118 118),Z922⟩,⟨(R (R Z1760 u100 100) u102 102),Z5311,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2682,(R Z6170 u82 82),Z2682,Z2682⟩⟩,⟨⟨(R u86 Z285 86),Z3756,Z7117,(R u86 Z285 86)⟩,⟨(R u86 Z1053 86),Z4852,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2024 u104 104),(R Z5649 u112 112),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2927 49),(R Z6398 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4034 u112 112),(R Z7307 u88 88),(R u90 Z491 90)⟩,⟨(R u90 Z1330 90),(R Z5005 u76 76),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u108 Z2176 108),(R Z5786 u100 100),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3106,Z6607,Z3106,Z3106⟩⟩,⟨⟨Z708,Z4424,(R Z7511 u88 88),Z708⟩,⟨Z1499,(R Z5156 u100 100),Z1499,Z1499⟩,⟨(R u49 Z2524 49),Z6007,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,Z6767,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3561,(R Z6999 u118 118),(R u65 Z128 65)⟩,⟨Z963,Z4753,(R Z7739 u118 118),Z963⟩,⟨Z1811,Z5461,Z1811,Z1811⟩,⟨(R u49 Z2717 49),(R (R Z6226 u82 82) u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3813,Z7171,(R u79 Z340 79)⟩,⟨Z1148,Z4886,Z1148,Z1148⟩,⟨(R u40 (R u38 Z2042 38) 40),Z5691,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨Z2986,Z6458,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z531 15),(R Z4098 u76 76),Z7356,(R u15 Z531 15)⟩,⟨Z1370,(R Z5041 u76 76),Z1370,Z1370⟩,⟨Z2241,Z5850,Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R Z6667 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4514 u100 100),(R Z7536 u88 88),(R u15 Z730 15)⟩,⟨(R u86 Z1534 86),Z5211,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2540 113),(R Z6046 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3299 127),(R (R Z6804 u88 88) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,Z6847,(R u65 Z22 65)⟩,⟨Z758,(R Z4580 u100 100),Z7596,Z758⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5257,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),Z6098,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3632,(R Z7050 u82 82),(R Z188 u76 76)⟩,⟨Z984,Z4782,(R Z7793 u46 46),Z984⟩,⟨(R u38 Z1875 38),Z5507,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2837 127),Z6298,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3875,(R (R Z7214 u82 82) u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨Z1200,(R Z4922 u76 76),Z1200,Z1200⟩,⟨Z2112,(R Z5734 u112 112),Z2112,Z2112⟩,⟨(R u63 Z3024 63),Z6535,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4208,(R (R Z7407 u46 46) u88 88),(R u15 Z622 15)⟩,⟨(R u90 Z1421 90),(R Z5092 u100 100),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2343,Z5911,Z2343,Z2343⟩,⟨Z3209,(R Z6717 u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,Z6889,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4680 u112 112),(R Z7650 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5289,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2658,Z6146,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z227 65),Z3697,(R Z7092 u88 88),(R u65 Z227 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4834 u112 112),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u38 Z1931 38),(R Z5614 u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u40 Z2878 40),(R Z6362 u88 88),(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨(R u65 Z450 65),Z3983,(R Z7256 u82 82),(R u65 Z450 65)⟩,⟨(R u90 Z1267 90),(R (R Z4981 u76 76) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5766 u100 100),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3071,Z6567,Z3071,Z3071⟩⟩,⟨⟨Z682,Z4328,(R Z7495 u88 88),Z682⟩,⟨Z1466,Z5136,Z1466,Z1466⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5971,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R Z6746 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3540,(R Z6949 u88 88),(R u1 Z92 1)⟩,⟨Z936,(R Z4734 u76 76),Z7688,Z936⟩,⟨Z1765,Z5436,Z1765,Z1765⟩,⟨Z2691,(R Z6186 u82 82),Z2691,Z2691⟩⟩,⟨⟨Z300,Z3762,(R Z7133 u46 46),Z300⟩,⟨(R u86 Z1110 86),Z4857,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2029,Z5655,Z2029,Z2029⟩,⟨(R u113 Z2943 113),Z6411,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z503,Z4046,(R Z7314 u88 88),Z503⟩,⟨(R u90 Z1337 90),(R Z5010 u76 76),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2180,(R Z5824 u112 112),Z2180,Z2180⟩,⟨Z3110,Z6619,Z3110,Z3110⟩⟩,⟨⟨Z713,Z4440,(R Z7519 u88 88),Z713⟩,⟨Z1510,Z5175,Z1510,Z1510⟩,⟨(R u113 Z2528 113),(R Z6016 u46 46),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),Z6776,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z141,Z3579,(R Z7012 u46 46),Z141⟩,⟨Z967,(R Z4758 u100 100),Z7745,Z967⟩,⟨(R Z1815 u100 100),(R (R Z5469 u100 100) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2743 113),(R Z6238 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3830,(R Z7178 u82 82),(R u79 Z346 79)⟩,⟨Z1154,(R Z4894 u112 112),Z1154,Z1154⟩,⟨(R u40 (R u38 Z2046 38) 40),Z5700,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z2992,(R Z6479 u46 46),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z556 79),(R Z4112 u76 76),Z7361,(R u79 Z556 79)⟩,⟨Z1389,(R (R Z5052 u76 76) u112 112),Z1389,Z1389⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z5858 u112 112),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3154 127),(R Z6692 u46 46),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4534,(R (R Z7544 u88 88) u118 118),(R u15 Z735 15)⟩,⟨(R u90 Z1539 90),Z5216,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2544 49),Z6062,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3320,Z6820,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,Z6855,(R u65 Z26 65)⟩,⟨(R u15 Z762 15),(R Z4634 u112 112),(R (R Z7628 u46 46) u118 118),(R u15 Z762 15)⟩,⟨Z1629,Z5262,Z1629,Z1629⟩,⟨Z2619,Z6110,Z2619,Z2619⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3641,Z7062,(R (R Z192 u76 76) u100 100)⟩,⟨Z988,Z4802,(R (R Z7813 u46 46) u118 118),Z988⟩,⟨Z1897,Z5591,Z1897,Z1897⟩,⟨(R u127 Z2847 127),Z6318,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3880,(R Z7229 u82 82),(R u1 Z414 1)⟩,⟨(R Z1204 u22 22),(R (R Z4927 u76 76) u100 100),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2121,(R Z5739 u112 112),Z2121,Z2121⟩,⟨(R u63 Z3035 63),Z6546,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4232,Z7420,(R u79 Z646 79)⟩,⟨Z1429,Z5100,Z1429,Z1429⟩,⟨Z2380,Z5943,Z2380,Z2380⟩,⟨(R Z3225 u118 118),(R Z6727 u46 46),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3501,Z6893,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4700,Z7657,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5299 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2668,(R Z6156 u46 46),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z238 65),Z3706,Z7104,(R u65 Z238 65)⟩,⟨Z1023,Z4838,Z1023,Z1023⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z5634 u112 112),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R Z6378 u88 88),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z460,Z4004,(R (R Z7270 u82 82) u118 118),Z460⟩,⟨(R u90 Z1315 90),(R Z4988 u76 76),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u108 Z2166 108),(R Z5771 u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3084,(R Z6587 u46 46),Z3084,Z3084⟩⟩,⟨⟨(R Z694 u46 46),Z4344,(R Z7501 u88 88),(R Z694 u46 46)⟩,⟨Z1471,(R Z5144 u112 112),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5982,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),(R Z6752 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3546,Z6972,(R u1 Z104 1)⟩,⟨Z941,(R Z4740 u76 76),Z7702,Z941⟩,⟨Z1783,Z5443,Z1783,Z1783⟩,⟨(R Z2697 u100 100),(R Z6198 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u15 Z315 15),Z3767,(R Z7143 u118 118),(R u15 Z315 15)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z4865 u100 100),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5661,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u113 Z2955 113),(R Z6435 u46 46),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z512,(R Z4064 u76 76),(R Z7319 u88 88),Z512⟩,⟨Z1341,(R (R Z5018 u76 76) u100 100),Z1341,Z1341⟩,⟨(R Z2212 u44 44),(R Z5833 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3114 108),(R Z6624 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z717,Z4462,(R Z7525 u88 88),Z717⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5187 u112 112),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2532 113),(R Z6023 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),(R Z6794 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z155,Z3593,Z7024,Z155⟩,⟨Z972,Z4765,Z7756,Z972⟩,⟨Z1822,(R Z5484 u112 112),Z1822,Z1822⟩,⟨(R u38 Z2761 38),Z6254,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z359,Z3848,(R (R Z7186 u82 82) u118 118),Z359⟩,⟨(R Z1176 u88 88),Z4901,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u40 Z2050 40),Z5705,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u90 Z3001 90),Z6490,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z573,Z4130,(R Z7375 u118 118),Z573⟩,⟨Z1394,Z5058,Z1394,Z1394⟩,⟨Z2312,(R Z5869 u112 112),Z2312,Z2312⟩,⟨(R u127 Z3165 127),(R (R Z6696 u46 46) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4544,(R (R Z7555 u88 88) u118 118),(R u79 Z743 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5221,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2548 49),Z6070,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3347,(R Z6827 u118 118),Z3347,Z3347⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34260 ok34260)
