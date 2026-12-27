import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s39791 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 846758098370002964) (lf 57349)) (node (lf 1237135) (lf 131954483036272) (lf 1237135) (lf 1237135)) (node (lf 1477237857281687620) (lf 8855446047466539712540) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 110016824881924623630630988) (lf 9298239996915272777818) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 2885902347) (lf 3359055) (lf 16375513124) (lf 2885902347)) (node (lf 8633913991695749628042) (lf 1080983770423492698) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998018190) (lf 119860592590926) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880243) (lf 11140849702) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 3416479) (lf 1098979471933341752) (lf 10134659219)) (node (lf 65424633258023) (lf 9298167898639304491024) (lf 65424633258023) (lf 65424633258023)) (node (lf 1126021967331868874) (lf 963882482523619404) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16712114361) (lf 127556167467100) (lf 16712114361) (lf 16712114361))) (node (node (lf 12416393367) (lf 89620667170844) (lf 129755928952906) (lf 12416393367)) (node (lf 1423205656064114716) (lf 8855446045267516456984) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7852564517) (lf 1117010363385823296) (lf 7852564517) (lf 7852564517)) (node (lf 2023663) (lf 111056849027080) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1204359) (lf 3309867) (lf 129752305074196) (lf 1204359)) (node (lf 10805813401) (lf 1135014320695902262) (lf 10805813401) (lf 10805813401)) (node (lf 120410416455883) (lf 13691682892) (lf 120410416455883) (lf 120410416455883)) (node (lf 1135039063399416012) (lf 108864469516296) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 9887797112474035109892) (lf 3490139) (lf 8707709970787567370278) (lf 9887797112474035109892)) (node (lf 131403384971407) (lf 8264825971336519286800) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728661) (lf 138555109113976) (lf 1728661) (lf 1728661)) (node (lf 139104664576181) (lf 105015709040696) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1243008891726479364) (lf 878287698908119056) (lf 945859281344299068) (lf 1243008891726479364)) (node (lf 9076653868811560468630) (lf 10201071640) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861148) (lf 981884780365217846) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846250203) (lf 9932275720) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 1474723) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 136349911810076) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 8855355999663247949896) (lf 15638257863) (lf 15638257863)) (node (lf 8657838145) (lf 666609715228344332) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 97862709297188) (lf 4630618117)) (node (lf 1315106069256880132) (lf 136350381572160) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59928551710789) (lf 136351656640566) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943823) (lf 945860934504169484) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154255887) (lf 3342691) (lf 8560136020396645777450) (lf 3154255887)) (node (lf 133603213615283) (lf 123154966773776) (lf 133603213615283) (lf 133603213615283)) (node (lf 16577650839) (lf 837769598329110582) (lf 16577650839) (lf 16577650839)) (node (lf 7986896951) (lf 1564740) (lf 7986896951) (lf 7986896951))) (node (node (lf 12147990677) (lf 878287699444989976) (lf 8560235109484052758588) (lf 12147990677)) (node (lf 16711622837) (lf 1080962876816883736) (lf 16711622837) (lf 16711622837)) (node (lf 140752589668512) (lf 8265123229802647207990) (lf 140752589668512) (lf 140752589668512)) (node (lf 114852675792889672121417788) (lf 846770192460890120) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85835946946058649289785356) (lf 13826023502) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 55530505183301) (lf 9150404801462079504412) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282196226605860028488) (lf 9298276015816687157320) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3350935) (lf 828739303424589836) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 108856349327396) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 1135019269370642508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129756131049612) (lf 16643981376) (lf 129756131049612) (lf 129756131049612)) (node (lf 16175194349) (lf 105015306240036) (lf 16175194349) (lf 16175194349))) (node (node (lf 10035172900632860393480) (lf 3539313) (lf 11946131506) (lf 10035172900632860393480)) (node (lf 134702859493557) (lf 8265042144118633463824) (lf 134702859493557) (lf 134702859493557)) (node (lf 1843353) (lf 112162266251328) (lf 1843353) (lf 1843353)) (node (lf 70926621122617) (lf 14094426194) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12282159239) (lf 981891931351760920) (lf 129749620588612) (lf 12282159239)) (node (lf 138001394393259) (lf 1116976278525181976) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 1008916274136809536) (lf 1892515) (lf 1892515)) (node (lf 1056887) (lf 1062952873400696840) (lf 1056887) (lf 1056887))) (node (node (lf 270351) (lf 900827139535339566) (lf 270351) (lf 270351)) (node (lf 127007486189767) (lf 9150485866255372320796) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742763) (lf 8855446074954330406990) (lf 7315742763) (lf 7315742763)) (node (lf 3178773) (lf 1044912086343974924) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 90119) (lf 3260709) (lf 7748479269057321205780) (lf 90119)) (node (lf 8191210140627507527822) (lf 100066497396790) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 9298239962830412316700) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590604) (lf 9298276029010826690656) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11476770955) (lf 3539279) (lf 134148203970596) (lf 11476770955)) (node (lf 61026049777679) (lf 1080987068958376032) (lf 61026049777679) (lf 61026049777679)) (node (lf 50033618214931) (lf 123159664394326) (lf 50033618214931) (lf 50033618214931)) (node (lf 9224480056519836713138) (lf 860288695843356722) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 3383707) (lf 909828285973217336) (lf 14161207443)) (node (lf 101717107957927) (lf 702645109048705048) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 1135019268364009548) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302812360888) (lf 1099008064269221996) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12416458905) (lf 918841536836894748) (lf 129756465823826) (lf 12416458905)) (node (lf 139100905971869) (lf 95667980976156) (lf 139100905971869) (lf 139100905971869)) (node (lf 16443613413) (lf 1117012562409111616) (lf 16443613413) (lf 16443613413)) (node (lf 1958079) (lf 15570108424) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335435) (lf 3522863) (lf 1062930883168403476) (lf 1335435)) (node (lf 15100813465) (lf 963872585778118714) (lf 15100813465) (lf 15100813465)) (node (lf 120410282221707) (lf 15033860192) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584211051) (lf 115461539381256) (lf 7584211051) (lf 7584211051))) (node (node (lf 112710479093899) (lf 3318163) (lf 108862791794726) (lf 112710479093899)) (node (lf 16174669969) (lf 8043483056850111528976) (lf 16174669969) (lf 16174669969)) (node (lf 1761367) (lf 981883686490947630) (lf 1761367) (lf 1761367)) (node (lf 139104933028021) (lf 101161445851192) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10268876947) (lf 107214464483344) (lf 1098981670956597308) (lf 10268876947)) (node (lf 66524279136281) (lf 117657945423896) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 1135007169977516086) (lf 778319) (lf 778319)) (node (lf 2072701) (lf 101158828146696) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 13087719478) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705601592) (lf 7600842270470639566876) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781959) (lf 8265069196502723313736) (lf 16577781959) (lf 16577781959)) (node (lf 17249018097) (lf 846753699786424332) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 891813885987192868) (lf 10000375941)) (node (lf 30239724199943) (lf 963880284506996808) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928551710733) (lf 112162668904506) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040714415) (lf 846758098034458644) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301985295) (lf 3342697) (lf 1098971775351947306) (lf 5301985295)) (node (lf 6863008549520194945170) (lf 98965710700560) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1843415) (lf 981884786405228598) (lf 1843415) (lf 1843415)) (node (lf 16712130791) (lf 12818546756) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677910035) (lf 819744752580083736) (lf 13288128580) (lf 1677910035)) (node (lf 33539064487979) (lf 7527091320773662916632) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 9150593966940080570422) (lf 876647) (lf 876647)) (node (lf 139105067180221) (lf 97861098684424) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914386186389) (lf 14631329882) (lf 103914386186389) (lf 103914386186389)) (node (lf 97926681079912863791333380) (lf 927827290380304412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257865) (lf 9150548943038434689100) (lf 15638257865) (lf 15638257865)) (node (lf 3293449) (lf 8560136003903971360780) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133852274697) (lf 3260743) (lf 6174572580) (lf 40133852274697)) (node (lf 15570763942) (lf 1008919579315667022) (lf 15570763942) (lf 15570763942)) (node (lf 61028197556295) (lf 119860189937736) (lf 61028197556295) (lf 61028197556295)) (node (lf 17248952553) (lf 111063492804644) (lf 17248952553) (lf 17248952553))) (node (node (lf 1224996691971768328) (lf 3342709) (lf 8707908135768241799218) (lf 1224996691971768328)) (node (lf 1098981675520925874) (lf 8043699229632225706000) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711950537) (lf 123157382692928) (lf 16711950537) (lf 16711950537)) (node (lf 13872496543863466164280) (lf 778332) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1253401) (lf 1080971123154092056) (lf 8560199086184591867974) (lf 1253401)) (node (lf 138001260044443) (lf 8043681219631762702360) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990851) (lf 981896874993221696) (lf 1990851) (lf 1990851)) (node (lf 974959) (lf 115454224400392) (lf 974959) (lf 974959))) (node (node (lf 188431) (lf 1080971124630487086) (lf 188431) (lf 188431)) (node (lf 118211393151111) (lf 8043699236229295472668) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726091) (lf 9298239990318203011150) (lf 15906726091) (lf 15906726091)) (node (lf 3375385) (lf 9932406804) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 548875) (lf 3211559) (lf 1044916484390289428) (lf 548875)) (node (lf 4362346525) (lf 927848737836482614) (lf 4362346525) (lf 4362346525)) (node (lf 50032947060747) (lf 109962840309806) (lf 50032947060747) (lf 50032947060747)) (node (lf 139104127639757) (lf 105012755791880) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11476885643) (lf 3293523) (lf 765703200681836582) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 1117024659922944112) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668770955282) (lf 123159932829786) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250681444) (lf 891817741525762098) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 1044936275599786040) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 8264843990133075312664) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605901) (lf 1080983769416859738) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389615675) (lf 846753699786227720) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378251) (lf 1008913529384468508) (lf 129757942218856) (lf 1946378251)) (node (lf 138551150198940) (lf 10469507100) (lf 138551150198940) (lf 138551150198940)) (node (lf 7986815079) (lf 1135030259721961536) (lf 7986815079) (lf 7986815079)) (node (lf 8658067569) (lf 1044950569250865160) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 7158066364012550996100) (lf 3309875) (lf 91264028819492) (lf 7158066364012550996100)) (node (lf 319523) (lf 1008908582051905594) (lf 319523) (lf 319523)) (node (lf 129206509461643) (lf 102266795671606) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449960527) (lf 860268902083624972) (lf 7449960527) (lf 7449960527))) (node (node (lf 112710479093893) (lf 3473761) (lf 129753513033766) (lf 112710479093893)) (node (lf 11289668611578869858322) (lf 100065222246416) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12617996332616565440534) (lf 918829986595995694) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104664461493) (lf 1004413780195098684) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 86321931657349) (lf 900827137522073616) (lf 111063291478076) (lf 86321931657349)) (node (lf 1405189058262908952) (lf 138548666662936) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1827023) (lf 9150485880549023481910) (lf 1827023) (lf 1827023)) (node (lf 70926889558109) (lf 294920) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 8043618171440365453450) (lf 1597504) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 918833290499686428) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 8855419050058031251528) (lf 1908841) (lf 1908841)) (node (lf 3162371) (lf 6789149493632830849036) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543577607) (lf 3473729) (lf 1062950674377408548) (lf 1543577607)) (node (lf 10847144912192639614982) (lf 1008916280780783688) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59929625468941) (lf 136351925076026) (lf 59929625468941) (lf 59929625468941)) (node (lf 70926084186217) (lf 12819005460) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892722831) (lf 3342701) (lf 6936804531906789441586) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 7527091316375616405520) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101255881) (lf 900822192135667770) (lf 15101255881) (lf 15101255881)) (node (lf 16577880247) (lf 13288333382) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691175955) (lf 89620398735384) (lf 1044946171204288580) (lf 3691175955)) (node (lf 67624059232299) (lf 8264961083723387158552) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892581) (lf 1008908577555349562) (lf 1892581) (lf 1892581)) (node (lf 139104664527037) (lf 101159633616904) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914654638221) (lf 16107724912) (lf 103914654638221) (lf 103914654638221)) (node (lf 47834058006599) (lf 1080949679992602652) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241481) (lf 8855446073854818779212) (lf 15638241481) (lf 15638241481)) (node (lf 3244301) (lf 1044912086343778316) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205143287027277830) (lf 3457353) (lf 13288128548) (lf 9740205143287027277830)) (node (lf 10994736874783047434250) (lf 981902379597906006) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12322920488879339913230) (lf 138551887888456) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679219) (lf 1826852) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 3449251) (lf 8560136028093227171896) (lf 1204243)) (node (lf 1098981675520925844) (lf 9298077826646756917264) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1794139) (lf 918844287226576968) (lf 1794139) (lf 1794139)) (node (lf 16712130805) (lf 15839256684) (lf 16712130805) (lf 16712130805))) (node (node (lf 31337759285257) (lf 10469269532) (lf 134153707094086) (lf 31337759285257)) (node (lf 9224227824150619963546) (lf 8043699234030272217112) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315726437) (lf 1135019264605519936) (lf 7315726437) (lf 7315726437)) (node (lf 2105591) (lf 134148203773960) (lf 2105591) (lf 2105591))) (node (node (lf 1319063) (lf 12080930880) (lf 1319063) (lf 1319063)) (node (lf 8486430125394151096454) (lf 9298077833243826683932) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250187) (lf 8855446079352376918102) (lf 16846250187) (lf 16846250187)) (node (lf 3391773) (lf 747678906567671828) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 909808494763917332) (lf 1204357)) (node (lf 6509830169) (lf 1008913531129298998) (lf 6509830169) (lf 6509830169)) (node (lf 99739700883462732043010058) (lf 12215287862) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 139104127590605) (lf 97862910623752) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1155085) (lf 3490135) (lf 828753595465138214) (lf 1155085)) (node (lf 11745419407) (lf 5756068777307456864272) (lf 11745419407) (lf 11745419407)) (node (lf 14698569875) (lf 136354475212896) (lf 14698569875) (lf 14698569875)) (node (lf 1675407239156768868) (lf 1044932977064927282) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 10182728842672787832836) (lf 109964249595939) (lf 9003074058645175894072) (lf 10182728842672787832836)) (node (lf 7010591510958326464662) (lf 95667712540696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555702301) (lf 837769590544482358) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980599003) (lf 1044912086343319560) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107127827) (lf 1135014318951071772) (lf 1062977062656868444) (lf 6107127827)) (node (lf 532543) (lf 117658213859356) (lf 532543) (lf 532543)) (node (lf 7986798631) (lf 7600977402648716738632) (lf 7986798631) (lf 7986798631)) (node (lf 8658034785) (lf 1099005860212703240) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483101701) (lf 3211577) (lf 11408850980) (lf 2483101701)) (node (lf 1400995) (lf 1135014320964337722) (lf 1400995) (lf 1400995)) (node (lf 8634058123378647646346) (lf 117659958689846) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194347) (lf 105012756250636) (lf 16175194347) (lf 16175194347))) (node (node (lf 918820095555379338) (lf 3162467) (lf 828755794488393770) (lf 918820095555379338)) (node (lf 102816619602099) (lf 112159850332176) (lf 102816619602099) (lf 102816619602099)) (node (lf 16577650899) (lf 8265105211006091182126) (lf 16577650899) (lf 16577650899)) (node (lf 2023543) (lf 1098983325056270396) (lf 2023543) (lf 2023543))) (node (node (lf 10268876933) (lf 1008913528579162128) (lf 12617220156) (lf 10268876933)) (node (lf 136901614297269) (lf 918833290231250968) (lf 136901614297269) (lf 136901614297269)) (node (lf 12987084341976450695200) (lf 8265069186607118663734) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68726792364093) (lf 134148203511816) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537050976269) (lf 13691543628) (lf 33537050976269) (lf 33537050976269)) (node (lf 680003) (lf 1080962877085319196) (lf 680003) (lf 680003)) (node (lf 13282196226605860044900) (lf 9150593976835685220424) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3285391) (lf 6936804511016068513804) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 103360267517988) (lf 11208351879)) (node (lf 12282290311) (lf 1135017070347386952) (lf 12282290311) (lf 12282290311)) (node (lf 130305886871693) (lf 13825065024) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657395039200723052) (lf 1044916484390510612) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892706439) (lf 3441009) (lf 11945934898) (lf 13892706439)) (node (lf 103915996995733) (lf 918813493921579024) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430052505) (lf 981886985428484154) (lf 14430052505) (lf 14430052505)) (node (lf 9150697582724241866934) (lf 1098987173548294214) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282175639) (lf 918841536568459288) (lf 15838576708) (lf 12282175639)) (node (lf 103916399648939) (lf 927825091357048856) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876131) (lf 918844280247222336) (lf 1876131) (lf 1876131)) (node (lf 1153060609606910140) (lf 12616957960) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 846764701413228692) (lf 16913031292) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 98530627489893313900199942) (lf 7896107269240841109532) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150666052579048063176) (lf 9298239989218691383372) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440913) (lf 9395994636) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2885787659) (lf 3342667) (lf 14093533220) (lf 2885787659)) (node (lf 837765199679471754) (lf 1117010368419266646) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532684431) (lf 123158993305676) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577896691) (lf 129755190755364) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422740499) (lf 3187075) (lf 12348588088) (lf 3422740499)) (node (lf 65424767508531) (lf 8265105194513416765456) (lf 65424767508531) (lf 65424767508531)) (node (lf 104576584825608357357895706) (lf 1008916279774150728) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283625) (lf 16375513183) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10330428900450345598996) (lf 878297595318222876) (lf 8707908146763358076998) (lf 10330428900450345598996)) (node (lf 68723839311931) (lf 8265123213309972791320) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852630117) (lf 1135020364117164096) (lf 7852630117) (lf 7852630117)) (node (lf 2056439) (lf 108857825738760) (lf 2056439) (lf 2056439))) (node (node (lf 1269911) (lf 117660831875158) (lf 1269911) (lf 1269911)) (node (lf 57729259987013) (lf 8265123215508996046876) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 8855446081551400173658) (lf 1941613) (lf 1941613)) (node (lf 3359007) (lf 801722103706828820) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 7305757411287486660628) (lf 90117)) (node (lf 1564823) (lf 138551552802940) (lf 1564823) (lf 1564823)) (node (lf 1477237857281687560) (lf 9150593952646429409308) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 13429788193594314408036) (lf 9298276025712291807322) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033517067) (lf 3440975) (lf 1098993765584617508) (lf 5033517067)) (node (lf 1433647) (lf 1117012567442522202) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 123159127523406) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 105014769516586) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403094675) (lf 3506557) (lf 108863999754296) (lf 10403094675)) (node (lf 65424633159703) (lf 9150666003643397701648) (lf 65424633159703) (lf 65424633159703)) (node (lf 999919527894007962) (lf 981896881033134156) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17249018089) (lf 134153237332060) (lf 17249018089) (lf 17249018089))) (node (node (lf 101715631349909) (lf 900809546141335580) (lf 1062960569982353482) (lf 101715631349909)) (node (lf 103916399665309) (lf 9150593950447406153752) (lf 103916399665309) (lf 103916399665309)) (node (lf 6778560549) (lf 1135024762163740736) (lf 6778560549) (lf 6778560549)) (node (lf 2023647) (lf 1044946171204288520) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335431) (lf 3359023) (lf 134150351650836) (lf 1335431)) (node (lf 10805813393) (lf 102265520652346) (lf 10805813393) (lf 10805813393)) (node (lf 129206509478091) (lf 13825900622) (lf 129206509478091) (lf 129206509478091)) (node (lf 1135037413930598604) (lf 111063492804616) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9887797112474236461060) (lf 3178845) (lf 11140628518) (lf 9887797112474236461060)) (node (lf 8781505959233624260750) (lf 85771570872336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443400341) (lf 98967723966510) (lf 16443400341) (lf 16443400341)) (node (lf 16443662517) (lf 12819300408) (lf 16443662517) (lf 16443662517))) (node (node (lf 1243008891927830532) (lf 10939924496) (lf 103360267583548) (lf 1243008891927830532)) (node (lf 1515577) (lf 109961363914776) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 1008906378532094006) (lf 794719) (lf 794719)) (node (lf 16846250171) (lf 81370034634760) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 1474627) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 138548935098396) (lf 1564855) (lf 1564855)) (node (lf 15638257831) (lf 9150503904843137646664) (lf 15638257831) (lf 15638257831)) (node (lf 17249050873) (lf 81373255860236) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 1044932977064558628) (lf 2483200005)) (node (lf 1315106069256880132) (lf 136352529055808) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 42336231399437) (lf 138550679928886) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 1098983321835044876) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301739535) (lf 3178857) (lf 11409063978) (lf 5301739535)) (node (lf 102816619585683) (lf 131951059927056) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 100067638247478) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986798647) (lf 778308) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147925125) (lf 10939990040) (lf 1044938474623041596) (lf 12147925125)) (node (lf 16711622809) (lf 1116991673835913240) (lf 16711622809) (lf 16711622809)) (node (lf 843877) (lf 8855419040162426601526) (lf 843877) (lf 843877)) (node (lf 114852675792886373586534460) (lf 93463052107784) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736280084) (lf 14362632278) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 42336097181701) (lf 7379535384781250838556) (lf 42336097181701) (lf 42336097181701)) (node (lf 132506789404873) (lf 8043708269816829296716) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178761) (lf 846753700323491852) (lf 3178761) (lf 3178761)))) (node (node (node (lf 891803995751956615) (lf 3342661) (lf 111055641018404) (lf 891803995751956615)) (node (lf 1515687) (lf 963883583041880142) (lf 1515687) (lf 1515687)) (node (lf 129756131049612) (lf 16912449600) (lf 129756131049612) (lf 129756131049612)) (node (lf 16175194345) (lf 105015708942372) (lf 16175194345) (lf 16175194345))) (node (node (lf 10035172900632860393480) (lf 3178869) (lf 127555295051826) (lf 10035172900632860393480)) (node (lf 134702591025301) (lf 8855337954478412857360) (lf 134702591025301) (lf 134702591025301)) (node (lf 2040009) (lf 113261777895488) (lf 2040009) (lf 2040009)) (node (lf 66528306077753) (lf 14093639762) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642887) (lf 1008895936929988632) (lf 134148203970628) (lf 14429642887)) (node (lf 138001394393243) (lf 1134990677303099416) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990891) (lf 1080973869248479296) (lf 1990891) (lf 1990891)) (node (lf 1056879) (lf 108856349327368) (lf 1056879) (lf 1056879))) (node (node (lf 778273) (lf 918841538044854318) (lf 778273) (lf 778273)) (node (lf 113812943986823) (lf 9298059818845317169180) (lf 113812943986823) (lf 113812943986823)) (node (lf 7181262891) (lf 9150593980134220103758) (lf 7181262891) (lf 7181262891)) (node (lf 3277077) (lf 846758097832935444) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155655) (lf 3309861) (lf 846758099980615700) (lf 155655)) (node (lf 1318945) (lf 107214598045750) (lf 1318945) (lf 1318945)) (node (lf 50033081294923) (lf 9298275991627431346204) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788193594314358860) (lf 9298276037806919712880) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13624254603) (lf 3162451) (lf 1062977062656868388) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 1117015860944044099) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12470512453668972421186) (lf 131955757547606) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2007157) (lf 860290894866645042) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 3408255) (lf 12348784696) (lf 12013756563)) (node (lf 101717107957911) (lf 7379400274593406222360) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555817037) (lf 1008923976355545174) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056315) (lf 666609712007053320) (lf 2056315) (lf 2056315))) (node (node (lf 828750302635278484) (lf 927848736091652124) (lf 15570108508) (lf 828750302635278484)) (node (lf 103916332548252) (lf 12080873500) (lf 103916332548252) (lf 103916332548252)) (node (lf 134156258181349) (lf 1135026961187029056) (lf 134156258181349) (lf 134156258181349)) (node (lf 9445859000902036996286) (lf 15838576648) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597579) (lf 3162419) (lf 8707908119275567382548) (lf 1597579)) (node (lf 15100813457) (lf 963877535123947578) (lf 15100813457) (lf 15100813457)) (node (lf 129206375243915) (lf 16107602032) (lf 129206375243915) (lf 129206375243915)) (node (lf 7584211047) (lf 127556167467016) (lf 7584211047) (lf 7584211047))) (node (node (lf 86321394720901) (lf 3375457) (lf 111061815083046) (lf 86321394720901)) (node (lf 1974417) (lf 8264843985735028801552) (lf 1974417) (lf 1974417)) (node (lf 65426781003847) (lf 1008905284255219758) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641205941) (lf 1044940129259290680) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99516339626131) (lf 878301992559493136) (lf 108864268189756) (lf 99516339626131)) (node (lf 66524816023577) (lf 123155503644696) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843423) (lf 7527172402059630149686) (lf 1843423) (lf 1843423)) (node (lf 68727732084845) (lf 103358119837704) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627467) (lf 12483584058) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 819754098697355292) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 8855365006862502707272) (lf 16577781927) (lf 16577781927)) (node (lf 17249018081) (lf 76970377641996) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9933258885) (lf 3375425) (lf 12348489764) (lf 9933258885)) (node (lf 56628540203047) (lf 981894680869027912) (lf 56628540203047) (lf 56628540203047)) (node (lf 59929625468997) (lf 113262180548666) (lf 59929625468997) (lf 59929625468997)) (node (lf 8855513644349823500462) (lf 105013293121556) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956875) (lf 3178861) (lf 11409260586) (lf 9731956875)) (node (lf 8929061901273753084066) (lf 900818891184865296) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1761481) (lf 1008906384169500726) (lf 1761481) (lf 1761481)) (node (lf 16712130775) (lf 127556167467076) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677910023) (lf 878301993096364056) (lf 1062958370958917700) (lf 1677910023)) (node (lf 33539064487963) (lf 7600878297068635340824) (lf 33539064487963) (lf 33539064487963)) (node (lf 942183) (lf 9298167919530025418806) (lf 942183) (lf 942183)) (node (lf 141304224719085) (lf 11945787400) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914386186381) (lf 15033720928) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953940559313576148996) (lf 963856087936139292) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789388489) (lf 8265123241897275113548) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326217) (lf 8707709956493916209164) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9739988966106397196292) (lf 3293511) (lf 127550328700964) (lf 9739988966106397196292)) (node (lf 1400875) (lf 1080977173353726030) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 123158724870216) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153054011731837160) (lf 516132) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956877) (lf 3252619) (lf 846777889579302968) (lf 9731956877)) (node (lf 9002857885867424759956) (lf 8265060158517142978576) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101141145) (lf 131953475846208) (lf 15101141145) (lf 15101141145)) (node (lf 13872528070710259417144) (lf 1826908) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13745439023113) (lf 1116982327987077144) (lf 13288308806) (lf 13745439023113)) (node (lf 7010609527555859234970) (lf 8265042148516679974936) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990819) (lf 1008918473160097856) (lf 1990819) (lf 1990819)) (node (lf 909407) (lf 6174572552) (lf 909407) (lf 909407))) (node (node (lf 778255) (lf 1116999921649516590) (lf 778255) (lf 778255)) (node (lf 127008023044231) (lf 8265060165114212745244) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726059) (lf 8265123247394833252438) (lf 15906726059) (lf 15906726059)) (node (lf 3424537) (lf 945837291111481364) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 1062930883168206868) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 963870386754863158) (lf 6509830173) (lf 6509830173)) (node (lf 58829979639883) (lf 117659421818926) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091621) (lf 81370235961352) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624369291) (lf 3359063) (lf 93469628776486) (lf 13624369291)) (node (lf 11745452199) (lf 1117024662070427760) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 131956025983066) (lf 14698602707) (lf 14698602707)) (node (lf 1675407239156768882) (lf 12819251250) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 1220629) (lf 3539327) (lf 1062950674377703480) (lf 1220629)) (node (lf 135801968418983) (lf 8855139800492854706200) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398229021) (lf 1135026964945403994) (lf 51133398229021) (lf 51133398229021)) (node (lf 8255135803) (lf 76970377445384) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959660571) (lf 1080953531236483100) (lf 134155988795496) (lf 3959660571)) (node (lf 1135011022429913244) (lf 109961632350236) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7047274567) (lf 1117024657037197376) (lf 7047274567) (lf 7047274567)) (node (lf 8658067553) (lf 127550328897544) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1089541) (lf 3359031) (lf 11140382756) (lf 1089541)) (node (lf 352291) (lf 1008913531397734458) (lf 352291) (lf 352291)) (node (lf 8634058124478226456770) (lf 12214337590) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449927727) (lf 860285394758287372) (lf 7449927727) (lf 7449927727))) (node (node (lf 702640716170477700) (lf 3490145) (lf 134151559610406) (lf 702640716170477700)) (node (lf 11289920815357227327522) (lf 102264245534736) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 12618104422856248672278) (lf 1008901980485582894) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549813) (lf 12819333180) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516339658901) (lf 927848735286345744) (lf 909830484996472892) (lf 99516339658901)) (node (lf 1405189058732695576) (lf 819754098428919832) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1843297) (lf 7896125297933001785398) (lf 1843297) (lf 1843297)) (node (lf 68727329366109) (lf 115454224138248) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 13423108168) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 963869286773473308) (lf 565315) (lf 565315)) (node (lf 66528037642343) (lf 9150566955237920948296) (lf 66528037642343) (lf 66528037642343)) (node (lf 3187075) (lf 6936723446222775697420) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 1098979471933243428) (lf 2617319431)) (node (lf 12282355879) (lf 1080973874818842696) (lf 12282355879) (lf 12282355879)) (node (lf 12249052438445024641036) (lf 138550948364346) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13577380161132323242088) (lf 9932890132) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222795) (lf 3211631) (lf 101167015591986) (lf 11745222795)) (node (lf 103916265447603) (lf 7600878292670588829712) (lf 103916265447603) (lf 103916265447603)) (node (lf 16711950551) (lf 918836590645182522) (lf 16711950551) (lf 16711950551)) (node (lf 16577781975) (lf 945864786217418822) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838921751) (lf 107212584779800) (lf 14093533252) (lf 5838921751)) (node (lf 67623924949035) (lf 8855256894083166552088) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925349) (lf 8265042167208377647162) (lf 1925349) (lf 1925349)) (node (lf 1153060609606975724) (lf 12348489736) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 103914386137229) (lf 16644333688) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630687899719) (lf 1116978477548437532) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712081641) (lf 9150593979034708475980) (lf 16712081641) (lf 16712081641)) (node (lf 3293453) (lf 108861046964236) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205143287027277828) (lf 3490121) (lf 13556596772) (lf 9740205143287027277828)) (node (lf 10994736881380117200906) (lf 1008923970718318659) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717255) (lf 113263388508236) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896947) (lf 115461539381284) (lf 7986896947) (lf 7986896947))) (node (node (lf 1812111379) (lf 3473785) (lf 8707709980683172020280) (lf 1812111379)) (node (lf 1499191) (lf 8043708236831480463376) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 927851486481334344) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554745) (lf 15838576735) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 31338296188937) (lf 10940022812) (lf 8560235114981610897478) (lf 31338296188937)) (node (lf 9224227823600260169882) (lf 8855355973274968883224) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 963883575726948416) (lf 7852597349) (lf 7852597349)) (node (lf 2105583) (lf 909835981346619400) (lf 2105583) (lf 2105583))) (node (node (lf 1319055) (lf 13087703104) (lf 1319055) (lf 1319055)) (node (lf 8486466154191170060422) (lf 8043744272225569259548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250155) (lf 9150593984532266614870) (lf 16846250155) (lf 16846250155)) (node (lf 3440925) (lf 91269397528596) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 8707773011286746021908) (lf 1335429)) (node (lf 4362346513) (lf 1080971125167358006) (lf 4362346513) (lf 4362346513)) (node (lf 99740291179273090748661770) (lf 12483723322) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9298240007368016167116) (lf 105015708942344) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 42333143965709) (lf 3539287) (lf 101166210285606) (lf 42333143965709)) (node (lf 16040452263) (lf 83572547584016) (lf 16040452263) (lf 16040452263)) (node (lf 16309182611) (lf 138553498501216) (lf 16309182611) (lf 16309182611)) (node (lf 139104933028083) (lf 1062954527366152242) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182728842672787832836) (lf 113262784528419) (lf 891816085010546748) (lf 10182728842672787832836)) (node (lf 9076653869361651925158) (lf 12080840728) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057693) (lf 900819985864589366) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 81366276538376) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107127819) (lf 11678277678) (lf 9003074085033454960744) (lf 6107127819)) (node (lf 516155) (lf 119857237147676) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 7896125307828606435400) (lf 6912794663) (lf 6912794663)) (node (lf 8658034753) (lf 666609713080860684) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630585349) (lf 3277113) (lf 846774590507466788) (lf 4630585349)) (node (lf 1466531) (lf 109962102112320) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 119858981978166) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 12818939916) (lf 16175194343) (lf 16175194343))) (node (node (lf 918820095354028164) (lf 3195235) (lf 101166478721066) (lf 918820095354028164)) (node (lf 100617462112403) (lf 113259361976336) (lf 100617462112403) (lf 100617462112403)) (node (lf 14430134423) (lf 8855446057362144362542) (lf 14430134423) (lf 14430134423)) (node (lf 8121147507) (lf 108864469516356) (lf 8121147507) (lf 8121147507))) (node (node (lf 12147957909) (lf 1080971122617221136) (lf 127555966140476) (lf 12147957909)) (node (lf 12416639129) (lf 927840489486008344) (lf 12416639129) (lf 12416639129)) (node (lf 12987084341976450695200) (lf 9150512902146787754038) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672658419804) (lf 91264028819464) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129237020685) (lf 13690830915) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630403) (lf 819740898383806492) (lf 1630403) (lf 1630403)) (node (lf 13282160193960349040712) (lf 9298167929425630068808) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3293443) (lf 828739301813977100) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 1044938474622779428) (lf 13355835527)) (node (lf 15503646887) (lf 927853686511222860) (lf 15503646887) (lf 15503646887)) (node (lf 15839371466) (lf 14362001472) (lf 15839371466) (lf 15839371466)) (node (lf 1657395039200723048) (lf 1062954525352886292) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892968591) (lf 3457393) (lf 97862709444658) (lf 13892968591)) (node (lf 134702859460787) (lf 1008885487811166224) (lf 134702859460787) (lf 134702859460787)) (node (lf 16711868569) (lf 1008908583192756282) (lf 16711868569) (lf 16711868569)) (node (lf 2039929) (lf 13556768842) (lf 2039929) (lf 2039929))) (node (node (lf 14429659287) (lf 927848735823216664) (lf 16375513156) (lf 14429659287)) (node (lf 103916399648923) (lf 981868287690801176) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925351) (lf 927851479636181056) (lf 1925351) (lf 1925351)) (node (lf 1139548161054703804) (lf 945859281344233480) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 846764701413228684) (lf 107214464729134) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 98531217785703672605851654) (lf 8043681221830785957916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 9298276018015710412876) (lf 1925227) (lf 1925227)) (node (lf 3457297) (lf 127552744914956) (lf 3457297) (lf 3457297)))) (node (node (node (lf 5033271307) (lf 3391821) (lf 753700) (lf 5033271307)) (node (lf 1053944579064422562) (lf 1135024766928781398) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998051014) (lf 131955086458956) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846332147) (lf 134153237332004) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422773267) (lf 3219847) (lf 101161244327992) (lf 3422773267)) (node (lf 31339772698647) (lf 8265123208911926280208) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003407855819) (lf 1080973873812209736) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018101) (lf 115461539463250) (lf 17249018101) (lf 17249018101))) (node (node (lf 10330428900450345598984) (lf 107214464581660) (lf 9003056051943247773766) (lf 10330428900450345598984)) (node (lf 68723570860061) (lf 8855419023669752184856) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 981902372551442496) (lf 7315693637) (lf 7315693637)) (node (lf 2056431) (lf 1062958370958917640) (lf 2056431) (lf 2056431))) (node (node (lf 1269903) (lf 119859855130714) (lf 1269903) (lf 1269903)) (node (lf 40136939708425) (lf 8855419025868775440412) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930667) (lf 9150593986731289870426) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440927) (lf 6936804515414115024916) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 7453331363877431509012) (lf 155653)) (node (lf 1826967) (lf 837769597188259894) (lf 1826967) (lf 1826967)) (node (lf 15638012103) (lf 9298167905236374257692) (lf 15638012103) (lf 15638012103)) (node (lf 13429734148749317144652) (lf 9150666047623862812768) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9597722763) (lf 3457359) (lf 127550328897572) (lf 9597722763)) (node (lf 25841409253391) (lf 1135026965952036954) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 136353267253326) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 891817740988891178) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 3539325) (lf 891813887463702584) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 85772107743256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967331868826) (lf 1008918478797406284) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17249018041) (lf 1062977068226936936) (lf 17249018041) (lf 17249018041))) (node (node (lf 10805780629) (lf 900827138327379996) (lf 8707908148962381332554) (lf 10805780629)) (node (lf 139100906021045) (lf 9298167903037351002136) (lf 139100906021045) (lf 139100906021045)) (node (lf 15906709733) (lf 1008926169741606976) (lf 15906709733) (lf 15906709733)) (node (lf 2023615) (lf 14093533192) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597575) (lf 3440943) (lf 945837291782946836) (lf 1597575)) (node (lf 15100813469) (lf 900827140340645946) (lf 15100813469) (lf 15100813469)) (node (lf 113813212455051) (lf 14362771542) (lf 113813212455051) (lf 113813212455051)) (node (lf 1135039063399366860) (lf 1564680) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 86321394720907) (lf 3244381) (lf 1044926379994939430) (lf 86321394720907)) (node (lf 1433745) (lf 702640711002193936) (lf 1433745) (lf 1433745)) (node (lf 2007189) (lf 900818893198131246) (lf 2007189) (lf 2007189)) (node (lf 139104933028069) (lf 12348809272) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86321931657363) (lf 13087408144) (lf 1044938474622844988) (lf 86321931657363)) (node (lf 35737953558553) (lf 112160387203096) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 1080963973643763766) (lf 778331) (lf 778331)) (node (lf 16846119099) (lf 1062930883167813640) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 1597620) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 783712101364776988) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 9298077857433082495048) (lf 16040911047) (lf 16040911047)) (node (lf 17249050865) (lf 8559955859918876213260) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630683653) (lf 3244349) (lf 846777889042399268) (lf 4630683653)) (node (lf 1315106069256880132) (lf 918844288233209928) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59929625469003) (lf 12482773050) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911055) (lf 105013292859412) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301723147) (lf 3211625) (lf 945849385739649066) (lf 5301723147)) (node (lf 133603213631667) (lf 136349106503696) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116066455) (lf 900819993112412214) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 1826884) (lf 7986667575) (lf 7986667575))) (node (node (lf 6641530511650192507012) (lf 13087473688) (lf 8707908141265799938108) (lf 6641530511650192507012)) (node (lf 1116994424628740248) (lf 819738699360550936) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 876645) (lf 9150566945342316298294) (lf 876645) (lf 876645)) (node (lf 139105067245805) (lf 11408850952) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736280076) (lf 14362894422) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953940561512800755778) (lf 900805692213428252) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16175145191) (lf 8265069198701746569292) (lf 16175145191) (lf 16175145191)) (node (lf 3211529) (lf 7453331359479384997900) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13745036271623) (lf 3162439) (lf 557092) (lf 13745036271623)) (node (lf 1908903) (lf 981897981551394894) (lf 1908903) (lf 1908903)) (node (lf 15839371404) (lf 112163608428616) (lf 15839371404) (lf 15839371404)) (node (lf 16175177961) (lf 12818350116) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224996691971784716) (lf 3277173) (lf 129754318340146) (lf 1224996691971784716)) (node (lf 134702859460757) (lf 9150485859658302554128) (lf 134702859460757) (lf 134702859460757)) (node (lf 1646745) (lf 117659824472128) (lf 1646745) (lf 1646745)) (node (lf 13872528070710259515496) (lf 14966997074) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429905047) (lf 1008889885857701912) (lf 1062977062656868420) (lf 14429905047)) (node (lf 102816351084699) (lf 7527172385566955733016) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 1117002666804314176) (lf 1925315) (lf 1925315)) (node (lf 1056863) (lf 111055641018376) (lf 1056863) (lf 1056863))) (node (node (lf 221207) (lf 927848737299611694) (lf 221207) (lf 221207)) (node (lf 127007083520135) (lf 7600977378459460927516) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040960235) (lf 9298167932724164952142) (lf 16040960235) (lf 16040960235)) (node (lf 3293461) (lf 81368424153108) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548871) (lf 3326245) (lf 9932668948) (lf 548871)) (node (lf 2214830105) (lf 900827140072210486) (lf 2214830105) (lf 2214830105)) (node (lf 58829174317131) (lf 12081020974) (lf 58829174317131) (lf 58829174317131)) (node (lf 139104396091627) (lf 12818571300) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476787339) (lf 3195219) (lf 1099005860212703268) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 1117015865977405536) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12470404365078690807826) (lf 136353804124246) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727597867123) (lf 105015306387506) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161240211) (lf 3441023) (lf 127555697705016) (lf 14161240211)) (node (lf 135802102669491) (lf 7526974227183351070744) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 1135024765922148438) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615731) (lf 76968229961736) (lf 8389615731) (lf 8389615731))) (node (node (lf 1269787) (lf 963877533110681628) (lf 15838576732) (lf 1269787)) (node (lf 138551150198964) (lf 100066027552796) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892455) (lf 1080987063388209216) (lf 1892455) (lf 1892455)) (node (lf 2105473) (lf 16375513096) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335443) (lf 3227955) (lf 828753594659684388) (lf 1335443)) (node (lf 1008894837687255184) (lf 981886984287633466) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 129207314800843) (lf 16644472952) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 129755190755336) (lf 7584211023) (lf 7584211023))) (node (node (lf 112709673787525) (lf 3408225) (lf 115459861659686) (lf 112709673787525)) (node (lf 16107552912) (lf 9297861653864642740240) (lf 16107552912) (lf 16107552912)) (node (lf 47834326425623) (lf 8043618181331607306286) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114357) (lf 1098983324787834936) (lf 16712114357) (lf 16712114357))) (node (node (lf 10537312403) (lf 837759150552727568) (lf 8560181066288524214332) (lf 10537312403)) (node (lf 1405158271937331224) (lf 131951596797976) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1827035) (lf 7896107283534492270646) (lf 1827035) (lf 1827035)) (node (lf 68727732084829) (lf 4563697672) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14698111115) (lf 13087752250) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 98966516006940) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 8265105225299742343240) (lf 15503777959) (lf 15503777959)) (node (lf 17248952545) (lf 9395535884) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1105927) (lf 3408193) (lf 101161244229668) (lf 1105927)) (node (lf 10846928735012479320070) (lf 981894683016511560) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 51132458639373) (lf 123157785346106) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974385) (lf 81370236354580) (lf 1974385) (lf 1974385))) (node (node (lf 9731956871) (lf 3244397) (lf 127554758180906) (lf 9731956871)) (node (lf 8929043885775664726162) (lf 963869285968166928) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2040023) (lf 1080963978207559734) (lf 2040023) (lf 2040023)) (node (lf 16712130743) (lf 129755190755396) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691192343) (lf 837759151089598488) (lf 1098987168514752580) (lf 3691192343)) (node (lf 67624059232307) (lf 7896026202248525037592) (lf 67624059232307) (lf 67624059232307)) (node (lf 942187) (lf 9150666024534118629430) (lf 942187) (lf 942187)) (node (lf 141304224719037) (lf 1062947375842476040) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88521223348365) (lf 15033983072) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953940561512599404548) (lf 981870486714056732) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175145189) (lf 9150566957436944203852) (lf 16175145189) (lf 16175145189)) (node (lf 3178765) (lf 9395798028) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740205138888510980100) (lf 3342663) (lf 129749620391972) (lf 9740205138888510980100)) (node (lf 58827831894059) (lf 1117005970372755534) (lf 58827831894059) (lf 58827831894059)) (node (lf 12322920488879339946054) (lf 131954818023496) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1990771) (lf 1564708) (lf 1990771) (lf 1990771))) (node (node (lf 10805715085) (lf 3375481) (lf 103366441533496) (lf 10805715085)) (node (lf 1098979476296319124) (lf 8855355968876922372112) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711753881) (lf 136351522422848) (lf 16711753881) (lf 16711753881)) (node (lf 13872528070710125199416) (lf 15570821224) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 31337759301641) (lf 1116999920173121560) (lf 127556637229126) (lf 31337759301641)) (node (lf 9224227824150620029098) (lf 9150485864056349065240) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8929278100447367282850) (lf 1080976068271767616) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 115457138689183988937637950) (lf 127550328700936) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86441664369572614215221262) (lf 1135014320159031342) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489772093634) (lf 8855355975473992138780) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943819) (lf 8855419057754612645974) (lf 16040943819) (lf 16040943819)) (node (lf 3490073) (lf 81370034765844) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 108861583835156) (lf 1106053)) (node (lf 2214797329) (lf 963877534855512118) (lf 2214797329) (lf 2214797329)) (node (lf 50033081278475) (lf 123156980039726) (lf 50033081278475) (lf 50033081278475)) (node (lf 132507057823949) (lf 12818087944) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13624500363) (lf 3424599) (lf 97867675353126) (lf 13624500363)) (node (lf 11745452175) (lf 1135039060579942512) (lf 11745452175) (lf 11745452175)) (node (lf 14430134419) (lf 138553095848026) (lf 14430134419) (lf 14430134419)) (node (lf 1675405039932162148) (lf 945860937054306354) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 15944596496403) (lf 1335363) (lf 1098979471933538360) (lf 15944596496403)) (node (lf 135801968418967) (lf 9150287705672744402968) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725718605853) (lf 1080987067951743072) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 9395339272) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107144219) (lf 1080971123422527516) (lf 134156257230956) (lf 6107144219)) (node (lf 138551150149788) (lf 112160655638556) (lf 138551150149788) (lf 138551150149788)) (node (lf 7047274535) (lf 1135039055815114816) (lf 7047274535) (lf 7047274535)) (node (lf 8658067521) (lf 129749620588552) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 872488965) (lf 3424567) (lf 91265639432228) (lf 872488965)) (node (lf 417827) (lf 1080971125435793466) (lf 417827) (lf 417827)) (node (lf 8043708269824413548682) (lf 109963377180726) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449731119) (lf 860288693293219852) (lf 7449731119) (lf 7449731119))) (node (node (lf 7526974222789667537028) (lf 3514795) (lf 801734196724121642) (lf 7526974222789667537028)) (node (lf 11289920813158002606098) (lf 9664200720) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12618104422856248573974) (lf 1135002771931004974) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16443547829) (lf 1004418178241675324) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537345173) (lf 963877532305375248) (lf 8707773033276978577468) (lf 10537345173)) (node (lf 12416639157) (lf 98966247571480) (lf 12416639157) (lf 12416639157)) (node (lf 1585337444088922204) (lf 9150503894947532996662) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 68727329366077) (lf 6174310408) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537051025429) (lf 13423370312) (lf 33537051025429) (lf 33537051025429)) (node (lf 581699) (lf 981883685282988060) (lf 581699) (lf 581699)) (node (lf 66528037642341) (lf 9298140907827865796680) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195139) (lf 91268860657676) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 103358656905252) (lf 4764803079)) (node (lf 11745419399) (lf 1117002671837872200) (lf 11745419399) (lf 11745419399)) (node (lf 12249124496039062568972) (lf 13422362688) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577380161132323242088) (lf 14966489108) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706443) (lf 3285391) (lf 8560136024794692288562) (lf 13892706443)) (node (lf 101716973740181) (lf 8264961079325340647440) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101255833) (lf 927843789899939898) (lf 15101255833) (lf 15101255833)) (node (lf 16577781943) (lf 1044943978019749958) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893331) (lf 900827138058944536) (lf 753732) (lf 10268893331)) (node (lf 94905178124558541550665754) (lf 900803493190172696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 9298059835337991585850) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131196) (lf 103358656905224) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6936696433977169445004) (lf 16644595832) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 47833655336967) (lf 1134992876326354972) (lf 47833655336967) (lf 47833655336967)) (node (lf 16175145161) (lf 9298167931624653324364) (lf 16175145161) (lf 16175145161)) (node (lf 3326221) (lf 111060070252556) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1138699) (lf 3162443) (lf 111056849027108) (lf 1138699)) (node (lf 102816082649227) (lf 1008923977362178134) (lf 102816082649227) (lf 102816082649227)) (node (lf 113813078204559) (lf 117661435084876) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332403) (lf 12818546724) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422724115) (lf 3506553) (lf 9002857885863061717048) (lf 3422724115)) (node (lf 31339772796967) (lf 8265069165716397735952) (lf 31339772796967) (lf 31339772796967)) (node (lf 50033349713947) (lf 963880283500363848) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130793) (lf 15839518828) (lf 16712130793) (lf 16712130793))) (node (node (lf 84626873552489231146975240) (lf 10469531676) (lf 1044943972181180486) (lf 84626873552489231146975240)) (node (lf 1548349) (lf 9150503878454858579992) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 1008919572671742016) (lf 7047258181) (lf 7047258181)) (node (lf 2105567) (lf 13288128520) (lf 2105567) (lf 2105567))) (node (node (lf 1564833) (lf 109964250480712) (lf 1564833) (lf 1564833)) (node (lf 8486466157489704943750) (lf 8265105201110486532124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 9298167937122211463254) (lf 15772246187) (lf 15772246187)) (node (lf 3490077) (lf 8707610881700160389140) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 9932865556) (lf 1597573)) (node (lf 6509830161) (lf 1116992774085738550) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233316286277107722) (lf 1474624) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1135039063399416036) (lf 101161445556232) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9887797105876965343236) (lf 3359067) (lf 846767993974652966) (lf 9887797105876965343236)) (node (lf 16040452239) (lf 810731505474273296) (lf 16040452239) (lf 16040452239)) (node (lf 8929206034056095482002) (lf 136355548954736) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641320629) (lf 1098983324385181746) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1243008891927830546) (lf 123158389325859) (lf 909830483788464188) (lf 1243008891927830546)) (node (lf 9076653869361651925142) (lf 100065759117336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718491165) (lf 918834384642506806) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846315739) (lf 846758097832804360) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 13087653934) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 123155772080156) (lf 516151) (lf 516151)) (node (lf 16040927463) (lf 8043699260418551283784) (lf 16040927463) (lf 16040927463)) (node (lf 8657969249) (lf 6124985642184786214924) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 97861098684452) (lf 1409392645)) (node (lf 160531180961796) (lf 119857706909760) (lf 160531180961796) (lf 160531180961796)) (node (lf 1679437) (lf 123157516910646) (lf 1679437) (lf 1679437)) (node (lf 16175194319) (lf 9396019212) (lf 16175194319) (lf 16175194319))) (node (node (lf 918820095555379332) (lf 3228003) (lf 846770192997908522) (lf 918820095555379332)) (node (lf 133602945179827) (lf 117657408552976) (lf 133602945179827) (lf 133602945179827)) (node (lf 16577650887) (lf 9150593962542034059310) (lf 16577650887) (lf 16577650887)) (node (lf 8121147479) (lf 111063492804676) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339626117) (lf 1116999919636250640) (lf 129754989428796) (lf 99516339626117)) (node (lf 16711622839) (lf 981883685014552600) (lf 16711622839) (lf 16711622839)) (node (lf 1585337444088922144) (lf 8265105215404137693238) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 114852675792889672658419772) (lf 945847186716147720) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569877) (lf 13691805772) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663171) (lf 7527091322972686172188) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004680) (lf 9150666034429723279432) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3318163) (lf 7453313345080875483148) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 1062952873400696868) (lf 11208417415)) (node (lf 15503515783) (lf 963882483530252364) (lf 15503515783) (lf 15503515783)) (node (lf 13758972044) (lf 15033172032) (lf 13758972044) (lf 13758972044)) (node (lf 1657395039200706664) (lf 1098983322371915796) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 7600842263877932630150) (lf 3482023) (lf 1044932977064706098) (lf 7600842263877932630150)) (node (lf 134702322573461) (lf 7527172381168909221904) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843401) (lf 1080966177230815290) (lf 1843401) (lf 1843401)) (node (lf 66528440393785) (lf 14966931530) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12282159251) (lf 963859940656201752) (lf 115454895603780) (lf 12282159251)) (node (lf 138001394393267) (lf 1008889885857677336) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990887) (lf 963880277192015936) (lf 1990887) (lf 1990887)) (node (lf 1153060609204256956) (lf 103360267517960) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 846763051944411276) (lf 878301994572759086) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217821732469624815622) (lf 8265042150715703230492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 8265105228598277226574) (lf 7449976939) (lf 7449976939)) (node (lf 3490065) (lf 129751768203276) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2885804043) (lf 3457357) (lf 15570108452) (lf 2885804043)) (node (lf 1053937981793255562) (lf 1008926176385433690) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 999912930287337614) (lf 136353133035596) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662515) (lf 11140587558) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570256915) (lf 3375485) (lf 1044936275599589432) (lf 5570256915)) (node (lf 65424767508519) (lf 9298140877041540218896) (lf 65424767508519) (lf 65424767508519)) (node (lf 120410684874907) (lf 1135017069340753992) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283577) (lf 1044950575089516626) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 101715094462613) (lf 878301993364799516) (lf 13556744266) (lf 101715094462613)) (node (lf 68723839311901) (lf 9150566928849641881624) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693605) (lf 1008923970718318656) (lf 7315693605) (lf 7315693605)) (node (lf 2056415) (lf 1098987168514752520) (lf 2056415) (lf 2056415))) (node (node (lf 1564827) (lf 123157383241824) (lf 1564827) (lf 1564827)) (node (lf 57729259986953) (lf 9150566931048665137180) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792478797) (lf 9298167939321234718810) (lf 68726792478797) (lf 68726792478797)) (node (lf 3473695) (lf 101165002326036) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 103364025614356) (lf 286725)) (node (lf 1564815) (lf 878304194132918326) (lf 1564815) (lf 1564815)) (node (lf 15570903238) (lf 9150666010240467468316) (lf 15570903238) (lf 15570903238)) (node (lf 13429788193594314408012) (lf 9298240000213807661152) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 10403029131) (lf 3490127) (lf 129749620588580) (lf 10403029131)) (node (lf 61026049810471) (lf 1080987066810892384) (lf 61026049810471) (lf 61026049810471)) (node (lf 63228026216531) (lf 138552290541646) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 11409285162) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 3359103) (lf 111063023042616) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 6715317487938654404632) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126021967331803290) (lf 1080976072835465292) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16712016057) (lf 1099005865245966440) (lf 16712016057) (lf 16712016057))) (node (node (lf 12416393365) (lf 918823944650850332) (lf 14093615186) (lf 12416393365)) (node (lf 139100906021021) (lf 9150666008041444212760) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443580645) (lf 1080983764853276736) (lf 16443580645) (lf 16443580645)) (node (lf 1958111) (lf 753672) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1204363) (lf 3506479) (lf 1044916484390486036) (lf 1204363)) (node (lf 10805780625) (lf 927848738104918074) (lf 10805780625) (lf 10805780625)) (node (lf 129207314784459) (lf 14631207002) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 778248) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787531) (lf 3277149) (lf 1062940778772856870) (lf 112709673787531)) (node (lf 1974447) (lf 7526974222785304559632) (lf 1974447) (lf 1974447)) (node (lf 16376283284) (lf 918833291707645998) (lf 16376283284) (lf 16376283284)) (node (lf 16980582645) (lf 945860937456959544) (lf 16980582645) (lf 16980582645))) (node (node (lf 99516071190675) (lf 878297594512916496) (lf 1062952873400762428) (lf 99516071190675)) (node (lf 66524816023607) (lf 113259898847256) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 1116992771199598646) (lf 778327) (lf 778327)) (node (lf 9298289549712696230074) (lf 91262015537160) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 12215148598) (lf 12550627475) (lf 12550627475)) (node (lf 11806208975238779568160) (lf 7527055294175667142684) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911015) (lf 7896134315027861192776) (lf 16040911015) (lf 16040911015)) (node (lf 17249050849) (lf 828739301008506892) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630814725) (lf 3277117) (lf 101159633616932) (lf 4630814725)) (node (lf 1368103) (lf 927851487487967304) (lf 1368103) (lf 1368103)) (node (lf 51132458688525) (lf 109963645616186) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911023) (lf 860285395295158292) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301723143) (lf 3309929) (lf 1044928579018194986) (lf 5301723143)) (node (lf 133602945163411) (lf 138548129792016) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798001593970114710) (lf 918834391621926966) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 115461539381316) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237015) (lf 107214464548888) (lf 909835981346619460) (lf 1237015)) (node (lf 1531963) (lf 7379517368183718068248) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 8855446061760190873654) (lf 942181) (lf 942181)) (node (lf 139105067245757) (lf 846774590507466760) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86322065875085) (lf 14631067738) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953832472922519257092) (lf 918820090991345692) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16712016103) (lf 8043744298613848326220) (lf 16712016103) (lf 16712016103)) (node (lf 3260681) (lf 103363488743436) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13745036271621) (lf 3211591) (lf 115454224400420) (lf 13745036271621)) (node (lf 1908921) (lf 1008919572671742019) (lf 1908921) (lf 1908921)) (node (lf 1695823) (lf 113263120072776) (lf 1695823) (lf 1695823)) (node (lf 17248952557) (lf 108864469516324) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971784712) (lf 3309941) (lf 134152364916786) (lf 1224996691971784712)) (node (lf 846777897163571348) (lf 7896125277042280857616) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 2039961) (lf 119858847760448) (lf 2039961) (lf 2039961)) (node (lf 13872528070710259515448) (lf 1564764) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7896026202252887867526) (lf 1008913529116033048) (lf 1099005860212703300) (lf 7896026202252887867526)) (node (lf 138001260109995) (lf 7896107267041817853976) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 1135017065582231616) (lf 1925283) (lf 1925283)) (node (lf 1007727) (lf 557064) (lf 1007727) (lf 1007727))) (node (node (lf 221199) (lf 1008913530592428078) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 7896125283639350624284) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 9150666037728258162766) (lf 16846266603) (lf 16846266603)) (node (lf 3326229) (lf 909808493555646484) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 81370035027988) (lf 155659)) (node (lf 2214830097) (lf 918841538581725238) (lf 2214830097) (lf 2214830097)) (node (lf 58829979623499) (lf 11677466670) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507057873101) (lf 127556167467103) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624270987) (lf 3277139) (lf 6936741474914936373286) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 1135030264486920288) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512451469747699730) (lf 138552827412566) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936103172250681444) (lf 97862910771250) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161436819) (lf 3473791) (lf 129754720993336) (lf 14161436819)) (node (lf 135802102669463) (lf 8043483061248158040088) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555816989) (lf 1008926175378800730) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615707) (lf 828739301008310280) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946378259) (lf 981891931620196380) (lf 16375513180) (lf 1946378259)) (node (lf 1135011022429913244) (lf 102265050841116) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7449944167) (lf 1117015860944044096) (lf 7449944167) (lf 7449944167)) (node (lf 8658067577) (lf 115454895603720) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597587) (lf 3277107) (lf 846767993437601828) (lf 1597587)) (node (lf 303139) (lf 981891933633462330) (lf 303139) (lf 303139)) (node (lf 120410416439435) (lf 16912908412) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584210991) (lf 134153237331976) (lf 7584210991) (lf 7584210991))) (node (node (lf 112710479126669) (lf 3440993) (lf 127554489745446) (lf 112710479126669)) (node (lf 1466419) (lf 12080775184) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672326) (lf 900815587818078254) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980549861) (lf 105015977476156) (lf 16980549861) (lf 16980549861))) (node (node (lf 12147925139) (lf 878304191582781456) (lf 8707755018878469062716) (lf 12147925139)) (node (lf 1405189058732695606) (lf 136349643374616) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1827031) (lf 8855337975369133785142) (lf 1827031) (lf 1827031)) (node (lf 70926889558125) (lf 108856349065224) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698373275) (lf 1335360) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 900818891990171676) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9076870068535266164902) (lf 8265123239698251857992) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 1157563659344281824) (lf 1098955282677268492) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 1044936275599491108) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 1008916274136809539) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551661581) (lf 131953878499386) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946281) (lf 909832138022010900) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745239183) (lf 3309933) (lf 129753781469226) (lf 11745239183)) (node (lf 8929061900174174208146) (lf 1008905282241953808) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1761433) (lf 1116992775226589238) (lf 1761433) (lf 1761433)) (node (lf 16577880279) (lf 134153237332036) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838675991) (lf 878304192119652376) (lf 13556596804) (lf 5838675991)) (node (lf 33539064422427) (lf 8043600154838469885976) (lf 33539064422427) (lf 33539064422427)) (node (lf 106994141370981130044981282) (lf 900822184887844922) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224653501) (lf 846777889042399240) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914654638229) (lf 16107462768) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630279) (lf 1008892084880932892) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 9298140910026889052236) (lf 16712016101) (lf 16712016101)) (node (lf 3195149) (lf 76971988516876) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740205143286557491204) (lf 3375433) (lf 134148203773988) (lf 9740205143286557491204)) (node (lf 10994736881380318601250) (lf 1135020368882270286) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12322920488879339945998) (lf 136352864600136) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679251) (lf 778276) (lf 7852679251) (lf 7852679251))) (node (node (lf 87970662170764) (lf 3424633) (lf 846777891189915704) (lf 87970662170764)) (node (lf 1098981675319574676) (lf 9150503874056812068880) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1117015867253129368) (lf 138550545711168) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 136905775554793) (lf 15570108511) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 18143619751945) (lf 1135014318682636312) (lf 129755660517446) (lf 18143619751945)) (node (lf 9224227824150620029082) (lf 9298059816646293913624) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 1117004865827602496) (lf 1876069) (lf 1876069)) (node (lf 2105595) (lf 129749620391944) (lf 2105595) (lf 2105595))) (node (node (lf 1319067) (lf 102266662314042) (lf 1319067) (lf 1319067)) (node (lf 7896134315035445444742) (lf 9150503880653881835548) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943787) (lf 9298140915524447191126) (lf 16040943787) (lf 16040943787)) (node (lf 3375389) (lf 1044916484390027284) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 111060607123476) (lf 1138821)) (node (lf 4362346521) (lf 981891933365026870) (lf 4362346521) (lf 4362346521)) (node (lf 58829979607051) (lf 136351119769646) (lf 58829979607051) (lf 58829979607051)) (node (lf 139104396091597) (lf 105015306240008) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7453250302387237781643) (lf 3473751) (lf 6936804525309719674918) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 1135043458626453624) (lf 16040452267) (lf 16040452267)) (node (lf 16309248211) (lf 131956428636256) (lf 16309248211) (lf 16309248211)) (node (lf 1675407238955417700) (lf 105015306584114) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 15944596496389) (lf 13087703075) (lf 9003056044246666379320) (lf 15944596496389)) (node (lf 135801968320663) (lf 9297861658262689251352) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057741) (lf 1135030263480287328) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980599019) (lf 76971988058120) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959644179) (lf 1116999920441557020) (lf 1062964968028864594) (lf 3959644179)) (node (lf 1564735) (lf 113260167282716) (lf 1564735) (lf 1564735)) (node (lf 7449927719) (lf 1135043453861691456) (lf 7449927719) (lf 7449927719)) (node (lf 8658034801) (lf 1062977062656868360) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 1098969576328445988) (lf 1409359877)) (node (lf 1368227) (lf 1116994973108994106) (lf 1368227) (lf 1368227)) (node (lf 8634004080183119200394) (lf 112162400469046) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110620845065368920025317422) (lf 846753702135431180) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 918813498284261508) (lf 3539297) (lf 97867943788586) (lf 918813498284261508)) (node (lf 11289920815357025861650) (lf 109960827043856) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14430134471) (lf 8265042160611307880494) (lf 14430134471) (lf 14430134471)) (node (lf 9298276040563618513076) (lf 105015977672764) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 99516071190661) (lf 981891930814890000) (lf 115461338054716) (lf 99516071190661)) (node (lf 101717107974297) (lf 900818891721736216) (lf 101717107974297) (lf 101717107974297)) (node (lf 1585320401457348640) (lf 9298077847537477845046) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 68727329235005) (lf 129749620129800) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 18143888187405) (lf 13690830883) (lf 18143888187405) (lf 18143888187405)) (node (lf 614467) (lf 1008905283047260188) (lf 614467) (lf 614467)) (node (lf 66528037642313) (lf 8855446071655795523656) (lf 66528037642313) (lf 66528037642313)) (node (lf 3219847) (lf 6936777489418304241676) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 12616957988) (lf 4765048839)) (node (lf 15503581351) (lf 1135017068199903304) (lf 15503581351) (lf 15503581351)) (node (lf 12249124504285601153036) (lf 13690830912) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657386792662171752) (lf 105013293318164) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745222791) (lf 3375473) (lf 8707709977384637136946) (lf 11745222791)) (node (lf 134702591025331) (lf 8855256889685120040976) (lf 134702591025331) (lf 134702591025331)) (node (lf 16711868617) (lf 963872586918969402) (lf 16711868617) (lf 16711868617)) (node (lf 16577650871) (lf 1062958376529264710) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893319) (lf 918823944382414872) (lf 15570108484) (lf 10268893319)) (node (lf 94905178124558541550600218) (lf 918817891968090136) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 9150666026733141884986) (lf 1876163) (lf 1876163)) (node (lf 1153060609606975676) (lf 891816085010481160) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 720662262378037388) (lf 16912769148) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630687948871) (lf 7527172387765978988572) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016073) (lf 9150666036628746534988) (lf 16712016073) (lf 16712016073)) (node (lf 3375377) (lf 115458116829196) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1812045835) (lf 3260747) (lf 1062960569982205988) (lf 1812045835)) (node (lf 129204361715851) (lf 1080981571400237142) (lf 129204361715851) (lf 129204361715851)) (node (lf 131405532717199) (lf 119860458373196) (lf 131405532717199) (lf 131405532717199)) (node (lf 7718199347) (lf 127556167467044) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 3539321) (lf 909828284765208632) (lf 5570207763)) (node (lf 31339772796951) (lf 9298086833846011674640) (lf 31339772796951) (lf 31339772796951)) (node (lf 67626072629275) (lf 981894682009878600) (lf 67626072629275) (lf 67626072629275)) (node (lf 16712130745) (lf 16376127604) (lf 16712130745) (lf 16712130745))) (node (node (lf 10330320810210796666888) (lf 13087506460) (lf 1062958370959097926) (lf 10330320810210796666888)) (node (lf 35738222026781) (lf 9150512885654113337368) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258149) (lf 1117005965339246656) (lf 7047258149) (lf 7047258149)) (node (lf 2105535) (lf 945864778902454280) (lf 2105535) (lf 2105535))) (node (node (lf 1826977) (lf 113262785364046) (lf 1826977) (lf 1826977)) (node (lf 1646665) (lf 9298122869240100470812) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 9150666042126304673878) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522845) (lf 765693305077186580) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3244331) (lf 127553281785876) (lf 1138823)) (node (lf 6510092321) (lf 1116999922186387510) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385788735498) (lf 13423247432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080994218402152652) (lf 12818350088) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9887797112474236461066) (lf 3391835) (lf 103365233573926) (lf 9887797112474236461066)) (node (lf 131403384971431) (lf 684626312492679184) (lf 131403384971431) (lf 131403384971431)) (node (lf 2007251) (lf 138554572243056) (lf 2007251) (lf 2007251)) (node (lf 16980549875) (lf 860290895269298232) (lf 16980549875) (lf 16980549875))) (node (node (lf 1243006692703223812) (lf 878285499884830736) (lf 12617023548) (lf 1243006692703223812)) (node (lf 9076653869361651826838) (lf 102264782405656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839492374438441861196) (lf 927841584031465526) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 16846315707) (lf 81368424022024) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 1474595) (lf 10537361555) (lf 10537361555)) (node (lf 516143) (lf 131951865233436) (lf 516143) (lf 516143)) (node (lf 16577798375) (lf 8265060189303468556360) (lf 16577798375) (lf 16577798375)) (node (lf 8657969217) (lf 6789068428839538032652) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 11945787428) (lf 2483134469)) (node (lf 160535408844834) (lf 123156241842240) (lf 160535408844834) (lf 160535408844834)) (node (lf 51132458688581) (lf 131953610063926) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194287) (lf 14966423564) (lf 16175194287) (lf 16175194287))) (node (node (lf 1171471) (lf 3309923) (lf 103365502009386) (lf 1171471)) (node (lf 102816485367955) (lf 119856431841296) (lf 102816485367955) (lf 102816485367955)) (node (lf 14430036119) (lf 9150666020136072118318) (lf 14430036119) (lf 14430036119)) (node (lf 8121147447) (lf 557119) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312389) (lf 1135014318145765392) (lf 134153036005436) (lf 10537312389)) (node (lf 12416622745) (lf 1008905282778824728) (lf 12416622745) (lf 12416622745)) (node (lf 17248821409) (lf 8855401025763917086774) (lf 17248821409) (lf 17248821409)) (node (lf 114852675792889672658288700) (lf 1098969576328445960) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569869) (lf 13825761358) (lf 51131384569869) (lf 51131384569869)) (node (lf 1728707) (lf 8264961085922410414108) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044872) (lf 9298239987019668127816) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3326211) (lf 101164465455116) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355901063) (lf 3260741) (lf 1098981670956531748) (lf 13355901063)) (node (lf 100617059360903) (lf 1117004870861127756) (lf 100617059360903) (lf 100617059360903)) (node (lf 129756131049612) (lf 16107044928) (lf 129756131049612) (lf 129756131049612)) (node (lf 132507192107241) (lf 105014769303588) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187857) (lf 3506545) (lf 115460666966066) (lf 1187857)) (node (lf 103916265447573) (lf 7600959357463881646096) (lf 103916265447573) (lf 103916265447573)) (node (lf 2040033) (lf 109963242963008) (lf 2040033) (lf 2040033)) (node (lf 66528440295481) (lf 1062960575552520266) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429642899) (lf 963877532842246168) (lf 127550328897604) (lf 14429642899)) (node (lf 103916399583387) (lf 1080947480969347096) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892547) (lf 981894675969933376) (lf 1892547) (lf 1892547)) (node (lf 1056891) (lf 1044938474622779400) (lf 1056891) (lf 1056891))) (node (node (lf 846764701413179532) (lf 878304193596047406) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 118211393167559) (lf 8855337961075482624028) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742795) (lf 8855419053356566134862) (lf 7315742795) (lf 7315742795)) (node (lf 3522833) (lf 134149814779916) (lf 3522833) (lf 3522833)))) (node (node (node (lf 5033287691) (lf 3539277) (lf 15838576676) (lf 5033287691)) (node (lf 1053944578863022218) (lf 1080983768276009050) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998050958) (lf 138552156323916) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880275) (lf 12819152934) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 3391869) (lf 1062950674377506872) (lf 5570453523)) (node (lf 30239992635415) (lf 9150593946049359642640) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407790235) (lf 927853685504589900) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712114409) (lf 1098993770618060882) (lf 16712114409) (lf 16712114409))) (node (node (lf 10268893333) (lf 878304192388087836) (lf 127556905664586) (lf 10268893333)) (node (lf 1423205656265465914) (lf 9298140881439586730008) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7852564549) (lf 1080981565829988416) (lf 7852564549) (lf 7852564549)) (node (lf 2056383) (lf 13556596744) (lf 2056383) (lf 2056383))) (node (node (lf 1826971) (lf 123158390014048) (lf 1826971) (lf 1826971)) (node (lf 57729259970569) (lf 9298140883638609985564) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930637) (lf 9150666044325327929434) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490079) (lf 828743701471100948) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p39791 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a420efc23b03bd47f61d191fca5cf161c35b527381ea0ad49398120a5cb05e4971c8af0fd723c43f552e1808a0f2a96fc12125bb49fc1e552db8aba1ada44cc8b5113120d64788834a5b3016410452d78d2a0f2c96ac86111cd4b4e07a92aca5a30a54046827ca59f1f9447352cd8b56168c38452cb8c1a184c2b652c980c216b41fa52c784761c6c38a82d0a58b035c069803087970ecc1e552c38a461e8429c52c18e321d5a95fc21106ee064c0e147f790ae1fda95ec21f25554aee113818aa5731c6c1b6453d8a4614f231cc63b0c7215b295bc3a302b20c6295ac6e5256722bc477c8f111dd3c7678e92b3037a06fc78552b39e4606e478b4f1d9e3a3c440dd8f5ca5630a4c13d52af8ee21de43a952ad8766011408f927f079531466288ba0a557148c3d08539245e0eb2954c3bd0bea15b2628cc6106ee3142953c04923b90dbe1d0836ea54b07bc0fc818aa54707dc102818aa5434a6c11081f903b14a7e168803104ea06ac1b8529d8ee617943ac45a78b56169c3c542b5846a0ad294dc22103154a6638d836ea39b231c3e4c8a90f91208e8e68822a52f0304148437187420dc294ac3a10e360dc2949c1a303b54a462fa809504fd4a3e2ba85bc99db191c321856c999f08cc03c827296870ffc2ba83ca96672ccc5a18cc30656333a5a1c325065233b2599cb4316660c9c59a528d80820f32945c233010609ca1e6c57b079921864548860a51303dc02191f3250f47ac08f47e591521f92942c6690cc61e2a941c5890ea21ada940c3b3089a06ec8fc922124ff218c3f3c8490fcd22f62ad855d0e4d207e2a985550e4d204e2c285a3249511fe29580d108fd1f6e10e879d0a4618bc1cf80c1068e22ac458890911ba1fe441189070fb6236c93e829101ca039c32c865b04d616540298079006a17842b882731042207c45488eb0f7622f440980130a9e09440a886c103da1db40c6870b06e149f6317839f01820a3a93dc795075514ee291879d0a7549e601c8240a4ef15e439a8608a4eb15f42f0823300f2483c138881b100549ce41587e0a4e3492c3d1878aa4df0a8c04780db086d49b60418270905723e4415526b98f217fc64d5269844e499e06880eea4cb49948ac857f232949962bc857b22b5498e087849c860b0e7418252618f8a216a916c3992459497e01d83c8a4bb0eec02d80db07e90b1e01891b9058e0c7292dc08b086949660d281a10869495e297815f0062067c10452559212208a929c1f5040e03ba928c8ad0fe324043f8524f8f3a148c3168471249b196c8e68880a4971c5c38a856ca493143c63b40bd8bda192a05cc0b9002e02f2923c08b086d48fe9239159247e453a923d247088611047ee5247a302113c7ea52458be210dc21980290e3a15b2921c7190eb149060ca84f8a47f11242208fcca47b18bc32d51d98a62036c8ec523b811610e291cc71d092e141291bcf671f16113c78a5235a46a45642268fdca46b112c2288fcca4673f648c6844f22a948c62c285e90c3d48be42988b3916a22ca916c21f075d48ae0248101006148a6389819d06a9489e1d087230c721e2a912c52d07421c943c552238d4e1d5a0efc687021e0b320eec1dd03de077a910c0f50241090e2bb8242a43f09048edc06d118b20143e2c8fb0f891ede42d87b7118a476a90ec71b0f15486e3d28752a433151490bc8cd100d485639984510c11484e3d98858878b0ecc1e252118e661a5a907c22f007e0912906c1b30241482e1d983cca413178430252078166071c0e68208a40b0f24304920390ba233647588cca4031cd434b47bd90c21ef48ffc80b04811ee63dc88e50d2d47f636b8165063947ee0dd80a090eb21d447c8802a3f315fc02283cca3ef1a1439282cea3eb03dc09051f38b0209128f8c21303da14e43fc8909115547be1dc866f01ee12428f6c12123d720243f1c8d50fc547a637786f90f15479e0a786bd02f6479637591e38fda22d447a51e18e3214128eec0890165182e37a87030f15181e1de91dc8a8b182c2a28606a3bf177c2228608a3bb17d404a8436a3b7152c2de51d58e460db2003c007000a47528e5c089052609f2081c145004e040407680b28203040c0808208901f472c40751d98c9211fa3aec5310c92120a3adc75b0ede1d728ebc05f006146b611d82dd2359475633882b4a3a7056419b818a903314c423f47c18f8220628e8c81710d722a443551cf8eda196c48391cd9212235a432c8f910e91ece3d98864a39723e4461487d91ba21f240dc8f91035223e3dc888ea393164c1ed51c78f6e2312347c5bd0a961a3a417c7b9105d219e3db8866902323ec40851c5902223ec40e51c39fca411c16f9054a38323e4407482d905a23ac40f51bf81d246f645891bb91ba1f6a312c2230156075a0afc15f02c600c2310c6250aa618828dcc16102ba00c28dbc15702aa00c28dac719034a14128d9c0c101cd23f641e890911f90eb61cc83aca3630b5408282cca35f112c7c351ad820a19f416651ab83e207e40ed5109a35643ec2219108a357111c22690f6a35306840d28438a34f113c88e51a583e607ec0ed51a386120d12120c22f0481468611b855d058a09828cfc7770ede068c1b74f9b80b2017410443c787660f1a78dd19f1e3600d401c8f9a9e37467c78d803f1e15467e01b803d00863c328cec21f0755) (q (ReplayFast.packedGroup 6 0xeb49bec74110e32394426413190e222c2092c131024a00c29bdc89509694de63d39308a6ef01a407347cfa38e1f3a9bac21d00d24dce29e92e302f54dc6058813f03ad4dbe24f8752a6af18bc3cf9356a6db1e9c986536b83f647829b4c7eb0fb14d9e4068862a6cb46f429e53638402062a9b0c3ab260e05ea910d1b9063d232e06484708fe3084428d92aa8d871c9428446338d8a054c25a41c38e22064c1cd851b0f26084c29188ab115a20f43f888e506ae0d540e181c50e821cfc91080790bc219c407a809b0c0a232c40d882b117209c415a86c30c6622ea9afc15906394c6e316931aa6bb030c23883fd0cb54d6e0609359875a4cac0725357a65e4d569878658a6a706bc28349058e821fde3fb8904a6a31a7c3a9534f82b20c7a9a6c3e10ad94d2e13e8372a6931eb498653478c7e19aa9a2c79507594d0e0d28506a68318b4237533f8b5a0fca99ec1a307194cee0fd80eea6731c3c27c53378842141a99ac57d25d2485c3045333844204d40eb533188424762985d30b0cb119760d787250a0d195e32e87630cad4cbe108932d8f3e0eb2995c7dd10a54ca610f93278f420eb4992c853264722cc29e53218f420eb298fc6190d5e1d4a98ec01f04fd4c6e061846ea63346ec07353178f3a18b4985865aa62b236c32d5251838a494429c53138e32141a988c62d07a211c2987c85511c14c361158540a6174c0c29e5309844a1502983c7ed10a54c161e88402a60722cc46f5281a502039a980c8810fad4bfe26483f2a5fb063410452fb8c6a0a4297cc0e72502196a97bc88f10bd4bd629c92f38e824bc647288aca5d746f407352d790c21ffa958c7bf11554a7e046809510314a5e3dd87fea37f46fc975528d83da2302944c0e50cb24a063ef88e0a4f718f4240526f8afe4b5a936c0a90061497e31e866a91ff1c3c47f52458186039a920c7930a3614e291ac8db0cb148ce1358356a447043c34382cea4431cfc2bc87408fb70e843ed521f84764a7a081c0490205481e0249206858f0e8c16351f18a4647c2902c3b324091a3e2b9868ea42b0ef493752118072487a8f9c5792421472e2c09200a39315e490a51b3a46a48ca8cec44f25192d0e01d8b42922708dc9584911873e4a5a409c2371025243e1cc927a921b08bc94443cd87660f32485c3b324bd242602292809203178c93648ff8a4a490247dc3b5239123e602191f2848708bc12148f1877a4912475c045244123763d19222916b08e48e542b1846a0ac211ec22f04790ebe1cc83ae851f0e7c147426f846609ba139c23304e509c61198270883f0edc20f48a9843646ca1eec3b507b90c1e1ce830684a308c4128424f8462093a126c23104990a461cf829085170e7c145441b876e106a146c39f051908fe117823e856f08d415b42b3846a0aca450c39923390eae1cc83aa87530e641d443a787320e9a1e4c3b30791215e02283c6891f0ee424743d9876a0f621edc3b507b5122e1dc848a891b0ee424644f98a4a13e2237c52908dd1fee42b87fa90ab215c42a482990ae20a23efc8570fbd07b645a81ec8feb22d43fa4887916a221a439c8b511411f7645a87dc909322d443947ed916a1fb2009c84900252036424880c8fab21243ea47cb90921f2a3ddc8a90f751f4e45487d2912322a444848db91ba236a442c8dd110921c646e8870912b23c444a48e5920223fa44fc901113d21ee480887a907f240441f48bb921222ea3dfc9090f7d2276484889c9127242444948819212220241ec909107920ce484883291ab235447248a791aa229a423c8d5108d20ee46a883a914b23ac452484591d621123e8c8eb0fa118de47d8636907323ec41c48b991f222e23d8c8f90f61222e47c888a8edb243c3b6490792261db2469c90b0ed92306488876c917f24343b648bb920e1db231bc8d30c6d153e45d854e917322e42a748019182153a3ffc8bf0a9d07b63ff81ec8ffb1ff40f647fb900207b23fcc7fb03d91efe3fc81ec80271efc00947bb8f76004a3dac7b500251ec63d88012a5df119421c4245845e15e4122435587360d521abc39b06ad12be29384ae8967149c25944b18a4e12c225ac527096911b6294846c88e314a42384419876e106220ec3b7083912461dc84908a73148c29c45358a4614d229bc5230a6d4b4611c92d0a5db087c96152b987424ae28f0c52d23c14a763bd929ca55308e4954529987424a62975c21d0a7548b63d0922ca517178c9455259877a496292dc3bd24b5498e3439262a4770ef491d51f9876647e2974c57d241d47de11d91f6a4530e6c9145247877a491a91cc52d247147561d091d485470e9415144838a62120a13cc23904f109f611c827c84f708e413d45018a5a140221dc3bd087510d61de843488670ef421951b1847646c223ec53108f911ee298847a890314c4240431b87460c6a18fc3a3063d0c861d1832086e70e841b9436d87420db21b5c3a106d5098611b826084ff08e413f42c984760b22166c23b059912761df849c87e70eec1f944c78a5e131a18cc3a306310c761d1831c85a308ec16842cb84760b2a167c23b059d0a0611c828087eb0eec1fa43f187760fc21f6c3bb07d90fbe1dd83ee886f0ef421b4439877a10e2284c52d0a11141629685048a0714b428145078a5a141a8d4c3bd235115062958540a5930eec96452918472) (ReplayFast.packedGroup 6 0xecca67823529922002a67d4af0b263882a66c441008e52bc120880b10c20f241fc8e20a99738541eed4af07ba3aeca638e66a993203412154c787fe530e02394bda6ce09021eec397298639947068e79118e0f7473448c78076164c1fe8055076a08d422085df07922164431885b0f6622e43e594bc87bb00ec706859307fa01541da8235072e52fc72f85e1298a231c3ff85bb0b7a19dc33a86730f2e193c4608899298e0f2442c88630f661f2c1ee943500dd531e2258e74a98b00ec1fe8861079523ee01d83fd10162184485844f088223eaa61cec1298300e41da93898f7a2d0a47dc59307fa0154401880b100a1ecc3e491c711f601bc03685bb042a030c3279388a97f0e841d285f5012a0a02a5ed1c711f60f7433b86750ce601bc2dd85bd0c5a50d43cb8899118152ee01c82429dbf164c1da87b3117223ec2f185e108ce10dc76f54b9a72216eaa5bc5e1117152d61328e7e96eb2dd4a59d4b31a694c8e36d83451d1120de1839323106d52ce19283291add4e4e2bb9393048552c629480c903d947ae07a91eaa95f0e8c1d294ad8b5a018413054ab82e2512aa54c04302e247aaa53c5e92475477e2be8241242e477aa52c80d0481528e03d880b0fa60282a4ac1b3292952861bd8c44a93f20dc3f68178a93b202446a8690a9370e841d19499821e1a1c16854978bd2186aa4ac7290721524e46686028fa308f43e8809ca923364c1948d2491af235c32d548f87420e94a3f548d98c20c94620548b87420e949c154898ce203d4a4482b5106220ac3f288e3023e0cac34a5489864e0c9408f92cf0d29521e0e9838aa90b19f4165548380f202823e8c7d1100d52063808344a8ff022413c547d837604828f5c11f23d6090aa3dc3fd0b2651e602a83dca8ef010c08f9475a3d60902947c3f90b264a3aa17c047285d51ce2d083f2a8e30e8ca37ccc5166e0c9466f546d8d2a51ae46a8808a8d319c434a54678ea20e32a32d1bd286d518e1cd87111175518666f837919a120ce419884aa8bf1e7c9acc21b26b1517602387bd07894e5e3429396a8b71c443a05459808608f2a2bc69f0d5e33b2a2ac6bd0dc94e6e064939aa8a71af40a784b4a8a3023c042845ea7e7087406193f30a79513e057944d8446076aa25c0390b02512603788c5918a09028ebc2090212475aa23c6bd029e1e6410c81790fd21fb444988f5096a1bac1e785b1080d51160d787250a094bc63c992f0a887032c0668030a88308a49e2532ba6560ebaa1fc1930e220d52a1ec6d5064150ee285840b22f950e63d09436a77308749dc5437843a14f2a1ac14f0d7a12caa19c80d100150c6157868b05dd1db646d876ca85f160c1e5490586f62412a10d1b900620aec18e522b811208e4915526ba4d6325a928c213032a143c9284c9586525082183c329029a1afc1834b9b973632542878ba29737143428d8b9aa85b05942634b178a1a2c5aa15c6bd0dcd50860a69420821304340848208a85317fc6504bff8a2e14642858bfea84f2cc42ff8b2ca84b05040ea542383b64a4c0d0827e9a6705340a78d32a8431e649b9c21926e5507e1d081a304114efe06c863d277d50760d18370a837088c05780cd01dd50660d284270a0d505e0588464a75b01a49d851a1a3424eb2a0ad37127da00c2a09c25305454f3613e86412799504632480db09014f960a993e4a81f02a4212845ca81b1764134540b811250229ead3d5079150262f5827ca7530e1c9d45321843e4c829a9c1a325314d369f181af26a60dc299bc1fb25a20dc298fc71908424cdc98f850108b607ec24b8611269a11f291ac51d0bfe1e441099241246a4bd29d5c8bb2755501e0948139006150163fe80e4a80708749b280e6a563148c0a792b10a794fde9fb81a9059150062c486b6a7ff014c12853fd80d205ea9fbc1df27ee0b2a9fdc5f304fd4fe63878740a7ef1a1428253f582ba0c629f9c46f27e3221445853ef86321b4416753ed833e04b40eb53eb820a0b22978c53925e21cfa9f4c49d094d4bd63c992f4a7cf0efc1de8502a667068c0ec526d83f2055c0aa933326e249b29f2c6c506094f8e21481ad0a0d4f860108144a7bb10849ee537ba6f6220a9efc7fb11114c0698080e6a7bb1dbc3b993db8a0e07ec40c47f78fee0712482c1930e2224140e247f98fd61fe291ac8b10ece48d29ecc04901651f5604e87d510c54f5e13980530f7620829eac5bd27a7471c42d539987424e629e8d2f10a714f3e3f5884f075d4f362fa8818a79716a41f953378e324cda9e4d25505194f1e8d280eea78b1e9c2a0535384fa09e42fa9352a7870aac31053c1912a22ba9c4d38908dd4efe1f18480a77b0f8c031489f913e22b29ddc3ad038a1fd442953b9818603929b3d36707954ede44988ab0a794ed634086d8a4af02ac92b538783264e1a9d9c19f034200c29c3c37b270d4ec60a6817aa75f06940ed53ad86220b323fed1bb0ff94eae46b8658a753068c94a53a7833e04b40ec53a58ee21de43ac53a38c121f5446853a18f4e1c6c3ac539f8d9e1e2a9cec40b273718d423753998e3e0dbc9cbc6810f154e5631a828ea72716f49c8d1c710094e3e3918370a71b1ec49c5c80304814d161be9344a7134c0407241c386f6070a3f8c37d0fe14e1e3888356a70b1eb42a053838bd609ea9bfc79526fd4e063d69308a6ff))) (q (ReplayFast.packedGroup 6 0xeba715c79b0dce23dc42a83ae9c531e6c1d74c5386fa314a660c44b07992eae1d083a31982330c1bb8baa9c23086ca024e0f8f82218a247c6b3072101fe73682af00fe160c2c094e11d9e0b6c16e8eaf1c96010c73d94590497202c3f28121037a3b2203fd49b23c6092c7608047091e01fc7208e3101ee383c72183971c6a090440587e5023e05c47084e0f84963a0a03fd49b1ca238a477e8ea701ee383c02382411c5601fa753d49b1dfa03dc0238f07072e3aac1208e2b90161f9408f81711c55398600c8027016d38a6023949b04ce3984120880b0fca21848fc8e2f036647d40918ea702e238a2770c01f016d39860238e7b0482202c3f288610242482c0d98e2f887a02e205ac019004e02d270fd20b24061812247c24b1ca2123c760824b1cc23a0c1ee804701be090440587c91c3e21843f28e2f241539ee0788e7a9c5f10f4023949b07420e8c7148e2f01ee19f409082d103663b2e00c802701753a0e345949b094d39861ee804701be090440587c91c3e3842247cec10496478c023949b1ca23a8c7308ee10482200c44580f700fe19bc293848e9cc33bdc1cbc3a1074619f416b82ca80ff090433780f707720f7411883971006202c404888b0fca2354247849123ea047c34a86970d7a053c3878515032a08343c786eb23ce23d4029887303da1ec403f84f89c3f014c0b8806a986319bc900424ba3c6526c1d083a3235a39849f5866d0ac60b5416c8ef11d9638e47638ecf1d423abc9c483b91d0608fc401880b1012201c3e488d5119a387c01c824b1d5e3b3c1d282ad0c9a1994a538ecc84970f7402991c107420e8c06f806b295e092c192832b18620de4348424b87ba08c41d083a318663114125826d117152be1ee83a5049a0c9460754a78e6a17843014ef1808e3bc4a52d4a511d151c62aa85630c454e261d083a529ad3bc61d18e610cda46b477886951ded3bc61d183a127d6011c120880b10c20b6416a8e610aaa19b42ae91ad07960fdc36d83dd048e09a42ec86651dee3acc8e58ef0a42f1b8c34a51e39d82011c121880b10c20ecc5a18e24a3bf1164a534f098bc24722782c80d047d3bfe11f8edfa42e1812468c605294a234273fc3a505590f7677f8ec11cfe39b476f857707ba10f4a5794d50792218c4068eff1cda090c76f4eff9cda00e47124edfa96a3bb276cc5930b753b5e07b811e9dab1ce48ef4ed3864a2ac21eece7f04ca0f7275dc1d301753a4668d83291ac93a1637f85d89cf703dc1d083a329360b4433e8efe9cf349841e54e7780760f2c930806c8fff21ac3ff4e698276062a733c7cb00dd3996194832b186538b62ad862287bb0f7471685770aea3992716cecb0b0639da1eece7f1cda0f747658047295e38b476a48fb8ab6186a1eece7f1cda0f7447d83b3008e090440588611686534c73648fb9cce20148e38e7f295e3aec2c988fb29b616f270ac5510ab6187a47dce151cfd0f7673f94af29b239fc73688fb07ba530c76786b31cfe52bc75d85931cce20148e385bb0c9a1882733c2410072387a730c3a10746391608282d09c43478c0bc4e178bd2491a47dc8fb1cca385c71084e711f6399470b8e210e0223eca578e671cca39dc1fc8e63080e51c2710c3a31c422ccc1a28e629c4352bc7338e651cee0fe4a718e6102d24b4c2528e449c2f52bc7338e7707f2538c73083a31cf639a461686e31cc60d140b4818725a6391247dd4af11f63b5475d83b3008e4e2471048fb9c2e23ec0238e2d8482202c4308e2d079539ce07a811e9cd31ddc3c282630e1138360238e0d0481397e02a806e9c5b0fec7154e23808605c4a244e179d96387c2c983a300720ff402a8241101620143e491c700de16f40b486db16660d1475045fd8ac61ada1eec3dd295e17f475d8ecb1cca164c70f83fd0072090440291c70b7a385637182631d41231e9c885b88bfb0f74a5785fd0ce23c144638e67298e52bc76b94cd29a2388c2f094bf1d09231e78288c71cf253047164e0d900a471c94748c79e0a19c447d8e151c1a164c11a83b3072e231c73494bf1cbe1784a6287fe8bfb0f7477683b3295e385c7338e911dae08bc023949b1da619bc12088031016202443088d516860f3434b94cf0bfa22e270bc3f91c2e39cca618e789ce7526c1fc859307660e841d183a511f639cc3378ed904c2156c2ae82d1004e04141408e451cbe011411985e125ae0f2a76cc3f907660e841d183a5009a007c01082d11c2a158c5a1828110b2397c1198ede91f7011ca5e43dda95e0e841d183dd1dda537470b94df00420b4433e8ecf1db238bc73d8f09007623eaa6fd4df1c2e52bc1d083a3074a09842ae82d1020a53947678ebb1cca392c16b823f00863a8440587c91c3e539e02a817100dd53961d083a3074a09842ae82d1020a03c4a728e7b1c8a0b5c9568e6302e23852a72c04726ce090a70bd4af1d1a385c74854dfa95e537ca7094e31c2f398474d80471c2e23ee47d8240a9c70e841d183a505960b242ae802104c153861d083a31d9e521474654df87420e8c74894851db15376a5794d9a9b23aeca6dc3fd1c3d5366a5794d587f20ffc71043dd87ba3b2c782ce771e0a535471554d781120a02a6ad4af1daa0fec023824110162184485844b1e01532e03c809c87bb0f74a658e1f29a7011ca578e21297b0fe4a5e54d1808e) (q (ReplayFast.packedGroup 6 0x19042b653dd88424f742a081ef03e6141c3bd8818aa8b030c3168470aa87022413f55418ee61dec3a9553f844602bc933553d864e0c945c1553b8f3250aaa9cc67105694ede3cc8219276e50d2a9bc3f925c154d6295852f0a5a2f9c5f9850b17e9536617094d8aa670b5c166553186ea0752a97c0f728ed54b633e86b69c9f010c727552b83a64a9aa94d27f0241549e2c485eb2a315496a159523912623b2a90c58925061d442b1861caa3f1e64928551d804e006405954e7806e539aa8dc5772952002c71154b9a9720902a8cc7510c39545e0e993d8aa2b010c120551380420b32956c0450796216441580f5056a0c1c95655118d4e0e5208fc043023d543e2a1854b242d54368e087c2aa17022413e55098bd622d2a83c7cb10d9541601c80532891540e18482caa37f08748df54b7846615c4a5b4e01859a0dca604ce01181154060df80a0a9ff19bc34a54fd804e0512a7dc05324213806700850f1c0d53e61568263054553de0828144a9eb03fc15b54f387fe242aa78c54b0d2953be16f8394a9db17ac13f54eb843e1e841d7922f25d91ff63fe80e69ba72fbc2878dd2a7bf4f7c23754e98186500aa72c3cf080d538e08282cea9c3536c29b54df8bd61872a6ec79d2615536e9818658a9b31d441ca54d789e63c1aa6ac67d020a0b7416748bf8dca23bc45f54d380ae166c1ed54d1880e13baa67c2190f3214e4a66d2b30dd5531e0a782190f264b9429c54c58432530e0bc87eb115e14f23dcc7b910bd38b62a88e2ca98334145d8850f1a0552fe221920a8fcf158c24e44ad8fce218a255c0950bea10ea235c67d059d11a625684ab08d611a494640c7803e02ca062c0c5018e1ec2a5ac8ef0dd521c6438873ca8eb51d408c53d386b20e2a5b8c50f16e11ef602387bca72b1134905538b8d661d5a967d2cf0d2d2dfe18e831f057a2de612d856c961f2c3c9c58b790a362dfa9c5c50f0a2a2e129c4c0c927294cfe8f684a6a677084c98a8538823749fc08d5323a43a0eba98ad3030cb5498e3cf83a8a43b4c5442851ff918a01ca8f6c3bf24c5478e29685311e2717a421947438f261d0a781c6bd029e1e6c19583af109e1fac44a88ef02f63bee25a83fd0dd5239e39281af06e1001e2bf88e311ce20ac43080070795387e2bd8e1e9def19d438882b69d9f018499f4b17870a4a62587cb0f162e2c42766c7a524393b2619d831e9d7b0f1475cd3d30b753a860f7933a9d3f1eac9864e9d80ae093a74dc2a704f93a56719881b27153a4e3e991fe9d1b0d649484e8b9e0e224644888308837106c1f84e898f0219aa72ec7190a01396e2f5861e9ca30a4ca044e4fa3da0902725c5e9086d391e2fa84388837119c20d40fd80f6112404e4077877203f403b87b0831306240c082089c831654029824e9c730e1c167441b80f6177c20d4e358b260ff402a83da9c6717846674e318b2a4ffa3e0c7c1100130ee2c983fd0b79106e224841a8fcf1f9c08f4bab8ef21dc43588754908b1b5ca16438184820e044228806891f00fc01c8f12871f2044402424b9cda01fc125838f091e3acc02385830482202c3f28bab1ca203d409081bd1dcd2eae2c180471c8e3a2c120880b0fca38d4719448f8b06011c0fa81fd05de123c7458e9d0482202c40487e511aa30ec0ec8baa987738c47458e47187638d60de8e9698773a2c72381f503fa048c61d81d9175930ee0b483a306f230ea718c3a1183530ee19293230d31123e2c18047091e397475c80f50482202c3f28121037a3c0a247ce510ce2160c02383dd074603d424782411006202c404882b0fca235415a811f0d2a0bd40b486db068a3a7a247c0f50ce2160c02382411006202c404882b0fca235415b88eb06f61a5a1c7c24b1cda01fc1c7848f05da480440488d510161f942c1804707420e8c728838b071a06cc3948121024603d40b48e9d1d122ccc36d8698891f160c0238e310b06011c900880b10c2482c2478e571c7210fc7538e4e891f011c900880b0fca0e8461d8e330366123c1c54e33824203dc24f8e94987703d42c1804707ba200c405882b0fca2184090920b1d460bd415a86770efe07f41d1849f0a0a3bec2898c3a9c630f747198e311c6a03d417a8241100620ac15a8677093e39021c7ce6d049601fc1c78e511d263abc725438f9ca20e3c7498e4b9dee03d4766438f8b06011c120880b0fca21849058e39071e03d48f18e9a9c73395c2258e5a871f0b841d083a30242047c0d98169071d092e736807f07ba0e841d18e8d1c72392c02180f51d7a0bd4750824b1d92090440587e50242047c0d9816927123b3c170838f871e519e3538344a713010c03f8e8d01ea090433893889d9b19c4a5a4eaf87423aba764c3a10b0215f47678ecd1d5f0b84a33424b9c9651647578e8d1c9603d4021824a9d8f02bc3104ebd808603d4a5e8ecf093e3b1c7648677056a20c441787e5112220240908f07048206f4279857d1d5e3af47538ecca97b16043388241056a20ac40154b5808616049c48240a95f4d14a53c7bf109552561709480a77708449dd53898742202c40487e511aa0484a4a86969d4f1d447534f0781fe3c1a900c58323f3011c12051e38b06011c74b844b0f7b1ef49054f078cee124277ed4b111813bc600782b69d4f162422c85e90c453a0e1bc8c1c9cf7215447b4e43842e) (ReplayFast.packedGroup 6 0x1dec3c082c52cdb59b419056718c2e1d4ab37c5650c9559b60fc8372acd7125c2108500acd301240a256678bca1872b32c1a307060ae41b756638d665502b30c23704760c6ab2fc5ef2a1559763bd87730ead596e2ce85d8acb3179430f55478c8a551a27bc4f708dd4b8e5cf837d193d44d697181769f9744d47e59126acaf007401580baacab0c946215653892e55aab28c3750eb1593619a82532c99593e2db937aac9b0af418d548d98aa0c9461a4e659cca5232a83d5070145592e11d83bf0d0e15b2b24c943128a15b24eac9d313aa15b24e6c9cb139a15b29f2c2bd06394dee19380a28ddb1b140a9877b0f02225441a86eca2d30af49af514781864dea376c4b327ca121415786888dd31bb43b086e89ee73dcc8b483ff228d590e3c99642ac8f0374104564584262a92b21c5170a695906046827cac7f07e4263563d81924dee0a9937aa7a34f44a2d563b8812116aacfc32b2b3d4dee1e886c526f558c6b1884eeac73443488183f921f158de60e832b163558d607b8e4eac670df45ce563189262112b17c6af2a8156c61a095b09c433884373562d86b209eab15c7990a794b9604d8b928a6f4b9429b5629857247f2b13d0cd07fe430ab12c16506411d0e9e88742ab0b054c2595507ab0a530aa3dc05528f6541c03656239fb61b8c7ef46538b6e194ab10d3f12a89587e78a8fdb07fe3f329bdd37b08e1587619583251a99554eaa9907cac37146c1be95a0ac330cd4178561784325632b0ac113094d554eaa99064ac27053cb05561185722c5aab7c14d2add1ed603687c50f69583e28c8dd6ac1b1e64b04560b87a21af425a5609843220dab03c79d0a7958163ce8534ac0716dcac65601a592101aaffc1e908e157f61c48756abf73cc483283ff20f957e62c99392abef011c90555dfabbe3e2aafac10102cd57ce6c786531a4557c635f83290dd556363ce958d0a7947fe01c91fe8ff31fe40bc55ef8d6a162aaf6c10b041157a606895e8abd70c9460c55e9810e022caa595c708f9445639c87352229579e24984eeabcb303c1958b18abc7128426351db807252ec1fe805523b545e60b2831e9093212446f4f979f2e45941fd9178abc30e1c3ac5493a926201aaefd15907f645ba74ec59b1d39577687c8f5307f6440aae2c10b2b89532e108837d121d21d601f8e9329951fde0ca87f727f1107643a841cabb70d6417655d996ca35641958da2abaf0d641c855d58f364d82ae9cbd12a3e361a9b0c21726c1574622d80b6a10f1e64a665077835e0dca04fc09f20ee41b421f9086a75b498403951e58d7e47949d655cf80a65652407c5951c82203c2dd55cd89d213ac1a255cb842e5726ae483aaa60b3cc49829064ab9339ec3754f999efa3e641fc8f70ab8f017c25f83f2ab8b0d6c1675585806e5612ae1c6bf029a4a32ae0c7992b7f086429e40c7802a031aadad0472b6a3ca2adec44112155676024959cab77021c0e580baa60b0fec838486f87a24c1425a889310dd56e616c91fcab6f31bc1958c54ab6b0fec82455b3864e2c72ad8c7730f021aac2e78708826304c429e46538f2e194aad7c0371e5956b61af827eab3f085cacf55ab985e17fc61055a987a212d2ad3c21f2b3d569608282ccab4704040a2514b87fa0ffc8a555a1a5da48bc450559f8f424c94450559d83a6051401380b2ab374edc612559982121272acbc13b05e15336a66853ca0eb094c18f506384a63b22051c6bf0dd5027e04f9069088a418a04fc441089641d2001c0a30006027aacac03b00da564e930890aa5674acc29e559183460dba329c6bf0ca61bacac7c8ef11b1563645888db0ca53f167e284411f853f2e2218fcaab17022405b558998fe31241bc8c56ab0f041c166558580a63904ac1d50d00d94dce0a79372ab0319c407a82b69d733ae41e4557f81ea54e2476c8ed0dcd557e048827c918b00e44624eff8afa3bfa958c21925614bbe2f692ee858f15a416352058af6481290bc573242d540603c9500a3d7010c8f54e0d8aea38328d0c05d23414eb610a93aca69b1c949a6526d83e249b29adc21b26b548561d29214aa9f1674aaf516da2da553a4afc21312bd54662c49518a97f0104a5f55378aea54da766c3a11d994e560209394a9630e7ca58539d81924e72955c21d255555f62c1957caab30584aac51338dae44ca764c1591d91123e023848ea87f0deca1f534584224d12920c213248146761d9919c96870ecc5a149018466240247cc22f11f122863d088a0a4f7034493d51b58a5a46d2abec047079155ee2c98595215155e611d82392aef0e34abac39503460dcaa79c57529e51ef62c187bcaae7178413853c784464f1aab8c59d0b3e1e2aab7c6bf060955b6249956b834a1412ab4c43b08b5559e2af85570bb1559602f83eeaac707e40f881d6aac317b421d555f8bca16142b6555d8b4a0fc2aadc05b0411556612c831eaaaf088c0668208aaab5554aab916d07fa455aaabd54f1ecd5556aaa954f1ec555568b69148aaa70fe4838555181ea393a8b6c3ff07f645b2aa7cf8907f23dd2462c8c500d555369cb82ceaa9714c40688208a85b085c0bc5133893e50b24afc50f0a7125764ae895f0ad92a66108821b042e2a6288ed11d08961104899511da246111488e554986ee2eda9aec62d0186214c42887dd110e236c9ae80e6aa8f)))) (q (q (ReplayFast.packedGroup 6 0x4dc05d4cad8bca0aac30f95b12df217e431387812dee32b496195e2a5b31e8429e52c390a2236c96192d90f421964b078c06abc75bdc6a983232bc65a3c6289321265a3812af1ce65165d4b0e42988511166236c96192d99c0a371e3cf86589aa70ebc3cf8c9c995b5be4b7b82a50556179430f96af01a2161435885592cde1dec3c0879b195a354c2038ea1079e0f7c23983e30a0e56e41ba8385075a09ec4278853012e22544598dc7066a578cb6382d90095371e1ba879b22ea09a419182df094e121425792d919124af44af85191b8d4b66ad38bf49aa732b43cd96f92dee0aac2f2861f0b0a1ac4ad885f90c4e56e41ba8385075a214c42588b3107a4b64191832b064e2c446a98b52abc70c740f880ee9aa70dd427791fd055e0b6425384b7092655546a9895f16d14b66b7b879b2b720dd41d6884b107a214c45983850d6256c496c833506ea13bc8fe82af05b2129c25b84932aaa2e4c88596b91aa7354c9148daea5b30a9415586b12dee56e4af4879b06ea0eb442988b3109e23bcad896af25b25bec16f878124ce09a40f8917500c2578ab7dc79b094e13bc25b84932aaa593cb5cc95f0a323672af4c79b06ea0eb442787eb2b625abc3138781162257a408982df285a051c27782692bc60fa48ba55e9894e13bc25b9555172556e6358965c96270ddc58f4b1196162c4c58852d990a622cc42788ef0f3614e4b274cad8f365be4b7b85e50556187c2c286b1054a5abc3c4877b0c4e1e0404c80ed25b20c8c1958269048e56e420383cf07be0f8c8ba968f2df60dd41d6884f10a6212c44a88b30fea4954b5c811300921284add8505195956e62f282ab0c3e161496c8323064e0cac07696f92dee0a94b5786b12b6215442fc86270f022d4cb4795b92df52c4eb018b1296a72d1c5a8960316a54b6607685e5054a02643cd96f92dee0aac30f96af0b0a1ac4ad885550aa21e243bd86270f020ebc427885310961fac44a88b30fea4954b2e8375070a4b6419a8269048e57a420383cf07be5ae408982d90092128418e95bb0a0a051c0bc8cad960a07040f38193032a0a4465656b98f360bb42538311090a552c257818d19125ae4b7f8b98abd31544adcc4ef2b7257a296cc3750f365bdc1d788530fea22cc427889501da026406882a50f121dec3c392d92bd2101c1e783df08e6129c2428109093a141c0c696b92dfa12bc64496ff8a3231d2257c6bd095d5bf6ad38b9cad7314e40e28b9ca5b30b7c02482692b764b62af4c0d10f121e1c25384ef2bd2042425d96b8adf70cd4b0c826905d2012418896ad0175593e3cd8c3d18d6593c64b56f98ee64c32b7bd6c9042e08445884bc1892a13ba58acbc1064a2c52450c85511415bd6a9e8d48943f287c4b656f38b1254b2b78c799256654ea73dc1f90402025c8db46e99cf61ba2b77c05704a158be0a081dc90df01a42db86bd029e21ba9c3c5270d7a4a3247ec8fd270d290e3cd8a42a6a358bc9a88638a85739eca154aa5842e083455256ed8a1a2f32b75c21f0a794b663c487872d9a4b6413054cd8f321af4a664ac9985a2b241958a9cadd3456c8b883fb1f195b9e0ac96ccadcb04cc94d54b1857252c41b755c98d7e0c9cae456e383de1502a7ac67129e94d463bd877326a15b861fc8ed8960f2c241938b06abdb254c193894a94871e3c6c84a1f94860c9450f53d18a364f42201c7890f0e041caf641318262100ab6fccf719f2547c5d756dd8ac2159c32556db8f360eaab37c3bb2cdd35a62878d68adb31dec3b9938a97870de45e156d78b4a0fd2b6ad1c11c6159be1de966f2da7034423e4bb9977233aab68c7990f363632ae4c79b2b915b3e0668062ac3b2d4c1938b5ea9235874a4855cb8f36572ab66c05d22e95b2e28c850b17f534fe35e86bf1a7d5b2610f821304322c22b63d55928415b1667e8cf90a1a33dab61c50f1bfd5b062d283ecad7f03340b08062ad5f1544b5756bd8046007c00a82592372018ab5dd185087e4592b5cc4930362552a6c5cbd50a1e362ab5bcb6b065636e2509c14f029a34b2163d559058d27ce4f98c2d0656251a051c79b0756213c47780a30dd61af450956b596ba08345e756b386562cdab58c5852cb557ce6c68d610b6e57cab57c5530c955a6628e85151b9533762bd959497732ee41bb8cdcacdf157cb3751758f121dec3c387732d31457e2f684369f2716dc7c9917507f6457ab56c7890f0e5aae043808504115aa600a801701b95a9e085835b05915a9602d83f0abff1af41e895ff09695a8e24284b2ad4317bc13e569f880e13641fa569d81220822b4dd3032c095a662d38260ad2f0e2c3ab569582660cfc9505693838e02eab48c2cf06415a3e15c8b17296307e418e4de7a962379aaf1d5e309dd5a3600a801f017557f635995fcad170b0483b4efb86563bea47ec8fd28b55a260a38320ad0f06bc91c4d038a2e143468151f18a1e06548f85685877e51145425683ab1e1ba2b40c5ef04f5541e44c8852906f0864b1588af11de1e640a688372a0e3252505c6a10d11254e4a98329141559fe4da89b30ad94fc61e8853d27e2232ab3ec02307e145a619b9168a6c315742b1864a9df7053c35e82170f360df44879361109e22544778efaacf70efc1dd8845138959e644a943518b559de5c583771835557e1b6955f06dd59d60d5827cace7) (q (ReplayFast.packedGroup 6 0x1e74a7056e7adce2d22b7cc2b9257114de10c853695232a4462e56f7adce4cb2b57d6af2cb145ee1ff83fb22f53c0e10b8f02adeb13341f656e7a61e371ab66c58129f5355e6ab8c5eab07014cac156c9a36e4aea9b3d2010b06011c9b356b98afe4232184c2f106120bba845c57b0aea422ab5ac5770afa160c8b2566f8cde49bab35c6710d2d598e3378696ac4f014c46252fd86ee4bf2b0bc64124765b4aaf9d0f91ea60ffc88655edac4e3d12af4cf5922760ffc88f4b4b864e2d2aaf1c0532b710a7e14f96a0ab7315f490840bd88e602f29d6c90b00764eb2adbc04524dd56ce33786908fa301e43e8558d8afa09029d1c5e100f24e8c04e50a980aa014c85454ab80aa52aa992d32518a937b6b7b8decaa7b3994590545d8f3a4c5290ec79f243a4cba992cb9306ee311a97ec19327754b6610895c8a58704ec95251758652347a6ffce652b662cba58ac38506e12c1e5838b149bdb5b24b5a4de786ee3122374c79b0dd20eba6abd2d9173d2c1e1958b069a871acc3a94c4dac0e16dc98a4b818b6e196a4b1c21f042e258a5a8d53d2dea0cac5a844b18962598a5bdd5b71645287e10b82111615254e4a98a1e96a74704401824294ff15dc43a49939326143c53f4a0b8ef61e045054b498f3e0eba5a2c58328b92c46193832b1691254eaf6832b12a51fce07a94bc8f0f581498186568ddb351c1928b808cab4c9491644b189620aac15285e50bf21e243bd87730c4e1e04b3787870dda4db430c8b45044e57a458885b10b3a192c068953f24ce026422c847d079e2dec27686a909b60fcc3ab815706ea062caa58113031a31743f9879d0caa237c3fa8b91042607023f9cd2517a235fc10981530d8a12d43f98b5296f71394b584b118f02179437686190f0e0a94155966f168a57a41138b1096c308dc1344b458ef61dccafe86ed0c321e1c15282ab2cde17943c095e9055612c45a285b10bf2189c5b096c916f656345af4b7b8b6217e4313961718bd2d869b68c5c968b1e1c1528b4504d245d40308406968b1e1c6a1936d055612c42fc862716c24db415584b10bf2189c5bd8b448ddb1e1c15582a50bca187cb578585189a089c93486ed258531362f282ab0c3e1ac43c38c4d1aa70e24656c14105e131362f282ab0c3e56c425896f90bf2189c6308c5d16f75b245bd4b4596ba348c1948d528f0f12c415582a50bca0d041338335067e1e1c1c486ed0c3e02bc750944e8f0f32b49b6878716892d865b08d931b1e0864a6e4787acde17943c4877b0f0e1dcc359875705be129c20385a50c9603441f1847308ba029c07680ad021226bc0184b458bf2189c5a28b611b262f4c6c7879d041a4c2a5a2c3230bf2189c5a28c4d1aa7363469186531ac132b619185e50bf21dec3b986270c3e1ac4b7c875705be32b420384cb094e0f3c2428b2118c2317410c87991aa64c2c6b6851917a1354e3cc8539115e22542578c5a995b31845a295f3189b08645bdc7992c5622c446d865918bd2d165af8b550ca62d123f9c8950fe512c6258838916f602bcb17494986560c9c4a44b7b855612c41c485e52b72187a376c77b0ee60e24358875689631bb427284b096a71e243c3809901d64bf40e044b18f02179415282ab2cde32b430c86ed067e57a411396f90bf21e243bd862716a616c42ce96b10c961aa426d80d124d2597404c845906ea11f41e795c707e6062caa5802302260b640c6954f0d121214258821f26425ab44298b9f0fea0702258c4b12d5a08445ce44b19a8e30046f882110382054c3f9889509612d4e376833f044e0a94155966f195a1e042f286192bd22c4673496cd04d12a466268b9c8ddb32b430c82a5055659bcb7c85e50bf21dcc31387812dee2c443768d532bd22d4c2d885d72bc6214c42888db1aae38146038a912a9e1e84459895f16f65a1c6ff4d578f3e19526a1c7730f0232fe354870896f72e1c5488d4d197e355c6ff814d03264c7c6f346edadf25bdc6568619054a0aacb3785e50bf21dec3b986270f02354caf48b530b621674b58864b0d5203443ab83752d5a325c95e9321109e2e7c28784cd2d72553cb358ded1a862dec19286ecad73008c53f83f3084211f2b56c79f0caa59d6987932ca5b30ddc6274c4d86ee31325a9c781054a0aac6a98b112df25bdc2fc877b0ee61acc3ab870906ea578c42988b316a5354e58896f92dee0a9415583230682354c42988b32db20dd42fc8b53a5b232f4702935718052c466568619054a0aacb3785e50f022d4c58895e996fe59849f2960e96232d4c588879b2df25bdc15585f90c4e5b641ba83ad10a2236caf485b12b92195461f55e98556179415284070b4a192c1f1917504d12d4e58896f92dee32b415582a504ce59bc3cd8323075e213c44a85e50f121e1cb6c951905be129c2658407090a0f3c2d284af0c9603441f1847308ba029c07680ad0212270c0184b118f365be4b7b82ab0bf2189c3c095e9075e0eb4191832b16a62c44b478b12abd31b6c15596f9195a1864152966f0bca1e04af48b7909dd4f9605380ad23712dfe19a966116fd2de619a966102ca45e49f28b7896a70cac1938b52abd3214c45982ab0f365be4b7b853d2bd1593e95c96752531583e0f8820101dd57a642788ef2c9d32b615582a50bca187cb578585195a089c934833f258709a4b73818b2d5a) (ReplayFast.packedGroup 6 0x19c415a52dda5ba0012b12c6d72c495ff62d6826323fa0982972d2e5156d5fee04a85f504f95fe62ae85550bb15cd635e9734a65f0ddc99757f7864a5b9a3fbc5150fed4ec619293b0afeb01ec0df84470141521e1d09486a73f14bc9cf57f3a72e0b4230dc5550c355fc626283f4afdf088c0ec4b87a9222e1abaac797109e214447788db2eaa1baabf6c39d029a1feabf5c1f906dd517e3ca81950a2a4eea980c0c328bd227e10d80c32602551227cc539113e13e2bf4c0532fcf15d41ff8e76af2b1164bca569d84f20234b4e49598c5e1e7498a975c92af25644ab8030afcb30b41958b38a79f085c9e7511da23a44f2bc4c0ff2f115f8e2bb823ea97b03fca5e57e1a2ae113c8c857df8bd210e2beec5c70b9e15b2afad5f504115f6e2b385590c455f6622e974908c954f62b085590bb137fe6ff953cad7315d4b5c57d7889e41faa14d42919395f562b385590c355f4e2b285570c355f4662b8c7d06562c92be7c55b0aa61762ba0c2392e815f36366831c85770aec18c403d807a06e40504edf8afa3b7c97457cb986e315c1938c7caf930e841d182d505912a8610b821b15415da63cc9768ac7b18d4b1e46098bc2182215ac59505ea16f446191c11056094400582b4af8f08cc03c87b08fab1f5448554a58b025294b3157c58b0a199430e47438f261d0abe1c51b04264bc2917d75d245e2d22be0c1a5044a0762bdfc3a50c8e1e2abdec6170cd55eee2d083ec835306b40d457b98ea2188a690c71d2f32141a5a7cd2106560c9c5a74d2196b60ca469057abaf561202bdbc5890c3510b638e856d085a141a943d459008603d494357b5835e1c941b757b38c8a0f9c2405799877a1624bcc41a9835200c2bd8c22324cd479619491e4a6fb4df41d5407380e615b2bd7c3e10c8a1202bd6c47b08fa1e04bd5c201098d142638c8508af53168426346c3835e1b0abd3c7a72dc64c4a38ec71d0e4215b2bd2c63d10315e8e2c087372cc559c63d29670a72b15fc9ca57a181a21202245c57f09155e7eb2d85d92f3b168424046cf8b3e1b3c2b6579b8bce17a428057998bd215b220fc6610f15020e29485250106178c20f57978f5219aab52c4752d495e36024978caf2b022cbc9c049016d4bde22c808b016d369e29485270a46369c26e8ddc883314a4292841889170f2c97b866f0a4a149c24557918a4a148c399851eaf1f02140458818883301ec20c448d8a4a149c07b848c91472194451578d83a65beabc5c81b010209cc0cb87b0af1319dc15a5787806a01b2bc2d1c127fd5e0eb0393c109694a7e31e929f28115e0639a85790c055c660649718aeff0e8c366878a9c8f0254723577580c25dd2bbec3890eb55dee3658708aef31eb431e854103e61202bbbc01b005202da7cdcf9b04c15dd62d683f0aee70efc24a92c4a7f70d849fd5029a72e0b2a80dd029202610fc80d46838d0619fc3c557718cf619e43c5542b84361e6ca1583aeaedf1c6c1b9576d825a04fc962576b825604f496252fb81924bea32ac7a10ca95da642988b3286d5d9e2c285d8aecb1b24363856caec70ebc0f4884f0fd64ff2bb0c5eb2a8519663168658a657086c99552f98436030c3cf862d25f15d7e35e86eaa6574cac073573f855a036c324973f23b14ff610a93fca60f4c1c5a4575d8f3a50dabadc7a30ea55d661ef9410aeaf1e5ca1b88af116223bc46d86e52eab1da432d5753865648b2ba8c22303ad01ce014843880e3075c04c824a800301cc0008070ae9f15fc4758671259d5d361c1941cae9704f405881dcae9317a421d574787da5b04ba2c5a90f155d0eab885d8ae8308dc151573fa5220a8ab9ec26303155a0e2db968317015cee02d83eeae73086c1d6572b8b6e18bcb959454a6bb086c3cf935d0759208e317829110462e063cb8b80ae3318d49cd9719052157fe31687970b6e196c46c88df112a57fa8a0d32b01c944860ac818a9eb744848a083ff1eb55c56b8a901ea8eb010ca3a540d846e15842ac940cabff221caff5737877a15942ab861d08b55cd62db86eaacfb1584b3e57338c5a5bdab98c13503b15cbe3168122936726cc4da8030ae5b15442ad861cae57563c32d57298c5a451ab93c3ed07e6016c40c4e8398363a0c61757258be210cab91c5e70c395c863538708ae3f1dec3b7866a8b97170c2e5924a989b1e5c626571d8d661d6ab8dc79b0cab087c32a5719910e209a9aac5c50b9a492a091c79f26aa0ea208ec5832a5d0016091800502394cee3ce933aae2f16747425715a01a0fe480a570d87765c32b89cd910a2a3612b88cdf91c0e14546004c318af230c28d0c1072341422e2c1908a94871e645214b158e362c52552c21515495b463cb96d0ad63197cb58564d8da25932ab7c3292add5a2e38f968a919718d446551698da245a2b29c71d2ca55c3e38c9342a2f31b5c8bc54198e4250629a9c38726a511a62948468a3af0eec8eb53df8a524f7aa2ed45d2c0d5c362d2856cae17443c7df844f21f15c263cc8538a26b086489a47d1807e1f426e9c44d1f7d37366e98dcc9bcf315c6f38b94800f15fc00357078b3a192ab82d29108b95c0e0bd9307074d229628f88a510b93f5621f8fd4ae03024c27e81b0adff01140238fe8adfb19c4003c0070d2d5bee0458459017558161159266a9b71e74a6d96049a7b05340a78d3ca9c3))) (q (ReplayFast.packedGroup 6 0x25bc54b89990282129c34584dd0992296453d811527022a5208ac6bd0f2e16dc37288f511e6226446d961314de60c491e89ec81fb0eac0d980fd151e04542208a60822b254cc1b973681fb0eac29c8967151a288449c80fd13ce618c53480c90c6a26f207eca2112721e3c1069855123a0ec41dd83bd077e60c44d88a6906fa0cac4e08529109e214c425884d0fd61fd443988e5285a045408b82a91512620c4de81e7018a1f3407e8a7d0d86140451993e70ef2518c0fc84c70d7a29d207ec51511fe4fe407e81c4944361541dd895f137a1da44d8837d0656572caea85b100d2101c52849c18656532a4dec78f041a6154c4483bb077a0efc4de8a7d27ce14040c681f90ef21c2c263938714e926f63c7820d30aa62241dd83bf0a4a1c3c0ca81ed2b86230450c86bd30a5257e06180c1310114e60d9802b003a14e405d80b312a74d24b9b45398a72155c2b283bd12a611743114953899213741de8463005e0094015801d14be255c5228a5d1df626c24a7c3bd077e253a29cc1b3088310f42ab8565077a188cb2b43ab88820eac28d8793042614e445b8855268a26c239dc3bb077e28444228a6289f30eec1df985087570eac1df84f93076250227cc3ab077e13e4c1d899689f313e43f588af2b8113e61d583bb077e13e4422897f307608641df898d029e58540bc44f992a608641df84a7022605040bc814d12f911064b78441152e08641d583bf094e044cae088af0fd625fc0bc444187760efc0a7814d14410eae1de868b088225bc54b82190f320eacc148a8509f214e42858a6108ba02bca1b893e89f322bc477897f09f10eae2208a9712de1a2c4cc83ab136113e63cc83bb077e13e21d5c79904320eec1df832b075613e6373953b0d7e28821d5c8f511ee22cc42a895f07565a141bb8a3888831a2c22089b109f225dc1de83bf06fa586c28d8e2106561c2c387850112c113e61de83bf132e0df428d8e210e161c3c2808a8288d318d477e444188821a2c724982902261e4c2b48557005615942af801d077659244e482190e1e14e497888ad06ea23940ee873b0bf26164c2b80b7137a274493d822313820764205818d09f11106234814108813926c14850d139125fe19589b0888360a434587930ad2155c2b2855f077a59244e482190e1e143429c900f20323fb445687bd11ca110439d44698d1614cc1df84a508d20dd416d82e112fe610c8128ff901fe38843878e8b1ded3886be192f1043225024bfc79307760ef41df93e70a0207e43bc870b098e0c74be1898d12fa25044cb814f0d7a0ca410c8e2088d31e4c29983bb077a0efc4bf900520063924804900b0a3660f44a093e70a0208640c681f903f61de4385877b098e120c4c68469131525fe3c9868b0a660ef44bf9843201e4064c488941131e08643878539115a239439d85f90882116c4c45891877a406480787930d16084c29c88ad11ca624439d870f1391624622087bd1fd925fe1de83bf0d8625fc1bc89b092ff25fc1be89b0b11f1e843ca8a8ea8bf0df4a2f482d8cee20b2c46c0d10905622e3ca932a945f1c443878a2eb1130e644d8588787a2232ac42c79f0cb5620e316862f310329a4c1889e6b0ff22cc4af587d84fa0daa39fc70f0f2a1cfac3dc09b280961e60ff878ab0ef137c4ff58758d9a0c6ac39d1c12ddd20b607f8349056e20b494554bf90ca2164a5f587183460daa9c6c22f007e01ec9c64f059e0a23a2a19c22f0afa177ca198240b0df15a42ab84df0d6d47c63c991f0b0db618c4fb48d1807215f446857eb85720c6c18c87792fd556f62bd95bcb0d715fc73b49e38c5e18b44f1983114b527aec1889eaab27564c03753158f3a5d743169314addf166cb775869805e0094015801d13652886510884514f5619e9228a6eb097146c286984ab0cb610401580af2fb1618e1dd83bd2da5618630b98588a130ef41df8508b0bf0874072585d8c5e5382b2bd657247d616e1dd83bd3055610ec1e9843133161661de845ab0af17fc4de494f92c21b0c4a7585587760efc0a6814f1432614e4228a74b0a324ac4228934b09f24c4c26c3bb2aa9612e4909829126d61261dd8406b08f46348aa9845888245f2c21ca8f0a1e2a12c20c3bd077e3972c1fc62d29b960f6c1e85150a3629f2c1ec9910a1a263ac1dc141094d60e615c82e8b06f4e04015801d077a02cc22e5835843a039cc19d1bb11625d727c8c4f31f2160c632483bb077a036c241582f83f207c40ec582d87760ef431e8482b05718f423d5829834a4f9ac13c77b0905609658b871b05ba1d5a3aec0db0eb95f3615c97ccb04711ac911810b23c1608635e832b286a548c37355dbabb60bc2c0fc221283d60762c4861e91fb0dec47e581b896e129ac0cc7491c5904c63ce85b70261605ec02923eae431e8cb90581589f6129ac09c4992fb160462f285e70f15591eb559646ad6b143cad045fd8aa617f2666c441220d2d066668b41064a33aa218c0d50861422eb5a908b20da15c4835580f8d361a942b6580d84fa09e42f9836eb01716a436583f4b013074cb3457e1afc23f6ac03c55b0875385e22c8e16813b01ec04e580581a2032c21b51178afe15d488b58038ce20adac00c5750b2a3ae20dac1b501e60482778c3491de209ca218c431103154a6022844d2a520f22bffc63d2dad58ae10e962a856b) (q (ReplayFast.packedGroup 6 0xaac49380c912650a3644b80bf06460074015856507760ef414688c1124e24a4be682b9117e23ce0fc84830ef64d2a460c01d30c622fc26f89e6917f007406484df14d1103e00e802b13da280c49f80c92f9a0ae453781f9081e61d2146c8970646007401588bf051a28044f497cd057203240fc987514d6103e207829f8ef60a7c1b948bf803a1b3405f83bb077a249c494984b257a03241ba8933304e52c2146c89706462674064986d0c5e0efc1de86c3003a5f3415c81f930ea091cc318a650a1a4bb495e88ab06ea49541b5826b0519225e1dd83bd13ba0304064892b2da62842439c6cd063d1fbe3df87ef038120de13e8370901f00ecac945358c5a580a27bc6bf064e1b9a27ad1091f8112261dd83bf1456211450344878ef21d5a220ca010c5a27da208c6351181102e3cb844087af085c5a441178f2e4eea07ec3d709124a5a00ec01d0ad2155c2b2855f13a9007600e84cf090d009650680691255007624384cb01fa0074c3083bb090e0ef41df97ad108a104408a9841004a16c4155879910e622bc47781170816252c9bd89b088170ef4af88a171256284450780690815045e4aa95f11419009620883bb090e0ef41df97ad01fa0074c30864d108a04543cc9841055621ccaaa88af115625545268a0d148e2914477888106521afcb0495f1192a4e743738573101d00761dd83bf090e21142088115022e03f4c2083bd09ea559cbd684f701be1e64c20802f004a00ac00e88372b8214d44b0850f0a162504c328956906f0eecaaa88ab110222bc477879912aa2834523814d065257c464a94c5006e20dca3d88ca89ef1e6429183bb10e6613caaa88ab043a25545298a4d311228345238881029a1afc31680c30f7e13dc45d4873ab8258ac48f44f58996121e08b89c48823045c07e98410ad2155c2b2855f077a13842648a7109ba29244ae84112692616c49a983714c601a452e840b88163dfa208c1170992137452495673099045e07e8117134a0efc359813b094d103e1dd83bd3119045e08b85690aae15942af9648822f045c3f5884f12fe26c43cd8e42822f03f408b86b3029e0efc4bf89b12c2a50b21eac39b073e277a1e9c0c30182262cc188978822f0f5400e802f028a045c4ff89f3081d045e07e83bf0f4e129c26e868b13ea045c9868928822f045c4fb983130b6276c1e98a0087ab03f41ea894713e603f41ea840f26f227fa207c14f077e1e6410c96f129861a2cb0a43d5877e1accc1d43d38f2e5caa07ec0fd13490eae130826881fb03f427080fd022a27644d883ab07aa15a42ab85650abe2754ad3832707a64af21eac13b06fa0de44bb89ad044221ba1e9c3bd077e146c724983d12fa14043bc906287570cfc272813b07550f06526982913090eae1d582ab0f2615a42ab85650abe275449294372e3622dc193885513524d140ac929b12ed0eae10f8569005e00942ab802b0aca157c00e89b313aa27444ce862f1899071631a93f081fb0eac07e81158ad2155c2b2855f139903f607e8115038a0f0426e956709920f4c4cb8985132a16dc4ca83bd12a65f4c4c485ff2d7646621e9c4dd2ace08ac1e9856507620eec1de83bf30520504253988912a621bc34597b7145e27441ea8a55123229245268a450a2217fc80d919922ee45848cb91830b6616d4a9b8487081e4b5a1eac53909ea17fc1ea916522c216dc2888a8287ab0eec20883d489eb297c52e89e30b6e1af445f4411877a144421f8a830b6e46121ead19907f245da1e0c4dd01fa04540e283bb2ace0f04aaa89848783132407e8115038a559c1e983bf0282129c1e083d5042e26c21eac3bb2aaa25521e9c7910f1e2a4a1e0d82907820eec1de887303f60f4c313848314d6256c4998a63148e29b42db806912fe479a1e9d82909ea622429c83c10d160f5420883d3117e225c49d85b71261225e0608897306226c44ad8a631e06291a44bc9e90b6e2782208c93d14da03044f543d5b05213d4439818d311214e4208889703ba02641e9896d14aa29e449e814f00d21efc071c7d701c50f4eab385690aae15942af83bd0d7a257449a8a7714920f541e948978aae15941de81cb0c3a48fc2318a5f0d7a2972439c2250aae00ac2b2801d077a075c30e95d090df0e0c99945398a4e149453844f58e161c443878a2f2cca253c526893715022a0c50b84418b6e4792208d829078208941dd83bd1176212c208818d03f64a3423e895b029e298a208c1d913620dd41d643c1aace14a41e0895514aa294c5248931149a053c3c786bd0c5a030c10a870f311223049468899110e50d427a846e87830eec1df83c107aa0f44208844110de01a449d8539127921be1dd83bf12da25a429cc5b71f2613cc8b9444187760efc7bc84f31eed104649b8a8112c221bc54143d58ad2155c2b2855f07760efc4ae8a79126a29dc53880690b6e3e447c943c18ad2155c2b2855f077a0f041e8895d14f224d453b83d380d216dc7c143c187760ef47b941c5838a4d249c08920838b13740e293811281071606f985b07620eec1de83bf099207144c58a631236291cc1b9829028201a452d8a650a223e047c78f791e463dac208840f0912121c1e983d5008a0f0494b41c5838a4e044c241c5877601a40e282a987a23dd20e2c4c92702263208bc069018608540a7960b2632225a08ac0fd077e) (ReplayFast.packedGroup 6 0x8ec09d82ec833306bc0cc4565847608e41c292b88abf10849ed45578c860a8a2a7c22503ad0f461e88881112611c43b495a88a730b0c1b94509803a3a8405593b289f31afc0a687eb106a23bc0bc956f0dce044ca1844898c92457a206c2510a960aca0cbc67107f6166c2bf803b0766014c11882f52dde205c40a881110d61f24430882f0a9e534c72f806d079254e41598631081a030c0b9816d032e4f7a241c4b71d9d0f561b7836b07a717cca8543c1aebe548ca2943bf8de21bec3c543bd9b762f7428a8dae87770e1c0ec43b18b2a15dc2de411b808a046a1c7c6c90b5d046e08d83ca8553199491f429f86d61c9a146c03b240907167e391390376401a0cdc2130422083c56d4199847608e43928372822b1e7c991405780ae3d541fe912480af0fec1fc8f5e805f085c983942c803b26c42418115003a015a012c57f079500760cc8025003a0eecaaa8707005e0fec87c4199804a00741dd95550e0e3d4a08ac0250ca9015e146801c805f00941dd9102804b009400e84e7128900960cd89a509060eec01295551369009601280571362085c2d8864d054a00ba02bc323003a015c36686ad022a03a4544411580ae120c01283231362086400e86ad0d9a03a452983bb077e211453b87a1077a0a944f481c52da629aa074c7a90ba61c2202bc02513620c9414f402f8ad2155c2b2855f139a27444ce87a10c5e14f49819884804b120c012402b8f4632fa012c115064600944d883250a7226c410b839930620eec1df802b09f200bc244873b108a015a017d67b142900ae01589b1306200bc4978a27054e0f4444f8a34805f00ac4d88217073260c40178a111256015e061819901cd00bec18801d0ad200bc12982a710e661d40fc81f1055e0b3c02b83bb055224ca02bc14f0a4e26c410b83993062015c440889301d246ec458885128720e3c3df819d07620eb499687612b5229aa1d8c379076229bc9888a94876314244e4438f803a137c4af40e980ae20f44d882173062039c07480c3013229ac1c781770fd6213c997932d07a60dd40ed438f8132030c0f389b1042e60c4089838f07a606e4a1f922914de6104532438f83aa0dd41c483550e22619a02bc9b1042e60c43f487d7109605dc07380e90226030c04c8a6b265e4cb4a9883d2805726c410b839930620eec1df8a25141a24c452388450a52030c52483c100ad009608a83bb077e0f5401288450a7200ac512893113c229241e082150182149c02bc14f0ff900ae29c83bb077e0094179802b022a1594140801d07620ef4c2686ff04ca0e3c79d8f691ec63d947a18f2d1ee208c402b859b04a219bc2f185810f810e3e1dd88391efa3ce479f838f2ddd20e600e86db07760efc2bf88390d2a152c3378f3d1eee3ccc02b8251071f0e3c900483991c623a48e0880d23f23c9cb778f2e904320e44024539b0d201a449243c1833a064c1e044418f520ab2146c4df14a100964d8811507aa0c9450380251256277444b88a90333085c00e87d7237622c4a1c8a1909a62854293814f0f7e06740c98a17305225f208ac9b1064a0a3408a8199125611044ee819b14321e842418025286e46f4454448389c60072220d831142211041538a1a888324ac10b801d0f3e110450c9437116246ec07384e300491106495801d09a62854220889f07a213a45064441803a13a4012419993620c9408a8347054a27740cc829f8556286a0ccd8631422085c00e819909be28620ccd6071156495444092fb2712232c9cd96ef238a4a2a08ac9b1022a0664494986312520a944fb83bb077e21144fc8217003a276c0cd89ff0f4207144fa85d73091066600e832313620a3426f801d057261d412997cd03f21b34b4783bf077a1b0c0cc8a8514fa0a7cc21898f06fa4af20ccc01d0d9a5a3c15c987504a65f340fc8147077e0ef436183bb108a14e410b8199151e0a7c4798990853f00ac2b288f483330074366968f311e5bac00e82b930ea094cbe681f9116e2154015856504fa0dac1ba9320822b007414689b106460a7c08a88bf08ce0eec1df884513f20a9c50084410f3e066446f865b0b62103e12982688333007445988872eba4c444ff84e913e9045614f828d13620c8c0cc801d057261d412386cd2d1e066cc478115286e22ac92a92fb1339066e26f801c833300744ed81990f4261da0ccc01d077e0ef436183bb108a14e44fc814f13f61b3424181950332066c4bd88212712209c459840e90430d1c00e826b27522084458840e904318d448b83b12376221447f89ff27e64a2c454882100ca019c3dd48ff803a1eacc37870909d2174c4fa93111401120e10b8399003a1efc455840fa86e61da14fc28d13620c8c20789a5003a00ac1dd83bd2f9a0ae40fc820130ea23fc14f848291ff007415c97cd03f2051c366968f077e0ef436183bb108a14e410b802b0aca299453788f3131623d61c1987c91e70e640ca94ae881f0074c1888f2851b26c41928323003a0a34c18840f01862844479c8bf13ed103e4d88325051a103c152892a91831c6c1c288dc881f26c4192828d0646007420788bf8572094cc3a440f93620c9414682a512510a361de8323003a0eec44b86cd081e0a34b4789db12520324b6989f6881f02fc00e802b0aca0eec1de80c10186276c4f297cd057223ca146c897017e0c8c207828d305a))))) (q (q (q (ReplayFast.packedGroup 6 0x60ba1a7c18d0e7646d40d2875b09465fba142c18d124a088c9d7834f124a06340148567050a54fc21d434f88ba0a16492818d044615642b3861f103a26e2136c26d031a0a14057834f0bf211921a7c18d04da1cec142944f015e08ec11c92b9135623a40d289c70e264db44e5879d0a4646ac17f862f073e15ac2ac8567046e15849d586b90642269c36286bf138613344ea42858ace1564474864d0c3e08ec11c873b257226ac13680df031a0bfc1cf823726f2272c291879d11ea0d3c1a4909521ca40fc142857d1e96014c4628219256214f44e188b72c4a5fb44d348f5847240e44d085670ab223a4326861f219e15f411b9093031a1cec9bc89cb05fe18bc13680df0ad615847a28053118a53ec10c8c4d0e7b1cf44ea48e984da0aac4e7481d887a076c8d4923e8bc7034440c426d8bc6248c4d7881d0a4a067410d82ff01820e7c11d8237134209b439e894313a61e6c19583af10a607b40a6814f134e58944e1481d8e7624943d289c725821acc4d047a18e764de40c645e3847608e439d92b90bc628dc39e89ee8bc708ec11c873b2572178c4a6826d13dd178e0c6823b04721cec95c85e30f324de451845e3903a08ec11c873b257224b43d085e31409207611d82390e764ae41958a228bc708ec11c873b257208dcb128a29031a27bc511942b0d16178a3d0c23b04721cec95c892d042a0ca451183af109e13e44f7473d8e7608ec354834105d119ceae08353865213e4457426d831a08ec09988fe8493252439e8a1c831b25cc0c6892304924db439d418d847608e439d92b9135606344d7826d0492065429282ff041e03041cf82fb0f7e07b41a9884b104e210c4d39739074e48a43b182f512210bee11d82370ce6269cb1287a0831b09240c6873f05f6269c339c14d0ce51cfe39d823b04724ae44d542fb935e064c0c682fb05fe09b410780c101be092439d839f047600a411b801b0166269c4e383010c2e26e404d8fb71f6638dc17a873e831b26bc136820f049208ec11b9625031a1e841a9852713851e864e1814f0ce713844a1418d8e761e9c11d8239257206340c98a2d0e32478424f875686a70bfc060839f047608dc3df884b2e720e9c3cd832330ea274a180c7a724850bee17f80df124109b61368377135d09b611d82390e764ae44748a228493092411d82390e764ae447a4249939625cc109823b04721cec95c89ab0326245c124823b04721cec95c89ab20760d4c17f8237205e0a14143826d134e26bc29182ff073e08ec11b87a12642214c42581ed103a22ea136c2ff050a0a1c291839f125109264e58973042608ec11c873b257226ac0c9891704da092411b909e8493037c291823b04721cec95c89ab05fe0e7c14382850ce6269c12489af0f424c84180885303da053417d90d104ce3d1c86a8577118919ce17f8285047608dcb1289c30a460bfc1cf856b0ab2159c2b089af2642214c0f68147029e0c6419d964884db272c4b98213047608e439d92b91356064c48b82ff04da00a400d89230166249432689270ce63edc04d89b90c2e3b7c86b467385fe0a1c49180c10a460e7c1a98673134e24a618087a1135d19ce29182ff073e08ec11b9625138626bc3d093211126212c33989d2924f193400d80290166248c4b9873b046e3ecc04d89b90c2e3b7c8504917847608e439d92b9122e26ba492c2ff12430a0c156491791d242fa48ac2ff01324d6a417c4f9109d1cfea5383a68607212c92a8853073e030410d8911060607b239ec325064e25aa39dc23b135e275c3ca882f0e7e25cc108934510a621343fa88e5122a268417382e902261a2c39d89c7033226ac3888193257e1cf40e0851d0bf2026423289b8922b4d1442782110f2a26841918335067e0d044d3894309f2274a39fc9d7105e26bc3ca873f06460ea442789a1066a0cfc1a089a71286274c10b84f88e7f268411d873e905f26bc11d8239105e0df41b581a312e523fe19f82e6912708ec11b833d30e922164b18a3f04322542417c917135d207635c968890230884b9846738d7a22ea2ccc2e9094a0b9a1a6c6b32ef90bfe4cd82ff054a248a17fc2ff135d0d2e316879d043a4c2a17fc885124a266c1a580c305fd0d2e41789be85ff266c4428893124218b43d08399043a148c11d8237047224544d08811212642dc81c834b069a0bfc0f69405251a4f7c46f803f0b3219cca1987fc85ff08ec11b814705fe269c19a83189023224c4cd8885124226841bc89d711fe18b41ba823b046e08e41a49095207e2044480846f11121f7cb6c93b9054602648d24811903a206c40888031d3a08fc2bb924e924b087499348939336224c4424921854e273a449c21d264e0dd444989aa910b22144e5430186a60bfc180928c923f5dbc1c5491d8f4a5ef248dc14103ad24664c98a86922f0de44d548ff86ea224c47ac9af11d325cc1bb89aa917f086c5a4489fa4c6225e2db9754910b266c26e8884912708ec11c836b06da07ec3bd9740910b22142ac85611126137c2ec4893905e59f42b585590ace1584aaa967e910b08dc11c863f0f5a0a8c435c1f30a81214610d973290730de4b9c482f81b61924ba048158a4a0654107987a8ffb18b46e347e983320e423e0d38105591d86316821f2ded1cfe0a082e68e77145439f46e78a324af2318c4bd07e5178e0a082ee8ad3) (q (ReplayFast.packedGroup 6 0x2f1a4f7c451043e2f1a4f6c4e717dd27ae4ea89e98d6627324f2c52f13ca39524f3ce5503fe07dc29781d708a214ac5f589e5837638fa4eac4510a5614b42988dd51b9614545f5453193c62fc42868be88a5f14bc295853113aa27949358ef493cb14bc29889d50a5a11444dc49e38a1e146c6e749e188a214ac29689d78aca34224eac77d0eea4dba298c9d50a5a14c492d8edc93ab3b94228852d09e631da4e6c4510a5614b4a6049b998ee143463f452f88a21df43ba85f90c4226e43ab83750a5e0e243b0c52b0a62341c6828cff0ec23382297c9cb137214bc2968ecb27d1272e2b185550c3d26e6310852d0a62496c228852f03ee07fc2c487510c3e07642b18ecb093a39544dc8eb1037a2e524dcc9cb08a226e42878b94939711442968c76938f1144295852d0a62370c6e2850f17c926e6228852b0a5a372c5f584f3037a3ad2228c9b908a23b724dcc43f1d8911468f1845085f70bec68b49b3802a3b82228c52d0a62496c77a84511c7d26be1d0852b0f4e1c6c4cd40e3842a038a4d5c79326e9269e5e18bc4924b1b14ac2441f8cce107a491c60f0c2a15b248ec6110c322622355c6ab0d3a15b248ac1d123b90f1e022843f078d22a633885790e6a178434b88e3103620ac77847ed820a60223b1c57f08961ccc3dc83cc8ebf0b4416682db11cd15966818d050a22343a17dcbb70a2a343a0ccc62f2d5903860708922832b200cac640e1934206340cc838912e606340cc8565071226bc45482ff01820dd42b585590ace15844d5819301c2209c42188532e720e9c3af87630f360d5414889d505ea224c4d340e18aca26ac0c9818d071222a4014801b01660bfc0ca8283055a22cc2b585590ace15840709439139903863d2863d0fda00b401180290036038404d89b9123a51042e985d51286274c4d982fb06564ff2070c7dd0fea0bfc060818d06ea0e7c0e080e11c7a07b42a0816b0452250a454c21b041e26020ccc9d7124606640ca8925115227844e587930a1a271c210845d135e06341ba891493c32494454818d06ea15ac2ac85670ac226bc95e89cc9153065401185612ef2137497f41998e525ddc4dc88a9124a5f6c0c680290ace48fc21c819927020e42454c9af031a0dd445489ca93bf08ec11b833b256d26fe1f995549153145c95e48158fba03923e6c7cd29051f063d593088e1f1e7432d46358c5e53720cac195139606341ba9329135d0c0e1ba9328832b24943e08195031a0dd417f839f047600a411c801b01660c0c4918973137e030410785290c6a4f14a2089af08c207bc4a184092ede4e6c4d58889032621543ef87fb074e05b4454463580520c0c2b384370c690c0e01485670c2e10dcbd382ff073e248c4b989b9138e030418146358052006c059923f13710c0e17d8814832b248c3e089df031a0e440cc82ff01820e7c2ac8567138e25cc4eb89bf135e14943878195041e4d1431a879511e6212c0a388bb0d720c0c4bc89a693bf0e540c647c185fe0a0c3e0407183fa07d403849dd8b0a18724edc0a9085211724ecc05f2ab527464c681d68777068c1dd49cf83460e1cbf749c984424a940ea49c581b200c24e1c1a5102127062c08f05242d1ffe3ff83da892303dc24849bd8ac2168c2d08063006126d619a833b2b4526c66518cdf19c6330cb1e8ce4935b35d46598d232c7a35f24d4cba517762f24b1e8bca934b021cb4943d18f021dcc38440e38186053c03483d101c5267605380ee8b83126401845bf842a01a49408b808a8717042a185be93371694ba24999a3a23a724cbc2650545007600e980e932b0074bee4993803a3482039c01d00e510b600e842c8e3b007438e46cf803a1b3a0d4c01d0351264600e976c931f007492b498d803a4eca4c5c01d26a9262600e9764930b0074bb54983803a48822e5c01d0b9525fe00e96c892fb00749f2497b803a39ea4bcc01d16fd25de00e8b7892df00749a8496d803a5af24b5c01d2d8d25a600e954692cf0074aa74963803a515a4b0c01d2885257e00e9420824b0074092495d803a501a4adc01d2829255e00e922a92ab00746764953803a49b24a7c01d263d253600e92ca8c73007431c494b803a487a409c01d1025252600e9270928f00749254945803a46e24a0c01d236d057e00e815e80630074018456d803a15b249fc5b728a924f611d8237067261d249dc983149628eca2f8a569273085cb8149378a0a5f6249ac041078d18060fe98788427084c300493384360eba41cc795107124c63179884925f0184bfe492d8f2e5cd2495c7190ea524a610f922e924f161cb8b42c78ad60b1a490d579031914e60d38538922f0ce4be648ff8b525fc247ac5832d7123a62bb9514903b087c55042bb82ba0aea3d0c3852df11cfe04493fa88631904218473d820a5f2239dc01d05060bfc9624713873a570a300c79327a114eeb0b97a0858f1b44163434f81b24ef2142c79b26f509b62bd8600831b0a14136818d0e760aac9bc89cb1246087499389ae850b1cfc136818d05fe0e7c2b585590ace15844928285135e273c4d3862f0f3e1e844e585232642212c1a7944f034a271c38988bb13421afc39e434f924a273c13689af0f42272c99088531166087c2ac85670c3e26e429d850b069e271a142c5670ab224940c68285015e187c39d875b046e08ec9d28321094a) (ReplayFast.packedGroup 6 0x59c5224ff78be21e2a7f6d1352b7d3ede3d585409f37158c36c4f978f2e1e646db46fd8de61bf43c54f938db21e2a7c8c5eb0ad93e3e01381669f0713743d74f818412294c0b38109094d3df63c5837314561b627bdca2b23610d7e1af809129d93de61af82089eef0a0c17f83a50e9e184430c86830ad93dd63a4874f0f153dce0c483451ed71bdc382878a9cab3f2472a8fc29ed3262c3ac4f6586522d72546c1f304022a340c544c580be13127b1c6b3178204bc2534f5fa2f213ba7adc6e322513d5e1128f47b03613ba7a2d2cf02410fe67cb914b1ede0fe47bd4f3f8c461c542b64f3d93121c2273dc17f030a082202bc0571cf6446a79dd6231f7d3ce640c97752aa90ad6371857305693cce3ab87790b5e251a797c4bf080d3c9e7fb817121713c8e303923e9dcb3b943bc802a9e2302241ea82789e0b021c0594efd9b9e187277bc03b1b853bd612383dd14560c4c52b856c9c6f38dc88f4eeb848e0f741048945146d3b963548ee18f461d5276ec4cd1d9d3b360fd8ec583e6076275cc7790ede1c2275ac4c10b560c5c0b384ed0db13ac626593e89d2702242fa9291288a10ea493c77b124e1d5a745c22d041139ee89683ff1ead39c612193910a8539561ff8f109c931a8c1784e438b26370a71fcecf096e3d6a71bd139087e44c2710d12b1eb20fec88f4dcf931225226e5c94114a9371e3a58a3a9b8b12fc1f74dc38aea3ae26bbd05b07fe3caa6b4d36112cd34ee52280b69a6b169c1304d21820a00c2687c0ed01d60822684c1fb04020442681c9470ea533b6356951096531c745d24b1d963a2c645918b272c7a2ca2504cc19183a0c9c6164951872a575c1764249849229044a883291411330e38e8500997f041c0b34b87a92258745c34c959aee0c9469d4c7790e60c7c2cf85d897e31ce439b919497d31dfc283409d807e3a4c01f809c97cb19bca36441d8bbe10725edd23908752f2651582cc92370e3448d839097870de45c74ba58be210ea2a2c7390a890da61b4827e96ff41fc83d873920ad0a061b4828096f3488c32e91ec96e310a42814b6b8a3614345ed4ae98356069c01844c5898a4f2a556c09308712aa6192832b1a692a864b080ee952f07cc9b14a95874605641044a93aaea0db2547c223144d2a3609381370e752a2619b96e4950b4aa42f5845e9507160cafb4a818e760a8a53ec2932ff529ee02e8059041129e60fd9259235219042404a7780aa0ff40b8803700dd29d61b2820894e350f40ae849c94df15fc97048eb91d649fc0124a6d838e0822535c13f2ac529a631e881923b25902532c53129d5298e048820894c331b463285ff18e125ae19a896a94bf10dc21a85f10a09296e104898d14b5204e2c288132e4527662be823e83ef07dc4ec49b583ee26d24cdc1f71335107e0fb841e877f07dc1df4a5d83ee40a252dc1f72b4529660fb964694af07dcc084a5583ee607a529c1f72be9182e0fb860a831307dc0c44a5183ee5a72526c1f72fe5292e0fb97be949307dcaa64a4783ee5d0a522c1f72d551a0e0fb8682947707dcbb84a3983ee5d1a51bc1f71f3528d60fb977e946707dcaab4a3183ee55c2517c1f7250928b60fb8ecc945707dc9cb4a2983ee475a513c1f7283d255e0fb8956821307dc0844a2583ee4e62511c1f7240d169e0fb85a6929307dc4a44a2183ee47a250ec1f7244d04060fb8100820707dc081478b83ee1e2a104c1f70411286e0fb86832b3128668ec93cc942f07dc4ec83f0942b07dc11b87450e9618442d3856c8a632ffc2984a118bd609ecbfd865c941f0cac32a4a0d900a471c76c4a078cee0ada502c0392725280e2bf92d29403113c5a249ff80820f2a4fdc02704fd27e600a93e083ef07dc77547ed85b21fb24fbc3ff26cd27d6123826883ef3b140fb8e7093e70ca472f41f7939a07da42bc2f52f1112b602284ad10ad27be5b48b6b0a1a2dba4f5d873100527a60dd95288fcf1f9c21d49e787ee4d9a4f2c04525b92786272834493ab17242b649cd887a1ef24dccc271852143461749a78b0259aa4c3c03929491e0e11f8809100e2354466877d8d2e153493b47758bb6550a297c027093914b65568aa90a1a2aaa295c9a717c511462ba8045241508161fc936683ef114429581f718f107fe04482a704f107de0ff89cd03fe14b422881f70f062754297877d0eea1acc3ab8375130e0814ad349879ad22f1a3c1cb711619081619189d50eea1df435987530c2618342288325065608143c180e912f234d23fed7e519c107fe228852d0ffa07fc4dc47fd88a230823b0caf10a1a2ba20ffc77d0eea57f20fbc7610ffa07dc0ff813503b20dd4951833f2b4e114467047fd864608140fb813503151d863b0852f08a21df410287750f0627544c384e717de1ff41918bc7064e27345de86b322d20c7c3a9825b12991ff63b08451178e27543be87752b4e0dd44f487568a5f11442958c790a5e1d86228852d249114be29787fd0ec205044f047618a5e1294228852f0ffa05043be87750ea61d5c2fc83750ec1271e0a794c48ffb11444e3953517da1ff458684e717de2fb4aff84e517ad1ff6228852b17d61e744ea89c70efa1dd410c853d1162236c5e387fd265217e4b28452f88a207dc0ff852f03ae279c4f28bed0efa27543ba89c70c5a27ac3ab83750ea617e422889ef2dee))) (q (ReplayFast.packedGroup 6 0x2f5628b851917a94bce3c992f32c8558767c3915507fe462ab0bcc6f18aa0c9c61a539fac6e30b24a6c6130f4a25344a3939eac2b0b1c2b6560b965632641958c5cac133e1c0b8901ca7331e9412383dd046e4e6286bd0d70f1555e66179579183956661c2871b2b31580eb018b2a963f2c7c590421386f6084ab01cb211662586c582440388060b22a9ad535185157f65c98c7118d6586c62a5563aac6317275dc0491d7557de635865518a957d6176838505a110d6049843497b72f6c2b655d5814a02ac01855d38b0a188aacdcc29185a566c58d55d189de128442255cb98c6145c62b55c386ba0b4c52455adaa9a2c82936c1a524d92a3e1ca8a8f071956a628d8ca0ab4708441d755998d6634c2ac9cba106fa3282629c37718a555e61be8b8aaaeb195464c55718ef61d62ab3cb310a2e2c92234c19308d12c7e5988379163d558eb198c9a991f2e641be8c8eaab704ac09e8030aaaf1e6c3ca8ca0aa9f28b4992554d96620df4582526d83fa18040d1926caa8f088c05780eeaa7731c41be8b92875344f47e3844f223d04de3cd83a8824f04dc0938030a3e303248f8553798f24ca462b5535983a30bcb0d8b8a952b2a54ae292b6923f247c1ca5531a5a60e529f8c98d27e154b662a932918d5169e1ee85a6aa5330a432a8c1c812f558c09f8096aa47156c91d5513987a3224b1e8c82aa23072c687550d9336481a634cc7118aa2e4ca2f8c68a9973a8423097fb06e54006a8580891b6b156c9e683f496d73d54875817120010ef61de8b6b17c6143c6da54c3845603ba0d4c1a90a052fa60fe8be8812f07e404b89448a13063428481d8a8870ae41b5543b9b3e35646d2961b17ad336676093671cd93356a218e7a99a733646698cdb28763352a59c6130c1a199c33289891e7a1d1420f54afb02a477aa53c371034e2f241b6549f835a06ac3934d7987462514018820902160c82694d60f257532d66b38d791a52360cb1e8cb4a5a702bc11192532c1e3a840778a3325a55246057937b9d425d42463c8c704853abe2c48eaf26f548ae750925324ce48aa9bdd37b0df9520e1b18391034a207a8b4c2b922d14bf63cd92fca8f7144c2878d9ea8db25f4b075457a53e5024a2ac01f07e9501e1ca8391236e501aa21c9a51d4150fe2268ee6a8734c3427754338da616ba6e9cdd3221550ae1d08208a8431a9cbad522783a6489c1ca541f8eee1e243354e898ee23a22a0ac391072a501e15c8372a7f30b6ca96522785b2489a9f8cae907214f9e2c195cea7cb057c4a2939ca7c30e541c882d320ed4f7e03181a8a7b717cc13d4d059a0a53ac67053d18ce242029e5c5f30f15469e67c92bd19bd3f168d38fc49b8b07dc6e28208a7833ae4bbd8a38a34f11248d353bda24e3d841ff9144a77733849948d04a767218c1e553af9b3e36945eb851b2757367c95e8d58a73b167c36c539984b64e1a698c7a50ea92db66988b6d168e0c9c5aa5397947628ac17753918d0a0ba29c3c60d0c26251c8dc537b8e92179c3114e91975e146467c4d319d220c941958d3096eb091c1ee8261303234d25b4cb5d1b1e514c6be4b0b96de2d54585945f16d12c466ac86551b3d2aa65ba8aa916222d5a9bac2d90ff92aa655494b2a6df406418e5363829a527c1835361891e52929afc5e70e4d4d6e04895aca6ab0b7cace5351842e57229a5c3590596158caa15349a0320c8295ac799256a50da9a2c4cf0db2428651d90a0a65f17dc2b6532783ea080c0c552b1872a4ac41c85323812209fa98fc585252d4c462c2861e8dd71e5c375530b8f321e3c7035303815a029c4bf502b86e61c7c81552fb8b0e28ec35b52f18b0a5d9cb96874f0e92291a4d2c04913494b860b8811ca5bb05c481052d785720e42969c0cb12b5302616982df02212fee604851b0a1a2fea967c71f0e462652966c3a10f16439650e90e4a59704bc01852818e3e0dca7bcc779250129467bc8a50a58b43e4371915aa57f4f0449252b185a60dca951c51b2dd94a5e52b861ca51b4b3438486cd04c14a16084849c931f02944c752298be648a2940c5f7203149eea4c84a6a4e3041c5e450778e4a41da936ca570e4d12e625c84ee9ff307447fc526386be17acb208208a4b316242fe861ca4af291405d524f8c32184480c524b834e08240838372a48728eca00523d8ace156430e4f8f803e3e3a917c1cb148a296400a80b6a45707dc1fa522986c209ea913c373072148862128818a43f11d452c520783ee0fca8fcc49d1436009c06e51e9aa260fc28f3c7192e4a48fa8f1c77906ba0c828ebc5a7146d474626583f4a38b46dc29c49e189c62782567d3b7159d46f630687a50c261d248dcd0190f1546de3bc835d06391aae19c86ab0e1146961c884b10715465e0fb83eea30b1b3419c802aa3071e8c51a5177aba6364a8b9cecb2cd145a619b935ea2c33eb49b38fcca2974f04a1a5135822200c2898c33f151944b62f390e58e3e15b286bd39f0da615b286acad5064e2b6a25cc4b9094d433ea86806e9ecb348c7b28d8ea16f086454f50a18d06129a815c7230ad940a61d2899b24b93e6e2ad8f9aa04b46543719190a02740ac80983ff1e493c2e7d28f0b07fe3e82554caa90652347280dc99b07e1406636a86d10ad9402625e92c8969b1afc5a6500589961b62801c27f0ac60b427fcce61016e) (q (ReplayFast.packedGroup 6 0x315c1928c36a22b318c32a8c9aa227445488c873722255baeb758b2ab11b5fec22e56eb98ba0c9461e4ed39da62ad2a46d48d1645402e80581711eb95adea8596ea9ebf174c7af5391a7223912b59c4cd21424fa21e6ccdf2d6630b2136c26d079926664cc94d2a7bf07e40fd93dea797523c9e5954297775adc6b04b07960e2eec584832917a5619e55a865515813d7ec468f5f1bfe628aab2d17901c255941f9978f002a02dcc3396aab147628c13458a598ae195463c58a38cca3d94c4e58a1abba2c42c4fd7fb08b5627687c87bd2095480e90183c8b1372ad4562832b153562660478208b12f371c3a2899b2d0962569b3904ab1271c6c1c55891854e5fea21ad29511ce10d2c47c5af259932fe5328c7894eb32fc53a5657855619345ca8c79136e31f44dd8c7f18922ae44f19656b11b17541345889985a33a41958b3eb10b04b40e381f70061620e250849f05e2077a136d20304d962069b39158b0fb14546fd587b83e607c434c8a229fc72dac5a28f2b02e23f8ac3cd0f930ef2d148255873a1f62d14826586f8722262c6a155f5abea0bc2c36c69f0d5e15b2722c2e91c8a0bc2c34c0611305619e1f997bb00b6108c40c5493a9260902666cccd21f161968758b4520892086224910686670ccc4108240b0c75dd4ab24bffa6fa0b3217dc2fb17fe1ef2c30d36721d5616e31e82ab2f1e4f62a32d465277161662b6939d0bd9615e2d0920684ef09dc15158558f1628c43255241ac6609ea0e1c1c3248140a696490290aad614e518856cb0a3074c05c584fa0320c7aab2d17907da55942d4831eb09b396cb2c82a2b0971924c2544c58636131418c584b81b60a8ac24d38f0ad9610e3c5899b0db1610680c831ab07b161c37786f90d524a5ac1bc1fb054560c69be82d09ccf03ac07681008d33022c22d46938d32151c34944ad895a218c0058e66a597050c965582d83a645cac14c0eb0205609e0449825852e5a82c10c62f2cd5607e4b485e2b033145457d581182160dc2c07d37d059d60265bc97fb11cd374e6e990f8affb17b421b84fd08ee0822bfbc96908f54a1694284a69d172d241d796d11c090c3e1878e8aad93195462f4da58ac65b221becda51ab20df45eb54b99b3e53ac6ac54619ace35842868d5ea2bf518467e51118cd6497c8af4fd58aee1654a5c4447a2223f5422357f3a2aa2d1483d4d0593ae34129e8d3d1207d2ea6317862d17515fc6bff866a80e717b403983e12eed5f96185835b04113f3e9be894a9f435f947e781bd1f415f960df81b9201d5f769b38fad089a41eabedc74b0e8a46e2bebc6492dad5f4e72391d89fab11347ea47f78f1e1fdabe6c3e1084615b275ac1f91d695f268ec92c8af7f08ec4c657bd83a2072c104574dae9a0b429fac3a326fa4fd2bdbc7811ef14b6e2a892daa5bf011496f537d820e4df2bd6d6b90c41449e89391290e66448abd3c73723315e2e491863b0b5d5d06954845aa2131e143bb87089f7b0694ba844f5a21213d4ba0843f1f795dfe2c48a570e8a1872bbbc5ed08655dc667c865519bd50ae085810728560b2abb6c5ed08715dae83297d71f59484e3d187089fef484cabe45ed8bda3fdabb2cba52ac228d2baac5fd2f6d111e7e68447229d5d1e4a48f7503195d163c085e330155d0e1d186cd14ad23ee2a888faae635cc4bfd5741a2123eea5f1c51917c55cde3b3937e9e7b1e8c79e553baa763152b9ac7a30ead46e61d191b8ae6744e47ec81b920395cc6a088606a5af0bc496b82ecae571aa43ad57178cba0e42b81cc7d2df32c9462b8a0f18f1486639a9218addb1e043bd868912d1484e90994d2add75fec22f4f9b9f361e2ab6cc4971985353e1be8d4ead93155430e56c78d465e6422e56bd92d21202b5dc4fb08b95ae62c4874b14ae187ab55d0191305186e2b1861aad3b12c47ba569398f62ae463c892918ad5a2615c836c9d6b07c40ea4bfb8a662fea02ec05d1d69285630c8a1491e70844479567f842e59fa938c20324e135a632f8d6891d7011447546098afa18224f1c51913c513de3cd84f68ebf19f43af49978c92265a4cec0cb133924fe3cb893eaa671e6cc1049778dae25da700c71f1c014c2e3cb930a96e319f4a9941ad835a2dc2544c1591511248eb44892291ff017c47f568985560382b42c6130c1a0aac070856c8b4f091c2d347d580761f529c6c3b7271923ce29288f2acff18bcbfb423384665e2ab3dc385304959ae28c933a92bf59844af565783865c22ac9d59318c1323e6478c5a9e4710f47914ccd999a443a997c8e723d93c1e15580e1265d224678388912f1111a66c88d8f0f1e11a2b28cd710a362f1a9b7c31d2cc225128bed36f046e0c62234cded16ba35f46598d8f1aa235d45e78d910d7a053c1cf8468a22345f47ec844322a92f06825936721f121162778bc11089260eb308982a20b338c9cd8ca29ecb443c87c844b2215081682690fb220a08148884b5196a23d92b24cce92a932cfc1928cca892b167c2d084ef02be131c24a89bca6fb042c1044e0185820db20d5c0270356380296cc7a90e11336e33e836e976f33a46658c2d25b22eda487cce92a92336a388c2110f2a4df2234c71108d121c63ca8871121d591e3578638ac8749ec17756338ac617cc9ce878a9aab0ddc6aa532f8c724cba979c51725e5588e0af84b700c5) (ReplayFast.packedGroup 6 0x20bc1d74dd188e6101a5adcb5b0caa5b9c6e84e0ba6161e4c3ce8e0aa5f74bec3c549c581aa27129d7d46b0d254e3e2238b1080b30164240533f837e37da869d19322b60ffc7c64fc384824d9c4019125213a5b547aa4df7a2aa35ee9b3907a9963120406a97de96b735b465886351ad5271e6bd89c716b532ae32a8d1521a632aa5dccfa926ce3f0a487cbb9121e1954a6e862f1945353699f82ee9a7f1dcc2d744878ee2121a362cd3f1a9a1b146fb538b87ce50ca997d25d05454bee2d3864aa56745fc1ff8f7e99f70ecc1dc9152994b2cdc6528cfb19be59fc662529b928e1d5a938d3eb2362409e342941c999733a46658cab167e59fc68a4fa1928a0c8278ecf1d1eba3e841ff902703723f82920c76f2dc5480e47a85810aee459a8fbd05726ce447a703d63f0a0536567038d9129ba3652703c6551c0d450e27484d307dd3c2e0de81bf1e153d767ae912307fe450a8e9d50728a545ee82c9367224535566aa8d66a29b47dcab550d38c5e5b9a80bc5651a2d3e660d285029c0f5b9c7034f79a6fa2f227afc1dd2526538a086c10d2e0127fe47a89fe905b430c86c914f105a454a01ec00f00793c1e17784a7265e590a492cd4b124a37d277dc7790f021e1486b4aad8bd22ab270fd42b0599350e4cd856c9a63392c223437d86fa4eba643c13525352a3615c91690ef20db2544c7232d112a166438c5906f2312a531c5f1248d0496092929a949b073469d4a25a40618124fdcf9922f645341fe916686d302441b4411b8be60d9c4fd8a4c81c7046c27380e292f7239c303865c8237046c13449538f324acc3cc86e491e3317464c8327187917164a38754811b07dc104808d006107d61428b8c82b740649a7411b81c6138408d413387220b6483b411b8cca046c4a982a901c604ec07185d503ea046c4a986690cc60aac070818b254a474c54b93270096056cc2b84810b9a1714153813312f623c49a28a2e826758cc0994203811a298a099c56d248228ecaed411b92a607d42ea86690cc6038c15580b9036604cc09a816903164a94890932702b649c450498571ffa43e48258f532206434c07a858307f6046a099c0e30cca254c15580b90baa07d40d986690cc605a407096e5151204cc0fc820302b6615c0ec83752a6e42842e685c51eca6164b0b809f2bbe276440587e5000a407422290169317350c616495383ea038c15580e112a6038c2ea81f50cca262c512846505561a62512c18b254a4484993815b1412615c87c91031ea60fec60f498b8cca119407181f5027617142e680990cc619a415580e10496062c8e9815b13151a6634c93d89317262c85098589317199422d445f951a0a8a215cec1168a39b20fac66501c60aac1108a8503ea02e4154d1b3184107d633485c50cc6173415580e101c6088454282a90716175460f83950e360a9c0fa81ef0cca627c8158a2b0ada3c1c2ed842b0846119421e87290cca0aac32680c701660fc401995df260a23441368f668553038c11082ab0cc6175433280e10cd207bc2e685c50552289454281f5099e117c4c595351d06307c5048e21256e0fcc0108a489317262c6984d43998a0c9c66f4a25944a612222fc6690cca198c77d92fa85532a1415380e30442199415597fb1a86199422f82a918412a1670f8a850b8a1734071822103ea07c40f786690cca198c15580e130de0aac0708385259a501c3bc84cf1ef9387e54282a70b8a038c11081f50cd219943319229145e06147af8e1f07213d7e1ac92b72689350e22d80b8950b0a9c2e285cd01c608840fa81ef0416175433486650cc60aac0708185272e0bc4173856d0d163de4542938f1a864d3c3bc849f0d6611948d985052cad350e2e286690cca198c2d88a4d1ebe008426786b308ca46cc1f98d42950b0aac070856d0b625fec2f98a85055228bc63e8c7915721ae495a4f798b8a173415580e103ea198c33480e3030a4e5c2b685db05ce08840f785d50cca193404c80b9087a62c49c7951d149a4d3cab287791ef24e2c2138c692bbe3bfc98258b181c6088415580b9054e1994c4f58afa00e415c88f811d226d62b6b208a50928302c4054894092a704d44a9818ab15705fcc54ca4527b162760828a48b0f741dcbfd86c2ae173f1cadad2e518c951561ad83189fc712f4c214f6998aa311c1bc8c70886310c4a2a40e384d219940714f5f986a4c9463795c918a9038e2e980e29df70aac0708f689653315c1958c7c81c7038c2ea98a91ebe3bec264939f16513bee07185d531523d7c9c087ad099215040f88b2923662aa4aec831f0ef2387c63a8b9518ae2c9463e8efb18fd387e359921a9a870e44ac48e2096535c2c6328c7518ae2c947818c7c81c717142e680e31ebe1eb42a081ef08ca116c04584c909ba4e0421e82ab01c2193406380b307e600ccbbc8bdb0bb64e7c60f910f2b6a387c4688f5081c717142e68f5f0f5a15040fa81f103de119422d808b0132132426e9381087a0aac0708663054e031cc3d97fb07e64284bbc856d30b22ca421383190572350ca0a989d1fc631449928c8f2b5a0cacc4d80e318b13f8e7108fe3161562a67af82ab314f4e0405c5549a6525522a59d4b30d4e4422c51c1df094d3fe605b801f1ff13d7e7af8268acab2cc4b2a8c62a5d701a410e92eb2b7d4466582832517193b4e7698a9a986f)))) (q (q (ReplayFast.packedGroup 6 0x13e619484f8ac470054b1140978402025a79cc3f71e711ffe1da87fea7831684b7a5109a2124f029c3c7a5270d14261118508a3cf1d248f346ab8d9a1aaa493c773124d3bae11b8eea9deb08ec77a47838af21e0a4dac3a31369264e2c48992ab871decae14f939b4a5c8c3d78f928c5713944f546298c5218ac45c4c9b9936324428a8b9c9c07609408d4d258b0a275268fc649181758349104c039a4a60fc68f4bfd9c06300c605850d17f927ae26e89eaa2eb0cac8ba560d87c661ba99fc2bd31794b168029296a2e33f345a28fac94eb456c5a2908093d727ac202845522e21164c76822d2cf210f41fb842b14ea132c66b80c7025e059cc5449eb88aa45c422c9679099627ac25098ea93d7132c1fb8455087a59e48b8842b31da08b42538143025e031cc548167066a4f640428f05254e031c04c822d07ee0ba403f98a914a60bcc15e831119ca03844b388f513d661e27cfcffb037e06f47cf51f7a4420fd28b8d171064663b41fb933ea2e31154b3c845d0bd20bc40978143094263b421e83f701c25834156873b22e209944ee965d054545c617498791bfe45c48fb98c305722d149628c50a2e3419483e90810dc645c2b64d6c9192d63be607865518292d4e720803916a563b6b3c84cb08aa58bc22c814131d70bc419a8cd6b1d3447c5a29056b1cf26340ed532f855a4cbc20358e5a0ea638e1009412b1c3094c54058df985e2e2c28d8c28b1bb098cc2582aca9fb005ca7e58db868a25144c88208b1b306840ed58d7b04a1e2ac6ac13f025a00c2b34d51d2cd1583694880952ff65114ba4803107c65042701d60d0a36143c70158d38bd22772c08c99105595cce1669811059507160e29732b19307640cf81a50939409e2f592d090fb121443e4a9d8c22593a43ecc2d10fa2a7422b8215167d3fee7fd90ef03763ee2164c1052b4a409c164445589ca137422a58c584ce101a22ac4550172631491884472e05631622a98c914ea6312c67d67f2b1e09a2c62c0b907ee37fc99fd7d322c24cfc8fb57d397222e745cf892915453d6e7ad9124aeb3144c5ce52bf8bd6593c9c1445588aa0504c644eb19a224d8c6c0cb210caa2caa688cc330caa30f253ac3353189252e73080b927520b4222ac4dd08a9046e08d878a89e35f4cc254455b19e099c688948b31920bbcc6783350646272c31085f9055a098c14a8455080e13c405c822d00964df416892c712960d940fb44f18c0e18844e5970f03ba39847584455855a0a5414b88f505de1ca407084072e7e4764bac83e3057e1c6c13a84091c8e610c53a803109e21e34105822d0066012c25381b30132121422a4d3d965613e461e445587ee132c22a4d27aaca34f46c78d811a4e4afc29e4d3d96921954b73884f170637cc3b488951a7a12ca688d8cf0c420ab413184072cba612c70a84cb1a2163463d38756b19f0bc4c6458cd82e23d62c65d1211f1e5f7ac64c4e52cf16316134989984a60ab2b49d677183959e626e98c6ac833eec9b38fa685430a84b205507853a0ab2890caad31325f7a672ca81055921fe19d912090fb30b425384850996115c6748b3f1a163a2ca83943488af195459a93b719c91156c62969330ce21f422a84570796217c45385212c5619544579679164121f643f887d10aa22c41d7853d18b96316c628ac4b18f30b458d8c29141e3072c62d56518c224a464c566f84a645e2abdc2652c0145c67d69079008259ba4f5d8c32af627ac37185bd118623248e0880d047e40ccb77907093d74204859917113d608fac61d15726ce41f2ab2ce050caa364a655ccab194655946744efb8ee23bea6fdcc030a2637eac60d0cb06924382c5fc25902c20d3ac5ed0190ada25a42e4825b07c216bab22c21d2c896186c309044b1771b8c82d58b98a32142c5fe58b7a25a0dc2c5ad2c522ad62ce80c8978b16309948bc589f84b60c7ac42c5c92d33096c134567f880e5306a5682689bfb4df41644ce1ad3237f259ccb39198e3384653967f1a0d344692e92c90545339e1fe916a99930e8c1868a56976b53042858519176932a640c847d0c8a0fca59ecd1119ce332459e967f1951595e4b48818aa4b57140eb52038d7a053ca9284b4a24706ecb1a506b8f4e4a6a0e2d657038923d690188f520de15cc8355059a2461ef482c587d861a0d743c5586f938a1202c2cc3a10591612688f87bd20ad488601889c524414ed62d493b4af93415c0df8faca32f527411f438f871e5d1a78ed54b232d35de6bb90549c0f13bcaf38e069e173c2c78e5701a01a407c1ff8f20a7bf4f7c28256db89924fa2b6ac96d1af15a260e698849bfb37542898dfcacaf06f40df8fa29d8b1d143a58a469d23120453c8ec4998b33447484acf998a33e2566cd4b0c6637d254ecacd159e2a72b28c3e1080d5836c3e8e0899af590c32e8d4c998b2cdc616960d198919ce10c86729767343466b8d0b04262ecab1fd223094d58ce54c96daab1f5f242034a718aba47b453855658c6a33aa7e1c1fb03de132c9424e9199e2337c67c8e912b4133466688cdf06ee2eba5eacbd52ca1383e67e8cdf19f2586c5d74d55896e4b221adc1f906b60c826a7c08f1c951baeac786ea8a5714ac6aa8d4f068e0dec29549ff97723f0c82d902f20aa3cac7188e0f13fd3f0e24792031f8550ae80693671fd1501ec0a8d4c905f) (q (ReplayFast.packedGroup 6 0xd043d7833f13d60b7c16983750c4210f4b968da5066a17e419183f709961b64253848504c6099c15698c5074a497438881b307065cfc6d383f5003e008402f94ed093a5ef499781a50c4e1964c2c8a751b2a1cc4396846907320e9cb73884b0d8a22ea388c3a505a60cfc116839102121274912829720ed196610581d71bd911a668984690e221e4469389c71aea35f469186590c5a1af41ce876c938f14f4601983f115e1afc6b988952b0921c680790692aa2436a388d5651afe36349db8b5e88d32d5c6c84457a87e38ea046c08d0c26183430b85d5080e199c33082a704c60c8c1fb80e109ca138c26584dd08ae2784bed8ce123721c6453884a7022662f222bc3350d663364208814105be0b543ab80b9045a593c38c98cb088e379cc74441188221d24850984288231acc9cb408d89c6137404643e594224f82046c4570baa101c333866104c60c8c07084e5099602344f083a324861c4440e846908220f940898d170f2a0ebc42787eb167e05e40a78d0a88d30c8c32a871087cb183c30a90190746199c33090a1124649b41f284688e23023433386610baa27841d180e108ae183c30a90190996101c13184110e22157451590a1064204fc096816118160fd2388c4110646098c2ea84570c1e185404689e101c2199c33083a32486101c27284cb19d240641fb892307ca49b4234811331aa276c6fb8ad50f2614344e344698c1e185480c8d3d094e0c8453881f10402276c9b88d7888230c8c0469534853f33bc5d6851b20b1023622b843d0cce198419183f719b20a7c04690a102820b7c32a956331d102362ea84e5053e20741fb8cd9066a132c22b860f080e0f3c33386610bf20c8c491984307ca1c2c04687110d16127c16b82e119661954ab183a710e22b3214fcb6907ee175466c84cb09ca115c20386670cc20a9c19180e1053e157485094570226050c0a0812f05be302c7008da708d2104428d8ad59b2e360ca238b6288232f2c5e9944716110a7e5b483f70baa336419a84cb09ca115c3078407079e199c33082a70646248cc2183e507c21c2c6d38411011a1c44345849f05ae0b8456a829f196758bcba5982f0152044256acd971b062b545b1429f8f26146c5e58bd324062c22046c0e10942050c0a0812f05be0b54965822d02ce527c0d6808d053d1c462ea840708ae248c1f083e507ee336419a84cb09ca185430786670cc20a9c2538711245232cc11693e123f132ce2d480e1070649b445e96bb13b6074405880dd14512da61fb8457087a5fca208cd231b1e32cc5b48d75073a1afc521889908211c4617791352589115e27187110baa101c27284cb09ba115c5eac11317a93756ab38b2a97ab0c8cc5e4457879e115c40e947128020c8c5ea84a7090a30b452183af109e22542578d0d1a02145c6854d3d894e0e8c1868b7923da605420f4bd5864659e257cce091bea514c5c24457864633a4a389401094e121422b8c2c95ab290c9014a6589f2213a388c33f066a51c4716866707ee132c26e86d919b2295c3118a650b121c42532c32302820b7c5328d3d0caa2f52388c5d51c5a51c419a84cb0db20fdc66c841f0e160a9c203945709ba0cfc1e785f906461c4404c94af13660fd4bd280bf1e0e0dd425384851baa317440e83a7109e214c44a87dd01ca2b543198af89bab19545ab92f318ad2d5e6cb8d83276e2d8a566c84f112a2b321a9d4eb1ae22d5c6b7879304320d4a6b5c21d216d34f653294eb18662c846308a430ce5299662e881d1a791c463338e2d28e20cd42ea84cb0db20fdc66c8a570c46107c38582a7080e515c26e833f0bf20c8c070804b3192555c1ba9483094e5c24bd2844703e627140eb84991bda14c45328beb1ad61c446ea4a6594ca4bd46b84cbf997e315ab84d8150a5f14bc21c4353a9d65c2468e835316ad555e2658f069a7b317464c95571a7a3172c64ce2d07ea007c72598c919ad34f61d78d3d109d6326a4181f7045a0e0c22398c398fa31fc6248c57157231e4bb48838b0b34074870915511d6463a088c0e1006204440594bc9b0b22f225dacbb51851293605c8049149962f66168b1b184a511c6144d4394ae350ab7ad0d920ca455c8f5900cacf33074a758c28aca307240a250299b0a16244aa97990ada3e443c591d90dae40a29cbd39730861c6cb214abb8182032455d55c3af4a0fd2a03d8c9094d4b162658cd6a26b101c26584a7280e266cb255017828221bcb214fe38bce3f8c52b4ddd8d06610a6c2c6d5149534fe2c4972d1b4a4b125accde72a6d2a6654c8b0896972d2c5ac45658aca405a689c5230a4e14a46ee45c38b865942602c01d1312292a5fcc5a704c1278e3b88d3e93af263489a45119b0a14446b5456593ae15942858d128a63278c2988beb180a14445fc4aeba932096cb2547618ec22becb3c8aea8ec3570c3b056798a222c02ae1c5170a162bf29c5c98925b134261518d0915014e1e04796bca3cf5b2c6004bcd979e142c5e65175a3c25f7a088c98d022133861d19386927b10f48f346ab927a1aaa64ad17519291e0e39a878293c7278c67044358c0e10d29a2c76f2b851916322938a9c1714cc705427781a609da4cbc0db132d0a862f782a09a4308ec6904f9184723e42543c0e105562a1a1dcc771268903f61dc80fc892b158424a4f7d87423df27abc2211ead) (ReplayFast.packedGroup 6 0x25ee75092531e39081e19f8207031a08ec11c8ea1123d081e19f820687f3129c6a684fd19ad0e5e39a83f8840f276c24f82ab09ca138410382670302139c267833b054a3a841cb97551396494c3884397844e0c8c5ae816915aa1ddc3bf83970a0a1d64298897a96bb0e2c1d08ad493b7081c4ed4ad5aa962b524edc181044e0aac27282670676138426783231d42276c9e18e1516ae552c3bb83a10efe5a5a5abc3ed2aaa5dc24edc4a703be089c0b492532dea46cc78e916d1621081e4ed849f24d2089c15580ef03f6081c065893708ca2be63bc876f2efd2b5660f8d1131de2be432a8c592c7a316a4edd2690096089c07780cb12c2604c2534569847208ec0c68569123d0eae2ae85550bb20eaa4d6d85711e73b3c134489f9a962efc28a8d408ec31d8444f4871819223ca3b0cad5135a1d842db832710e257fc69c489f95aa26b444f8760936326c499489db19f12d3609a937a967f33aca758d1496133244bac8c788e435114948827f0e42140257cd51331dd2b566f08cbb1a8e58f46f849db985a276c68a4acd8c42385494d4ab99c0215b2538c55b07d928466158b8b183e30746068c2d0c5e16dc10881148dcf31845d08c7d0dce32624edc5b7176d271e1ca838b0e365d6a4dbcc7518fa319463d95ff18e525ee73a8e971cae47ac78049259736326a454d18b20f63f6453f90ca90fb599cb968f9290e335f45fa8cb9103b18bc90e47619be6352465e963d1bc51cb6b618c068a27144c6fc46698a2632422e5c533317237322e1c89529ca514a288c81d1ad50d6e40e8511042a2b6a04fc09f06b6137427184e509962f521adc08d01c20d6c3d287530b965c7a1adc4dd09c61394265809f011a03842ea8263054e3a24a0f89e1080e170c3348395071a0d6c23294170152129c22d81d1128a28a40fb921e8cd3023404f84cb09ca138c26e85d504c60a9c4f084070b8610f4b8f8e89094e116c2af97fb06422a4cc178e8331be41622e1d41f2e3e3a2419185c3071a0d6c253866914e247b4abb83212ff608040b095c28cd30e341ca93432ff62a4c18586690d3346ccb8146699366074490f97bc8b873a24253855f064260bca9a455fa3da602491141c38b520fd204fc08d01c2132c0e181410cd2027ca0b80a908b6129c2ea8335283e63141538699039607440fb872d1451144640e8d6b16b90c3e3c9853c813f17540e18141094e1214046977d0cd226cc73080990366137427184e50996193419183f701c2507c20397f10f1a0cd4af78263054e059c47a869906ea0b4c0e58ff903a248bcbde80330b8602fc23a855f013e1d84b81830f26b214446c8409f90e24d9c842809f138d1a6696297fb1e0d19a604681c308ca1374271962f2efa0e0c8d998c28abf594c21641c3915219a40e143538abe13f42138bda838702340e180b90d32070c05c808d06a6624422d4353866a0d4a1b7d713074e213c44a887d15f10d4e19184dd11521e940e1809906a60dd49f084cb07ee13942718407017210f41e78ded094e1214bf98b0f17fa0dbc4928bcf17ea474c1d34925ae260e9c4278895124a21f6a2985151bd50dbe1b783a7109e2254a29887d17ee14345f9487d8a36547c6f7436fa546362a1a9c4cb038602e4177835305720a9c4db8d4c86a70cd4b2141c389ca22a4271808d0f4a1dbc3b884dd0c9a0c8c43e82df05aa11948d981c32f6a0dbc298826303f20c8482c83532ac521f60468465115202344bd87a5072213741fb82a7236621f4bfd865d0a625fca4e3d069300240d243ec8a90f4a1ddc3b784dd09c64ac49f0887d1f8525ee04695ef066a22a43b7877709ca0bbc26e822d0996590c160897b1e0e4aa466b497b8996156c2e1933712f64a12454c5d5115126ee35e8b4c9153132c046866b1152101cbff80c708c926de9a69642915302349a3866b283e137427184e50996038405c822d080e57bcbff8639003e00840fb91112d4248fc43e892b2b3206c243ec323197e5a2cc6141c398fe2e5455c89b7137631240e18c788edb569cae547318a624162396d45108ea037232ccff5089e3e72234d139231e463487088a921950c3e32a851716ad023627184e501c20234187846924b21d143a5834507461a7cc62902905590c3e26e84e508d202341a28e7f04ce101c32c862b0e9e1d244cd82ad04c60384265925d061e0fd400a801f00421cb44fc9651039e636a396c72d094d0c3e1568e7f061e5cfa396c08d1cfe099c203874f0e92266c131846907ea007c0b0872d0f021794190964b16f2186421b472d84ce101c0468e7f0e9e1d244cd83f50042007c1568263265e42847bb835f093a392c9894659811a1884b9684690646038426584e513d61ebc4f0838d072a19642c2840704c60ab492e872d317e503cc6a887d094d1cb60d183a307ea007c0b081f723c65ef40e7887d126d1a561e28b4510be216c46a91c70d2a4234a3490428d2b16f42a585950d2a40da388ce150db25ae2187c64930960e1c7ba835f061d1966046846924b2537c30e972308d202344f58345199255da234c4690d6611a419f808d068227ac1c482df070a1d3c1ba8335094e1374265822d04c60ab4c62973f074a1044b6b80c703ee043422e84472a6d11a626e808d068211a4171833501c21ebc6d2972d2f32188422e8099049634fa234c4dd011a))) (q (ReplayFast.packedGroup 6 0x4de15282ef06820cd41918137318a4db41ba86ea826f0a941a08335064604dc1778375055613740914653a15641ccaf18f7e826f0bbc1918653261a1dccbd0837506461324155862101be28dc5308129055630e409b8b1c967f0aac6248b3e857f009c15f94ec8dcf0d0409484ef094e12dc25d86e699230c8c19a867290932e749948b90824763bca9b96c90c5e048a3b6c3230252194c1a24123a22a17fc3b68122880316dc5c08849080130e66308c7d193a3214a14972e8ce704a41558d1113be5b446c086731872085c62e4c3993be5b4433984f918ba213c745482f995e3c0c10b879b105e30e2624c1290556332ca758b3519460864c2e4123a9b6048c62e476d82461db462e46ebb1de344462482070c5e277c2db8b810d7e1baa4efd57518c11b9e4ef82088ca70dd4094970331de344462482070c5e194c2ff9115071237b437385b7189a045462e46538ca6048c6304a51a45232445284cb3982e318463e8c9d174250a49ab4137995e04dc7818897191532be62f8c592bfe316a64dd751256132467c798251f3609f263dd2e318bd172e2e58dfa8a27479cb65851298f314645844c7589920fba5bcc4a7096e2de2334c5190cd12d9ea508c62968f49acad08c568f6b0ed402a87b49427284c5b38153168d31ce2ca8250989717b4c0244c3898616a433f86d8989304a41558b2d192e3274acf8c5e980f499cb3e8aa08eab1dcc3bd875498074c8c1514bd58556037c530953b17aa41725ffd3252a761c6c3d38754906f37f4ad286850ac620da5fbc99b07e52fd6b12943d07e918060298f4e89ff024c27f86008503024430085f305012f567b0914523b644ba5e5c061080a09a25b8d8472fe52d5ea858f110ac6387a5a6c6a90c320d92538ca712af12ae622c965d10312a5611b8061006129c695c9692946f45bc7c5907f23b646424efd6cf27e126c682b913b1eb2476c89549ad831a62da4bfc91f06d525762c282ab054a171c6b48efc90fb358c9948db68e2336ec9948d668ad3024c21b43ab848e0f7452b83aa89ff13fc21c44c798b22e5c1bb8c4a87571d3c3a48f7505364bea1b2c18d128e5cd20c4c18917b9089e2bf9626840f585cafb4189a6522f120c0cc970b6e32620aad5791852637c95e8c1c827302449be8365200504c677d84c68253139c2728129027202940558135055604c4a06897e826304a409c8099026a092c0758189034a067c27380af099e0aac19d8131139612742538711278504c60948135027203ac04c824b03025ef428482632d9e0f3c19f804d09ca099c19184e121165dc427384e102d20aac06f95fb118a30746158c29185a087c0984139969a04a60aa83a3044e277c0ac833b257604e40948961040e29144ae813b058e09642528a952ab2121c92b843d2af2612217dd1d5157105fe353875a82ab05fc09d82fb040e15a40c693031d964a9499384e109ca133c11382ab02aa392417389ad2e3a0b44c4194450a6246348b591551f0e0fec53042fb867e05fe0bf84e5183d05fe2b483ab094a1284270817f03fa1ddc1d0877f1d8239b4b4985050eae0bec75b417f8756061c2b482ab09ca139c26789b1031a04e40948961044e081c0bf816901be291492b895d137a10f4026887c936309a476795548757081c04c824b09ce138427284cf0ad2063411382ab13624c0c54b92a52d1a26b41528a370756262c5ff83d5198928deb46809904960aac1528e2107562ffc1ea96929363089c1038569099e13942708181183e02641258a450646099c07582a51a1e57a4a9a96932aaa0c8c38d81a713622dc41b6955f279a29c24d8d8a30e360db4aaf93cd0ab62d5a4d4c44b0f7915a627285688ec34af48bb4569840e03ac2b4813b07160e840948139136205a415584e71cf633540bf940d010e10f44ae804d01d60aac06f8761137a21f62ec856f10fa282487c487d97961ef47984761854a09a4a5686b5aaaa307a2b4c9b10d6a28dc0aac4e709c24aec0aa92a5264e133c10382ab10fa15a49818621139657d235ac9b109ce139495d8157028e28dc27092a5264e2a5c11384cf06ea0aaca0689ad054a0eac5ea868b093e0b6c35a86b32d7a0e443d7987b0ec226a43858a472aa92f5615589b109ca139c95d8157040e28dc2708227264e4a9426789ad054a0eaca06930302aa0dd4afa8bd517e729845edd88120fd2f5615595df24d64ca46319537172248d462f4a379362081c1138a9725764a940ab84e509ce0e2c1d082ab054a0eac5ff891f2a16156cbe78a3704d12f4ea04891e93fb00ec73c49f193e2569c4fe49b1840e03ac4d882070112021c04c833f123e01fc0c44bcb8076482c930806a9363061c267833f07160e842708343040e05a42728189071606bc1ba8267054a2f2c1558015015a26c429d8ca92a460fca5e5c38b035e5a9c1ba8099017610f45e596df18592f2eafd87bd2de92efec0383ec976f1acc310972d2d8d21f62c486b310f90bae93d82ea8ec31d844d44bad8caa2e425caca61227926a643893291a3632d46ad8caf1abe2f141ce91f090e335846d48cb717ba36bc4388dba8ec31d849948cb52f8626a2103cea1040e089c5ca813902522a842528568972b34a4103c187040d2da69d58bd728f636725aecf412fd242f256acecf0546612cb6049db9f8a3f2a3dcc57f0f71) (q (ReplayFast.packedGroup 6 0x289c0cf875b090e272cb4841a781d6021c05d9379014a02ac0398375039654440d384e30446307caaa89a11452129a0d3c32302520d144f889448177021c0398263054a02ec0d3833d044603ac23483c08d2b3a0caf444699bfa387c0d1871f16ae0dc21e0c3c11e22068ca3f43c18446069c7db82ab015e1884bf781a5053f159423441a7831a03ac05280ab044604a41a28945144e58fc111962506421b44a0340bb854a021c03980bb067a628c19181cb01d6069c914965f1ee5069e1c68375055602bc549876f2612048a05dc0eb151e0dd405280ab064604a41a2894512421dbc98489f0810f01cc06f829f01760f0436d833d0f46098c15280eb01da021c21e965d014e02b41e98f7911ea06340d38a710062013452843d387a62d720d3c69514e25a4c0d38f108d2b23d4af4869506dd021e07680eb0f460c8c1558ecb26da021c70f8bc913961d52043cecb1276021c5ac871b25722d76a058ee096b306c438c973492773b2cb4680ed01d604a46878b572532059c5388f2f2bd233121e0c0bb031a0a7c039812904c60a9407580ed068a0f049be830b1a1e291449d80ad006258fc0d782c527d2588c2534a51abd20dbcaca8b451e5524ee1e0936d064624ea4f0d08f16ba430249dd63f035e1b9e5da9678878304a41a2818d078225f4257c48706410f0609483452c4a0bcc39480df2d1a23d49b684ef07ee101c1e0900114e10f061b7936720765bf482f436f8dce415205dc29f00e602ec152838b0e360c8c9b6975b0bf204a46f682ab195502ee14f80730252098c15280eb01da0e2c1a2871b2fca589405d874f281659b483b87811436129a05dc129068a58941c5871b26da13bc05d92af08b65fecb3640bbac4a0e2c38d968d0176005c2038a51255e59b205dd5bb01760224bb7429f853e01cc1e0843d0ed90a7e039829f09be055214fc07307820a7c09491a32af20aac310836e853f01cc1918129055624ec2fc8395031a188421e8263054a55e4a0589e1067a25f4b128c2d06421dc43bc930d28722a4c6f684071766129c1e78485095e226c42a83a7053e33a24f0d5e9064604a41a28e9f13c2383a49dc0730782098c49d4b4787ee63a2528cdb52a1524eeabc836e8edb55e41fc43c1872a01ce039893a86a71db463e4073a6da01cc16983c106a6287e057882e93c75cb4a6f89ac86a70d4c49dc93b00e51b9e84e94fb1ea90fe6af498e886a70a9413183c100e60d0419a84dd05a60c8c1a994c32c0a033463a960509920fe4373953a87f3037c4d8435384560b4c11d80eb014e02b49be803106a607dc26483f886a75b3c0b1835328163c1a1a9c1292872278c3b9876f014e57bc2538d4d06a6335a417c223105d0f0603983350682098c1e0893b85a622a61a08c90905f3a840ea43c185a60f0411590168dcf04a415595ad105e564a1e0c6e709ba0b4c45483cf064604a4155953b2b5a31ecac987970b6e0f042648c8e9153101c15586212aaa2f52373c2ab0c420b4c1b744c387e213441fa436f81be415c84f8f59227a57a4af141378e9e1d2430890d6821b06c4514407380e604dc1a08335021a4db4177812908ca129cb4e84c3080e12e2086c2ef026e01cc05380ed01d64db4258838507120d0419a8129094e04241b78d0f021a06c422d84932bce1d3c20898c486df0d0419a84bb09de28dcc624137826e4dec17782a500e604dc37382ef087a0dd41a0832308ba5fec9f0893b318a132c1e7812901be580c4548ded17fa2e6c1b78b9c927704a406f86eb2aaa0ef445446e79d42153c1c8822b1d42583c986876f1936498ca654137866a0d04152826300e602bc05380ed01d60264177837506460aac50f84592ff6129c9f08109026e1ebc37398c50996286c3f3c5a501791b9e191833506820bbc1ba826300e6026407680a7015e0a9450f84592ff6129c9f080eb021204dc05681290dd624ec373413791ea10f498684dd09921e343b9849d0fce157433697a107e60f3c026813714a25fccafd897b8f7a455209bc12901be2c74585865312f604dc9b397e71e6d2c76afd87bd22b1294609488f518d257b486995fb0bc21ccc77f91971662310c63185b726a1287e131807305de02bc1c880ad014e03b407582ab143d24eeaaa893a943f129c22d865d0212369491e849d2c4600c2329cbe11aca36cca2f8dc088ff358c5ef8db128be36fa09bc3c11aba34b450f95c880e7098c1778341066a04dc039847f0ca64db41c28389094e130cb4e91b316b1194e177838507123b2cb4683f726da04a406f84a70996130c0b3969d1a1e2f6c086865316e211145ac476d82525be223fc07305de0a949b68341066a1db2039c137054a0bbc1a0833508fe2944155937b163a1ebc31091b30b160e4475083f706ea0c8c25384c300e619742988b4717b52c76750960f04564c34268876f24564ac42ad98ac80e70e44bfd93e1250201ca528c2ef09ba0aac3d780ed01d60fdc3108129094e132c261810914a228dca888a4527c214c4bb68b70946f017c0b3497ba14e41b4a7d8f6e88ff04dc177812908fe012c3758ea12c1e08ac4bd8c07096e302223fc2ef026e0a9419a812908fe1bae1a08f4688ff03b4075930d0ee61bac23f97fb146e56ec0e5801527c248ec2ad92fe946f03b407581291a1e07dc25f8f808dd73714add801518e9) (ReplayFast.packedGroup 6 0x49f4c2f80e700a616542f0803500f201a42de88c323821ec411993ff02a21fea5d7cb890c922e5a5cac78101d20c8c5d64b71941e2e425aed7692ea52d662728b9296af17a4c0e4b3fa4a6048a59ec36f1e56417c81791c300a661aa1b7d367225216041b74b37acc20c6c33e856c963b17b4c2a4a9da7f6635a547c567005210ea538c931261e4c82534d49b09420bb252ec581232d29462c0858322011fa63f4818c833306341ba819905fd1b3ea9e97cf0b0a5d9c36797a893ff41343de90fa832b47040ca49e18656318a4dac6b3125511168ac914f088a45524d8c44b308926861168a52929b1dccab8493ba8e623ca487c5851b9e5d9a3aec78b061a2972341c039289104de487835f26261d3c3a487510bd6522c11c84a7026e18f4341893b2d0a009c4cd875c826f243c3a884a71cb62534487835f26261d3c3a485eb291608e409b8f75237224ec48e8ddd004e1d763ae9408929b396c324965f08b924ee34190d70939243e2f58a6929bd20de25f8a3680b352b402c82608eab12dca19467383de141a322c645129914e60348d80895f1e9c30c929a88d3102c62143c189920fb20d3d29108c5048e1338123034e0634969807300360d0419e8123095e069c1528469025253f4a0489f9087a0aac06f972d1b4a55e413095a50ed23a844bf86950781069e03984af0246006c19e83410a721d240d380af2a7e0724aa380cb0ea9069e039801b0682048c257833d0a720a943a7874926da0dd4191812913f20e2c27184cd17ee1da4750867323625a1caaa81a68ed304a4c144539855636941ca838d2b4a02bca9f82a52a8e117406597492ff641da257c123095e1192285cb3719f233f4b6294c719e912be091801b068201cc0948049015e12ba091c01b067a0d0403982ab02461da42858ea104ce4f0c4e58e152b4a4a64a26812901be27e426684e307e6555466889b08a1701cc00d81230ed206342fc833d068204a415580490a72088c05281c7054a188470a83650b9e03ac687810102be28dc27195550a151da619e8341064604a4155982d2c1e3a8415293c313961d3cad2930d0ce6088cbd88a3301de5abc6a78f752e8a099c2039555271d19cea7e8bd28a1704a41558ca487ab04a41558b3f1672332c2858b3c8247099c3b4875b0ce60a943b4801b067a0d0403983d5044603bc0658ea106460aac38286f7189648fc487927106d620dcac495cd0245243e701980c906f49c41b5869518c90f560398673038e029411182a50ed2006c19e834101d620dc1ea8695105b138c60f47698ce601cc1ba81d323661da49bc95368ed30a941ba801b06460aac382930d024519ce00d834109c6271c3ad82ab2af257a45ca453982520d048b944af9cce0512081c06d239a30ea00dc2670642006c0c692d3003604a43398073054a098c08184af0bf20c84a7e94091d4204a4a7e834505e610f419182ab01be1da46f685392af24a54487453991ea14e44ff47699d425814986876f0eab128449b453993c2395443a8d76803704a4339834500e6098c08184af06420aac00d953f2c1e4b4ca0d823b247a2fd49b684072ba1006e0948673068a01cc1528263020612bc19094fd072a0e2ca04936d0c221d2430c874f0a72051400d91b92ce625a4b868a712fb119ce039893b020712bc190843d00e60c8c09480df0092029c057845911ea098c15280eb01da502c08189b505be0b540c692cb009a294434c875509ba19ca3aad53b153a4c9234cd5fb0f7a128441644af8642119419080af014e01cc02483230252098c07580ed020626d416f818d2596013433980af087a037c26e88f514a22ffc86995fb0f062c72190c2670eaa01cc09482ab1342583c7508263054a0d141908621139612bc11197b114664de407780cb28124ea4a71962517ea5342257c75505560c844e58621134204a41a28073054a098c750960f29fa502434c929529c612ba34cc2a5025253f4a0482ab0c424db470a83451d421d3c3b486270d32111c05e97df14e3101cb18469982520a94155862126da37b42fc832305562d6a190c75500e63a84b078699044628cc07780cb064224860c698d486431d5434c822301de032c750960f14662684094834500e6098c49092af064208ecc6a4921ac1e098c0948345044603bc065838d23c62484c6a469980e61d544d0826302520d1434c82f30eb655e4af489fe8d3304a4a77936d0d3128a613e82790be65642508c62f2d0526860398755127704bc16f818d02862584a618c908eab268449d818d00e601240949173134a029409487551a1d27c66ab84c7307e2a424d0c93b115201cc4d28335045603ac6878101028204a4b4684c902cd24ee039812903a60b7c8b9482f9e96438c1ff90d880e7099c0394769871661f448f4755928a0d12368ccc719fe3404b1e8ca68abf1da4843446982524db46f6832305561d6c2fc8caa834f33e45d78cdf2d6a33da043c61f0bd2607a039c073010e4db40aac3232a5102ee2af84a6810f02ec0398087034e05521e0c8f506de29445a2902f00a63caa0aac82f02a9069e05d8073010e0a9426e882f2af20c8ca6180cd2c0a20bc15580df1362450c50840bb810e01cc9bd8394810f01cc09480870176098c0d383c1068a1e8c96097ef033e5974b5943c1831a03ac05280ab015e088c15589451a1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f4c54493f8f4a19aa2e2c18d0f46171c2e785c492670394c2f835a92633a44923419f83f6067c4de419d9836308c6138aaf183a0e6c29480c3033a3842368c6d119e124862be949291c7398416748c38e36578244ed52503b9223e576806916e5220625e950c90db0ab4434c25705451b0eaa186c290a30954156484992da0d1241cc2ad0fff0a6413444918ea6124438b87e18e2a2652361d35b03ad12a60ed81a11241124675c875288df1e043c4965d2d72253220bc4df25e110566338c55156e4c046364413807e528c907419198ce315455b885118d903f62c0949d0481004e58d82190f3214cc36d89a3133e12a435e814f107230acb1b95c12b365e0cb789373299a531445585930ae619bc1fe8055006e03dc440889d08de1f0c3f088e300da47d4b31851b01fa38d43ff886d10d2004c44781910922105c99c40fd890a148c4cf862d27e6518c2048c1b0d86309c20a841301f911be07b80370b261ecc4458629117238d42488413018a11ba41cc2ab155e2c6c5ae8c1c904730b458d8c2b183e30340738aae8a5714ac1de90588ff73c9c7a147dd835e41dc8d082088b97172c6e647db92fe41dc5564793827a25ac72246df8eee1dfc3ab44eb827a012a1d6c1fb0346300a0a8c26702a10cde3d285870e8a183432f8dc730a504560ef944527ed01be0378b0509c204545ce430f912e22fa0a8c26501c504560378b0502522a8c10e815117461e4c18788b710aa04545c68b9112660c9c2738ba0822b2e440378b0502522a8c10e815117460c3c45b88551156495408a8b9f0a662e2c19d8337054e2e240608839171e0a2e54697eb04d6091c145433786ea21220a8c33702a22e8219bc06f160a04545cf8b910caa0c8c299884906ea0c9c5c58b8d066e1ac4acb43378f4a25cc0378b0502b20cdcc59855b0d66171219bc60d0c2662ca08ac11502a22e840378b0502522a8c10e96071162236c455864d0a6625cc5c897d310920c8c193837517162e3419b8159075a24c4bab865717121a2c2fc907517561dc436a85c4875b2e3c5c88327171a0c8c1cc92550f3a148c0378b0502522a8c2d886df081e2e24317927d06a222ea08ac3ad171a01bc582812915460874b0388b710aa1e742758b990dae0452275cba302a22e840378b0502522a8c10e9607115e23bc29984eb172624fc2db88490e6a1cdc3c344eb80de1394582433780de2c1419b8129154625d44b887db2fd6094c5c443ad82a22e840378b0502522a8c10e9607115e23bc1d68b9909d60c9c5c844eb80de2c144968b58875b01bc2678b04822b01bc582812915462e4408a973882a301bc0a84115972201bc582812915462e8cabc883922d22e3a037cb8b022a2e740378ba30f260eb45cf95bf116e21545c883d7064604545ce806f17461e4cadf88b710aa05a44b98b91109213ac88c837506f22e843668b8f0f9f5faca58872304b61dbc355d2cf0d55196e3c9865b13550eb608a8b9d175a2e2c08a8b9d00de2e8c3c982190a7a22dc42a83230f9e2e843d482ab154601bc5d18115173a08640b48b91075a44623e7cb910656045432a8b9c8d8f22c40f4931880df2e4408a8b9d00de195231fc67101ea3d12037c16900de25cc1959119174218fc8c1465b83d2500a31fcb8b0e2a1c5c4ca918489d72e4408a9753173913a60f993c4875b1e540378a3512e60eb441c8375171e5fac967872304b61aaa1edc2170d7a0cac71541f58e1219ac36386c91245045626e8b93022a137c5d0411589922e647818b9081cf030431785be81430854034879b06565d8c995406f81ce2e4c1ed8ba100de2e7c155863d15462e5c08a8b05014201a410a92450fb22254b0984c9173104560378b9f0c7e2e2431e8b9705562a8c0738b930c4e1e0408a8b9d09aa2e64c43914711122e344148911048e3b2208ac06f173e18fc5c4863d172e0aac55183db1742039c5c986270f021e64a1b94e9115e22ac477925511022444465824707fa2e4476481f480df0f6c5d080e71726189c5c088df1166045455184e9160a01bcaff8b9909aa5d745ce44e9822a2a8c1ed8ba10c4e039c5c98b8111be1f7403482150b7e49140608bae822b0f6c5d080e7172616dc3138129160a2e4410b832b02290f6e1ed84df17390f6e29980a102a3139c58240e782a2039c2758b9c81cf1fec0734151960a137405040e7974213b45d08b0509d202865ce80e707b62e7c0a880a115450f6e5ce80e717420aac31e84e30cb5039e5b88b9c80df2e5c3248b8901822c140738b9d00de0a163e7985e81cf19245c4863d173e189c3c084eb09aa2e4c5cc8b810b6e208c46c824711de24b4191934f171a0a145c8406f960a2e5c3248b89018218f45cf86270f0208746268b9309b22e64b158959115e22ac45885b3112a49548dd891101ce091c029803500de3b243e18b8d0f660f6c31947fb89ca2dc458247cfa37622c4b15465b95462e5c5c9806929d21e743cc8793173e2e845d186a7172905461558b9f043205a43ce85330ef6189c3c0960729ba22c42fc88db0cb616c45b88ba11722212432a8375064644645c58ee529622f0c5d140a184321e74313897512e25d74a6e88ab116222dc92a88812376236c32d857102a22e243248b9729d24fccaa293b900ce112403d8c3b0f9e02820a8c5710432148c1cf80c11222) (q (ReplayFast.packedGroup 6 0x59fc134960f26f6126c989957b094e178c8f687810639126e3a4874f04d2169c15282ab2ff659fc20380bd1eea0c4c4d5891e8933043459f43c789e62242086c509013204341e382df049601ca1e3c10d0a12026409194870495043626580870a121d3c08683a1070a09a411b874902520aac07580ed12e25424152967f094e492c3ee8a1b093a47b43c089cb28da0c72086c08704d2132c0438407048e0f7411b82ab0a1204344e58e152ec2138c3a7874900c24b241e3978d23be11cc2538f75308613f424c83132baa0bb448f43c7a59203442f191d9234a03b405280ab03963baa086c5090e9e1d2404386110c32029c0568459080e132c08682370b4e563cb0a94ac821b021c20384cb015e116405680a70c32184427185090e9e13743a4837501322d84b55810d01be0f747608be90ec23aacbf48e1a821b266c07680eb015e02b4053856d2d565b641e384a709360432284c1990dbe021c271965d0a2619fc26582a528160634b0097a10bc65e3c1f197df11ce142402496892df514261788509185a5a4c1ea46819eb643aa33fc51301d62ae4334c4cb2af5144e0cc808704d10f56876913b0dc644fa1e3c0eb01da04042038129146e343c52281b109423972190c0eb01da255c20389a503ed066636f8122810f16142fc812903321dcc3bb87a30e9e1e9c0c680870c220c8422e8ea12c1e048c13282a5309e5fec94a83c71bfe0634750929525a60fdc1ea969330c10f560898129031a4b4c6f682ab01be0fdc0a1812f167a302c4f843c785d60dbe26580128643021c0cc874f031a4b4c3d387a30eee1dc41fb80a7015a03ac07684050642063409480df0246099415296d528122d4482583c703f25b3c574836e878f037c94a836f95220dba190c321010e116405680a703321d3c0c692d30c221e8c3bb878d0b0a16c409482ab0b92349409196d9058e2e1c26586c5078e2f446c98d8716be143ca6743c7a45a53ac42794b50e590c860cc8773010e11642f180ad014e1e9c094874f031a4b4c6f6843d0bf260fc13282a5281210141e381f9252a0c821e3c18d2d9e2ba4190c4c73091021e20285f903321dc43b787770f461d3c3d382ab139648c42c28e5b031a021c1e38321099616141558e5b2462272c70a85f904ca03ac07682a50a260f544d692b9134a0bc405d43d5831a19a405280ab280e1e4cb6a83d48cd304a41558ded13e238dcc24451382520aacb8785070cba37b44f881f9134a38dc18f82f116710f1e1908ea12c1e09941528507252a0c7c72283d48333161415584dd04ca06644e593112462159c2f38acd078e175c9298a5706423a842838129088e583c2658b95063247b42899375094d144e27a9702878f175c13382ab03320f1c4e585852622159c0438acd246213742fc8be9074616c409483f70a260e245998ea28a270f741d183a506ea04a415580df1bda3b9c2158aa91c363ab4b668e628857144c3348ba92d5a2f321e3c26503321ca42c282ab0bae0c849888567159a48c41fb8405085619fc9b38fe920963cc4839907b02e20f1a33fd06522b643e48a4900d29563d9a215c12909421fb4215906522b63d9c4c3915288574d9c8258197a06640fc8388f31210239ac0cb419984ca13741fb8611033210ac969867f014e116420284e30d021ed438a8d248f6b5b4c2c2812905561d5c518856d02465b643da8971054a5c1c85047b58eae0dd404c80df09624284965804d0ec2412c528936724223d423b0c12905562d445c38b070f3a49445a78d451b120c945be468181321e140fe877f291601fc3ab891f1a4a099c53486888cff138c202925308ba3a8421582650332184421e85850e52037c1fb85c9054a349459f89472ff619b491c87570ec21e0433f86812f425f6403a91710f6a24d49b3885910be20ac46a87d120a6439c841978905ea40da3e8c57f0d2d1ed63e89067206240f47969061046203fc01a87b48fa300fc3e890b9212242d486290c905ea52f23b0c1290556037cb4e8b1d1666119c3b08919208e42647a896cd2201246649a88590f661ef481694d320911d867878fb11f4e4f9c7dd442b84ca06641558239047615ac17f818d05061d242158ea108ba494c1b98b952d3a2c74bd8838a885706343a48265033210f422c82ff050615ac15583f7080a2e54b6996dd08561e2a0ccc4dd0b6217e409482ab172e06341ba8b9903f20804b0795470132116498984e31bda26040cc8a8712321d824c0c18d06ea290451e8a3f2a3e26025ccc23b04ce0c625cbc6110b0a51b4c2783a302452e5626584e32739021e155808687ab04a459983d4972708341088b2097230e741cc8c32802730b4614801318492ba657492949043443c4108fbe84eb2d6413a82b90f021decb364b8f8ada255413b4b8d9f1e080a5c5ca4501120c2c9384b898b122d741df47f79ace357c3fb8bc497033b3ca08805896e732c47894b7196ba1d5c3114b5d8bce3cfa5acc027002e09d4540492f925e3b3a582c5871d092bb639b8692954706f40024a0d8b0249e244cc5892e46599c37e9258896710f454144ad830a12b203bc89903da01dc25949bd8aee52ec1fe8a0c8d0715dc1fe80550d0526ae13182ec92eb1da4b3449738d9a484a4b8c1d30ed25672256c12931550f1e21f8037095a0f1a0c1d1cd1cbd05f69aa81d30306) (ReplayFast.packedGroup 6 0x2e49ec808b08b6012403f84ad23ba3c14252829f0c0216144f59723244d0a7e04f93d9053e132c05c819d094206b405c843d0a120ef44548bfd2bf616dc3de9156853f067404f80b927b201fc25684a1035a129427780b927b2022c22d83f7011a10f4c3c97f314ea2ff437198b50f7a41f20cec09f01724f64045845b00fe12840d68085018e138c26f84cd19520fbc0ce86012aaa0ef4284419d813e031c9ec808b099a02142718ca900fe12b426f80492a3a051478283390172116c0708611123a1e8cb90819d10264bec12989a0833b038404f80b927b2022c22d891d00fe12b426f84cd009254740a280851e0a031c19c97210c3212940ce87ed0eed067627180e10ba5027e25284a101c201fc02481c703a6073409a819d01525a24c6a8a7b053e027c3ad965d090e184430b8619080613cc27788dd0fc20e3a04fc29f00fe07340e380e1033a02a4c6a8a7b00925a2409a8141094a128416480e3013e11ec22d88490f521c1c92f834f0cd511ee25282c900fe07340e380e1033a02a4c6a8a7b01c6027c14f80492d1204d40a084a125ee183c30a8f9909e613bc383847a89e7057c098447baaaa1294071809f0646044c266850a85930a7c03f80e1033a02a4024968903a604d40a084a509420b2497b8f9908061804aaa96c50a11100e27189ea859301fc0e681c701c2067405498d514f60124b4481d3274e1294250845b0806101c1648e9319ca0d3e3bd956b2ac10b2603f81cd038e038405498d514f605040e98049069e302c68f81612cbe0b242e896ec8807067422d807f039a071c07080a931aa29ec024968903a64e9c0a084a5094211ec279941130de1e24bfd877b144650740b084032dda173c2c544f3899a03843da914d0a0a1de47d084f28f6b55845d2860b0d6911ee0ce829f00fe03840548049026a0504277815f14462644411429f80fe07340e380e1033a02a4c6a8a7b00925a240e993a70942137c26e930926f24e043b787732ad661bc14f97cf0c0255a214fc7b504d1067614f819d26f24e04310419d809202dc04580e1094226cc0d4807f149a051cac581d3094a026423d965d2f1e4ea40a0819c88f70a7c02480b70116038425089b3035201fc52682012b1605040e986212f4a224423d82c90aca334cc609138912324d403f8a4d053e188471695c7026a050425295d10d9a1ea4ba195d325b2223eaaa83232ee10a7e02480b70116038425089b3035201fc526958b028207340e984a50eb6223c9c0829f05922e2c18880e2911f12940e98049016e022c03f8a4d0402562c0e681350282223c26f854111221dcca7c488f894a074c3ad8049016e04d449a808b01c212844d981a9028215948c68f8722aa26c4ad5888f14c124d64d981cd00fe04d40e384e309ba012405b808b01c212840d4958b0282074c25289350eb622441918b8b06d63a0c71b8d04926b26cc03f8135149a080426584e3009202dc04581d3094a02344f597a50cca246620380e30b5a0fd2454cbfb2e2122463ad939f199a1b7c63f4849aba20d123dac13502820384c0888488f27146cc0c478981c201fc0f98201010a0364c6a98a886730ce44d04777b0ea26822e9c5d30e06171c94d86008e5b19c43e887352f4d10ae1ff8f8487bb5bb4bc741fd82c20c6203fc07f0d8a1ddc9868e7e80ff1b1473f86c5013201fc1ee82470efe1e240fe83a502521e4c2fc87b506ea074cbc6872d1bda178c28382df04d216c43ee842b1dcd1f7673687bd1d811ed62528ec11cda1dfc3bb8757139a4f0a3c9c4a50efe1ddc3a98099094a01fc0fe948f0efe489c1d08eb31d0622a417446c587ba091c362826701c51b1636289f507b91b1615586c505561e4c7608e6d028238bc3de47938eee0aac252877f030e4d543ab82ab0742023434a915f1d651d860a88e7e8e5b523c0fe81d3123d0ec636d83b08dbf444c87a90ef0e6643ca362d41f1cfd19fe3c8879f06fd056e12d815a824306f4022812124fe482a19bc589066e3b12300c5852e5a06642ec45cb8f121dcc3c0865f263d13ce60f8c23155e306461597291849126eaa1932303a911ee0d182c906d50a8623d82a108f90d4e149826883331c0c37a931e810f126c0868087033213cc750931306a5021e0cc849b010e132c2e5960104d1172e0868ea12cba063406897a110320f8c17883530a2710bc9654353810e0d4c13444f38996126c0868129278e3a842e584a129fa45d224dc75b0c32043422e8087021a063415585e90c3e4b4c75084cb080e144c27992c900c2129c21282631ca24b2c94a96930eb6021c13484cb09361c6428284a105e2172e15280ba89e7592c2d6840689371d6c265808709c6063409483f706a6184430c84072af60a94a56933f273e618224cc601212d0d4e05e86df02460aac70a810d289a132c04384e3090e1ca40948353252a4a648f684a7054a394400f94fd2d1e09821a9c123289a13741fb83530b960fdc1ea8de72fba62d21a9c1230252004c17491ed1af613f205ec10d054a494c24c808716c2138c3a784dd0e920aac1fb84cb04d2169cb3f849b0942101cabd91e124565ec410584f3017a3dd4927835322c2142422698b50b9514268c58f8720f627dc8aa44fda0d245749b0916289e717e409482ab08ba111c2f1862709621ff45ad449b810e12640869253054a))) (q (ReplayFast.packedGroup 6 0x522c9bc8223053e17ac11c9423015e5d8404480ab26221c6c4e78a2702be5cd419084ee895b0a9423fd40b311a188214fd5270b1217ac11c8e5b25a2522ca6f87450e9611fc7c8899b2d7a0a9413e93e3053d11fea458dc70cfa0a5c95f447b8bca192a22bc22113a110761c68694882b00e40218f20882714e4c334411843a4d944994403806602cc78d43dd864a00ba1d1c3a320fa15d483243a38aee160c8ab43a187421e7c3ca8dd8874335b43c88d70871f15742a893c50d6d0d3e2c4861c83570ffc2ba81aa859318844e58e611c7202e2140d239085901ee224807b25d210742ef84490826145499a41c1a99221e20d5d59500121f520c3c1870a3a145c5ee418797c636ea08ad5792bd103a686e91672b024042038c2c900e2184c30687a50c2e199415580e101d21984140833903820dd43a4838b23720e8451690d713120d1427081870ada610caaa8114830f061c8504115874215744cd8115088e19745b44115ae621f6c0d581152fbd0706309860d0f4a185c15581c1069e56d47e3932519e20e8438d8447071e529c4cd9730869f5554af485a9145a5a4a19cc32326f254a2140c07105020e24b1742818cca01c416480e90d660d3c47a8341066a19843d28729050213241ee95fb2aaa434c24782410822529440482d5094223544d390de85030aac30b807105920ce41d182ab0cca185c03882c901d21acc1a78341066a0cfc33082a70c2618343d2872901c257ecaaa90d309de3d8c24786eb294a3bec86b84b7258e0b7c27f828108050ce615586650c2e01c416480e90d660d3c1a08335067e098c33082a70c2618343d2872901c20f74afd955521a613bc7b1848f0dd6529486b8339096e4b1c16f967b0e325c949ed8403a26e111c34c43dd8c2e0aac1d1d5b522c10d3e76084570fb90ce615580e10c8903a616487a50c1a184c07483a30cc20a9c0388339069e105451683dd0e92100a20ac7a507461984153877907bb038c02cc5a700b10d3e16486650f4a183430980e9069e0e8c0388339055603841ee87790f0a3bec51c955487bb185c3308a2d07ba107c7ba84038e8a4e4450443dd9d82115cbe543a38cc20e8a1a7c07105920ce4306861301d219841a783a3a732038a074c2ab01c2262435380e8871f184c30682ab01c20e8c8de90192a9e3f1a1a7cb6d131604ec35982ed05e2129c1c2949886731994af98dd30c2e3192164c2ab011a038c33082a70556023433293992cfd06b6272801280e3185c15580b9035a1b1403841ad8cc206b426582ab010a185c73086130c1a1e9407090a1011a15b419c849d094e1d1416443398f4a1c64164c5a701c506b6155861701724de4309860d0f4a199407081ad0ada0b2419c83891eea072c3a488810b560e3a19cc2c905561e9430b80b9035a02149bc89b31cc2184c306866501c207640d282a706720d3cbed8745312e1acc69a838f911e09a21a7c1d9034646a476680e10ada4de425394070eaa133c123825b2c863ce456743398d4e5aca164c2ab010a185c05c8e610f4a074416486a725825aca164c2ab0c2e02e411081d103e6038430686130f4a06b42b6808526f2199427786d321ae28b43a294af094e3d5c7998aeb1e7226ac1e69770853f12ac044845c840b01bc5848c79249107960fd81f303ad070615580e130da185c5b841ad810a42820cecfbf03763ff20bed1fd1dea45e20a2c1dd00dd027e767984b2e762b52042c4a101c201fc02480990226027c78291dd2a3a4f6405c80c7095a051404581ad08b617e40ce985b0c2e183c30a81c1010a137c26484dd0f5a0fbc2a0820b03e205f407182050fda0e448be902b0b4655543298b0b14262db40f242059c4262cc5b6986082fb02140ce87ad0a82082c04f93d900fe12b426e80c730b613241f784df038202e4045845b0c2e17e4024951d028a12840d6809902260c8c0be8e21066a284c3298b0b03cb05e43fb87eb109e58ca042c1c1013e02e49ec808b08b6067430b985b0092547403f84ad028a12840d6843d010a477478281e5040a05f416a836b053e3884295429f845a3712102c6150c1e185c07080e32eea1994252955527160ef4ae88b6d0409079604f80b927b2022c22d819d30b6031c14f41c1813e02e49ec808b08b6067430b985b009201fc25684a1035a10f404280c71e0a07040f2829f899602342ea891883cb54ec11695631b8a2e6c4bd93048383132426e83ef2a761994aaa419d813e02e49ec808b08b6012404291dd094a03840e0861903ca0dd4b2e819d10da41aa0cec09f27b201fc25684a50172022c22d81e506ea100c0e080e109420ce40248f0523ba54740a28b15033a17e46f68c51098e2a4499285351aad079607084a1094a027c9ec80b900fe12b4045845b03820ce40248f05033a02140638099053e0b2426581e4867318640428ab90fda0f720f2c22d082a37140f242c9813e02e49ec808b08b6070430c8611033a0214024807f095a031c78284a509420384277808d13d61fb43a7874907ba2684927984123721a244aa92fa853f116c26484dd19520fbc20a81e5aaaa4bc471041c1833a027c05c93d90116116c2fc84a1035a021403f84ad018e0264089972d053e132426e8ca909861804aaa953b0ca62c2c23f8aa50fee4cb41958853005e1fd40f2814f03822f6214fc19d013e) (q (ReplayFast.packedGroup 6 0xcde3a8818d066d29b607082ad12aa53e2534c29b0559296e256806e90d321a43ad486b90d65af252cc647055921a6c49875286ab064c1aa46478c8e21a252bc66509be266a529c2ad066a6392108cc611642317c2058c32841f01bc108820f15691fbe0b681710fdd1cf67da844f216101fe03f873c8da701fc369457980fe15e2528c07f3061066603f81988c0301fc300433780fe0cda2e9c07f0ba5080e03f8202910301fc4404a4d80fe2a72039c07f00e51da603f8768921f01fc487475d80fe1d72524c07f17ed291e03f97e492bb01fc4ae413980fe04e2522c07f30f9290603f8d42947f01fc7f14a3d80fe448208dc07f023528ee03f92fa947301fcc4e4a3780fe5aca519c07f1a7528c603f983c8b5701fc2d54a2f80fe610a516c07f301d28ae03f937c944b01fc94b453580fe14d2511c07f15f1288603f97bc8bdb01fc2f64a1b80fe5d1a50bc07f2eed285603f97ac93f701fc7ba49f580fe435a4eac07f1b89274603f9510939f01fc90349bf80fe42824d8c07f1f010ee603f83b8934301fc73d499b80fe4bc24c8c07f2035263e03f91d68dfb01fc37e498b80fe3daa4c3c07f14f525ee03f8d0e92eb01fc52d497180fe285a4abc07f142907de03f81f6929301fc4cd441f80fe107a1dfc07f077d24d603f8a58924f01fc52b491980fe294a305c07f0c15244e03f8a48920b01fc523490380fe291247ec07f147523de03f954a91bb01fc51948d780fe28c2469c07f145d226603f8a2a821301fc084489180fe2522447c07f1441040603f81008f1701fc3c5420980fe08221eeca131b42356469583dd16c921ee6339719182121e659785b71659069eaa181a690db08549bb484d82520ab2424c21727610e5e0378c5316cd015e4fd839700ad210e06a98d490831de4872455f989a16dc2af483f80fe2e2496c44f7aade50c427b48239ade2b648f28d1c90271a84358856c85870064161936e8fef01fc44c46f9af9a595a1c0c04307011bbe00d80b8803b01fc2c286f90dde171c52b801d252d1fd61fb89be888b11143f6c9b1230210fc8c642a1a8225fec15047e19c6a235a3eeca2d27951f6e0be94ac8fab17ac0c68e510b5a244c048856d225a336a091c07f02451f3e3568cac8f73063436687ce8f6b012423247b183f251523d6c215260e4ff23cac96707a11dfe1ff91908eef23a440488d50dc61ccc34947618dc6408a397c66f28d6485a395d3cf28591c4e20995f68c6f32545a58b7688ff11fc5528a988bbb15d49ea407f80fe3bb47128ec113ee39b2125c583008e09044058861233901fe03f92530ec101fe04c807f049515e62c48639077d0d5e3cf95a2825700b4010812b13a10a263718c3a846b21ec426420d87fe0832090c44b024103162bc8671006e1ddc53795b70e5e1cac42c80c510b508360228776818b23ac501820d105656040c9957f0ce203d411a8045076603141ab85e111720a243bf858f0e250a26027807d0f61031635f839d029a03d411a804507662104421883f106a23bc0f688d3255a57c4062858f0c9e177414486368f13064ca2d890511fa240cbe3804f03d91e1633892728eff5fb447b95f08efb1cd42bc877c8eef1ee401243fd8ce21dda081c3fd00aa040a3bbc69725aa2d0a20ac4151fd200dc798473d814a071c4a28d0e8e0f18bc14846eb969a5caa373c6db0d251b4e2b6894714ae1d62362c2db08d51a66a3b800b11891a5609482ab284d194e39e8f7a805300a45c7407b8afa01ea325c5752dc1191603f8a4c8a57008c295451180fe255a1adc35b0a661442321c77f2689175600d958a84ef190c13b401b8556006a059c0490166073403f8a6c8b9b01fc4ba421f843e14cc6f681292c890ee627383b88b571e04bfe43a5874a3f3a2d3c1cd1ead04ce09983948a7315ec51245358446263a295c0152c1914760c698e68a170ca49b144f38c7a173433544c78556006c8ea92b90c3910ce21c9387086513062e889d4882f006c2f582390c32105c3a284c10f4e301415644c18756186400d85eb04720ab414b8293082e1accbed834504d1105ea20841688ff08341078211153d105e26f87a70756137420b8619003617ac11c847f20320ab40678757070a0d141a9447f80361e9c1d584dd082e0ab4a4582970f15105e30c85eb04721de43bd871b128e09ec94894ed23b2007c26483ef052616ba1d5c4dd2916105c3d3948b0bd608e4493890f14620c8638d80ce857f009c15f8b1729d9006e152801a853f5924a6e8b40819f5d84b82401b88fe5fec2f5940b019e006c260832127060a7c38d97350bd609f400f948b0755006e067829f0bd609f400f97fb2916502c19084c31c2a098400d826889875feca05845c895b3e7c7fd8fc103723ffa1d5c71b0e9e34d413440cfa6da0a7c25685eb04fa024409484c112e6033c24386d7026f02f427740cf853e502c9c185eb04fa0244b0880cf025253f426084ad12e609a412d97fb262604dc30c84470ffa1b9a09bc5eb047215b416292990e9e04dc1d544c1853e522c09144ada8165fec2f5832188ba4c42067c223095a033ca059383070e4a4a067c4c1019e04a4256948b26f2088c14f85eb06421d249ad820902ca02f427782972305130625680cf0252522c11185eb06424d6c1c3820929da2e3426082971ee90c860678129095a) (ReplayFast.packedGroup 6 0x12c22b83950722254417692d706ba3df20d4c2ab0bd2574c203808d01c651c40bc80b923be385c0e88e612f2a072c23a820900ba605420f41798b125ee20a3ca9b0652053410c8ab5028e2b1c0d4825d0fd607d40bc806f037a567a12ecab5109e5d4a0fac329029a1fac41a88ef02f22abc089838909ed06a6194814d2b424bb429b8375115e044c41a88ef09ee2aba0a3c3292c3601bc5578141028e2afc28695a125da0dd4457883511de13da0a3c3292c3601bc0d281a90a0a55b40a38485157a452c97641a98e4a2acc1bc959e828f586c03781a50a0a55b42428abd2a6650d439b88a11135045615580e100b6199408a869b0e8a15e208ac1f500b616243d486f1124e188c2928923054e149c2ec85ad2cfe555408a938109ce1ab4a379770822b045415587a900b616240fa80e10de2249c31184590a4a18e44918579054e502c29385d904ba5474782849f035222f43568bc912fd045615587a90bf2016c2c481f50de2249c31184590a4a248c153940b0a4e17642d6967f3056555400c804901625aa4a9d81470c7e19743af811505ce139ca3784df2ee118fe26f805b0b121ea437889270c46149449181f5055603842bc88bd0bf2116415385270bb259fc2d6982b2aaa0974058953b028e01241de863f09ce08b231fc0992e7a24d45858363201643ba0a3c68b028e07e40f89385093e140c43883bd043e1d0c95e8d668bb307d41344527ad32248a292c05b0de2107633d841e83eb1c0402d411594420e4202dc6610cca1ea415580e1054e502c08a805b1132107422c860f03ea18544918341067a194c4c48b790b5d107644c80b91cc210741a0833d179110763848eb90d9a5d341664115854e1ea41558263251a07d44d9405b854e502c33286610f520aac29287791d720c8c0468341022a149c31f89b30c2e18549c097712aaa107402d98710346176231fc527022a19942928eb906820aac04683230c7e55548a195288c7f4e04bb845d9855603841c681d113aa623a293c6650a4a3ae41a082ab017210f430b83950ed9045633285251d720d04155808d064619842ec85270172116430b8819022a07cc9c28e0e8bb3005406c92f71031149e33285251d720d04155808d064619843d480e10a4e4c24058922101e206cc15580852ee223d4294d5fb1c9e5c02293c5250a4e01c4716452785561984bc780b7009239843328eb906820234153940b0f5203845ae86130a4e41dc51b4527883a307a292c665083e1bdc13443d98b0e23f42b641e398e22b1c0348b308107078c1ec84050106148e2c385a10dfe12360a885d8891705c4a9741e39dde020c73781e31ca623a4401888b091a122a290c3ff0aea05c40de89e487b30f6476844938a421d44249818d12cd1486bea88fb0381124e19b8745111d07064b385872ece07042b643d98106122c76183d9091a124a1ecc88d10ce0f64713451f8b121d2c30889490ad9124e0f18e528917127c7714419aa32159c00e97ce83d706942a741e3894a020a0e0c5e7111d020e77c80831de63ba4761844b2f22229c42f81ea8107078c0418ef91c7a3b6c761857f0381078e0418ef91c7a3b0c0f18eef1dd201049ca8863101a090c73741e38bd25f143948ee90a4a148c9ca844d1149070622194bf083103962bf80250f6e49ba041cef90a5203940f181c1021a020c22c923123be149c2918ec326da3bbc73780471c4e0ffc2458dad09263b8a041cedb1d8614a4743808310ee229c07281e30e523ba42928523087e147a0f1c621087a11647438edb0a423b0a0e0c0e50a5202642fc85250a460704761863f0e52078c05c843d1d0e3ba476d80831146147a31fc621087a3a1c76d85218106219442c81eb950639ba0f1c76b0a4a078c0f587650a464de4b878df925122bea0e0c0e50a523be42f48e172f2a4bdc22c92310c3e00640198621139602e42b7872903664de4156984b04a6098c4a595f50382393431f8e8e83833be429081c11cb25d3c74c45219df2148c70e8e131c32522467441c18a4a148c1ff8b4310be216c46a88a7238e148434786e31d5103967378ec30cca3bbc2948e87008e03943778edb0382020a377c2ab08b2629a072c2ab0a462b0404c82a703d6078c07287d724aa3b0c3328eef0cce0aac32687650a461bbc7528a87011a389c1ff8d608ddf011c77c8eef0ae61dac29183230dc6231c70685951da23a044888061251a32f2294d40b054e17e404c801b0dde14a404485eb1d864b4450c84591c4e4c4473789f71ddd14a63b5852903c607ac3b2852315ea4a246f046efa816006c04c85f90ed614a429281e303d61d9457486ef08b247644228af32512377a574c2a728151bbe37793790c41211632e97608a6b15ec1e543d98a52149c02a83fb07b1103617a840c822b0e5408a40d181a214d4bd8447d8b121e043b9858502461c2409480d10ab258c442295d108fa55548ef804b2f6200c421293c309620f346e98d9d1b3e2f5c28794b882ef01a4436936902ed1cf639e90a295ab17cc305402b923a00aa567c14106112b363108a1524252ae6ad58c2a944f289c5164aa58e66269a54fc12905562d04a2e9648953b5c7c90d4a99a8220ab2463c6e3118d28f68d98a3d088d2a1e10d914094f707dc1f7417b80d2085445788b10fd646ec0bd81e910d929d63c58719142d)))) (q (q (ReplayFast.packedGroup 6 0x2f40b28a4908f912a6243955904464e9c0c695d5095207721d7c32316661acc6a9428b92de0544038893e84d72f1c135828b0caa2faa145cbc705161384586428b8eba0ebc5f38f0309ba2f5a135cbc706461d74193832b177a2c345d8826b09c22faa135c129154e0a2c5f693292eba0dd46f388ab2fd62a3492a825304d649f45d3428b8eba04a4553879b054e2e9c0609437265222ac1ba8de724aa0a2a1d7c75d178e0ebc19584db16190ebe3ae83af17d65c6c5e343af875e0aac55384d917ae1d745e384d501422c321d7cbc70eba1354586832b0f36085c1d784d917ae225c5f644d98eba13745f58bc709b2283c586475d8ed60c8c3ae8655178d1dae5e389ed161a1d743b58bbd064a19523b5cbef0eba2f1c99483751bce1ee45d8475f864619523aecbeb09be2fba26dc4db17de13541938beb177a2ec436b91691bce4ca23a6cad513291c3eb4d870e8e131dcc3c0892726211b4e64b932918bd198e00f98688bef02c405485f68c7728d44c58bf904d118e604284a68bef0b0c0184147828e2ac22edc5811189176615580e1244114b6225907a8a2b0aac070838d108255da22bc04308ad13ce296879315fa143c580445791f2202c3f28803111652948f7851523e9109e024825902ca47f44818d20882315fc90543718bb2244c013827914550c369b682d702a90aa638d8ea106e109b633e82db2b8a1d343a8874706ea0c341368129261a1044213816512f60aa2213d42109dd1046136830d0cfa0b6cae2874d0ea21d1c11d841112f60c444be830b062a09a409483f70cfa08ec2c388d70dfe15b42f68427273e3332213c7fd17810aa623291b32a6d09b63a8826d05b60aa2186c30d08230b6c3a882a988ca0aa2186c67d05b6561cae2875112f609b214ec4bd145d06760ce910a84db0c3433e82db01ba5474166845731320d64156984b0e9a1d1c6c280b9087a031c04c823b0e521abc353986d12c600a42ed8557148a17dc9ec8403017e07cc54b84270a82127c14e826d17826224564879d082109b6279826d08c5115e186874d0476115c27b8a1d0c7661b222bc0dd0e8e1d34186951d1d1219f416d82cd0cc6234c522831301c50c3633e82db01ba5474167429d87ee10ecbb289912f9e555206ec67d03664de4353846b0e8e0e243a683873046535491182cf059603c4013802102ba03741868e61144210f414e84f70eba1b5c18986d508ae0ab4b9f925d0876176c2a9863909de24140b4908b0e12307a31cc72907ee139420a8463240a13ce9cf90f888c7462483f910f204245649708f8a88af0544744430d88d60e1c06e92910cfa0e24167802705965354c11874d0e8e22740f992ef09ee1d7418982a301c60ab206ec46b0cfa0e241c382cf05960084013874d0e8e0374186875d149a0a7422b86af14d9115e33e823b2c8d0a7614e86d32a0d037633e846b07120e1c16582cf02ba0084013874d08ae288423184f7063e18e414d950709e60372231c46b070e19f41c482cf004e0b2c0ae8457144209e411d86af2f6d09e614a827888af118c235838729aa19f41c482cf0032008411d84570d4e48fc3fe910b1f7e412c887807b220d18e633e823b09ee0c7c31c8a6888d71abc23546d38c7a0372235c46b0f4a230c369971d29091b4e23587a511865354c17867d04764e943698639313e099c49f4709aaa651d4b8a446b8e125c74235845b055a02c4054894d0d4e4de433e823b0ed64ea414a92a91b961d7ca0897b307c213ba3b5c67d29aa4a441658ecd28251d7e24f8e9288d71a9c9bc846b2752562c024982f1d9a2954b8e98c688d74e9433e94d5305e1d7c044958b04f2006414982d108d60b5c18f475f929a4e9433e88e30cfa294c4a547438ea21c243a2874b0d1e1e2c20f85892cb202bc3a8818d12c60ab2347c68f0ea21c2625281dc8d1f129434786a726f204a435998c68d1f01c43848e150b12396c3a8982f1d9a19e43539379055a29b4c26825325421a3c13286d91666132caf997708e131d44766870900e219e43c0818d0b1218449278957015e02c477d856d0e861d7c1dd8a512a861d9668482ac8ebf1d443088589031a3bec33c86a7249e4e743a2851f087a088435386b3068a2cccb1c98788e8747b49a9954314b11c2633c87810ea20634b8791b52f3217a42d484a303ba1164498468f8c8a252c1734653af422a6231fc28305fe25522ecc2972d01020e04187ee818b020c06245d581061e2203bc08300ed170604187f88af3020c8e7453781065fb2297c083280907b604181ec8a4f020c3df45258106241a27ec083117513de3a687470f1512461c482f0839318443a781c9039e1d2451d924f131d12163d18490885f1994be7931087fb17544e5894a84bb3ae4b9a421984b23e820face150b0a5d9c5ae860a826717a415581a90266012c070808d2ba6101c071806128e207d425b8d550a5e10bc2e041f58bd204cc0bc84a682670aac0708661011a17a4ae9840701c6018433381a903ea128409982192702073c48d8141288a15942844219826617a4311856f2ba605e41fb85f906ea0e541c8847f05b2511472383730e161374298821909fa4d9c79a9089210a0ff48204219a6fe4bd462e41338bd204ca0fac5e92ba6101c716817909da1364b4f847503ea2684099d1a9155a4d6c09941f5a54a) (q (ReplayFast.packedGroup 6 0x1e8c48e878a812727140188093103106a62c985dc80e7006400a833f066a059a02ec45900ba0aac05c81d100e238b437781a90cc20454bc68ea7110a12e443f83b880bb11649188073080e116403989cb0c425e347538e1708ea11cc4fd810d1cc202e40e883bb14420174b9f407388b217a430f85590c421d243a789cb1c2a5e347538e1723be14f4a08865308ee07e40f885050a82213415680730f2a579a23bce1708ee1d3cbc68ea723be11640458a21017203b42d584a68a7b385c22c96a52b8e11cc51089fb2d1a18c226bc5e90a7a188a1d9c6f10df62892049c09304110dc60e2826a841b0fc426b83f4836f1a3445c40418ce201041d9890901ea083453788eb06e2280c42c81b70f1e05ac41585d52b0105ee0bd9436912302c4025479b8f361e5c62f488daff24b9a442d4af083d06ee08981bb02890f567e39057227629fc85f41cd87aa30b20e3c18d254e02240e381cd1a4200c47888295020121de21197f690e32f9447c48679056470417a9539001631ca42ad3af13b1211637195f88f6b16843da48298ace156430f47f9802a008c010968d15411fbe47e895688fb1d1423e409b813601ba3ebc58509191bae203958f2959171e2e386ea8e1b1164918468d8d761c34346878f09fa23b23dfc6b327851edeaee98788f6b1014ae34793808a010cad746bd96660d147fe414fabb22d946d08da31ab2366c1ab814f0d7a0f6c427868b112a5a8c25347898ab6154c246476d917a235a3b5c60b0e43235c24644fbabca305a21cc43909f61c8490a475daab6075a339c6732709140e28192410a011c163b785408d971414281877b01165e8452f46c99f0e339c8c5468f8e0a1eba342c667124e188a05ac97b016919ae4e881d11465189679281bd1f2914f6038861e89eb382c29e428b89ea0a2a30dd39f09e9173e04382e88b8b0b849414525855a09942ab451196a22e1c98b863689b7054415644d9a27a1ccc89c44d5a59e182a256c39d07320e6c68c44a990521492249c4930d3e186a23ec74b0f15056e09480e10aa2156c0ad447b82a22c1213cc3592a8602249a5856304f20b3cae28a2d003205744bd891488c351c4a0043af808200ec0238f0c86e319c4adb434d880a2c1214fc04902022a52145c4ad04d509766428b270656316212cc21b042a2c820b2d18d0e6a463a09bc09702a20c8c09b86a7012e0aac07094b30391025e09b84e3012e096412e81370646099414586cd2ab2224c43981652c1d0a2e04b828b04b2097409b85b107121a9c9bc8b410646121417f88850c5e2a7a145c09704b209742d8838906ea0a2c09b87a326f217e498897432c922d043ce865711be238445988552b7e4c8459a425d826e1a9c3d1832312e63ae413482a50446263c0e58ea084b30a2c09b832304b1025e14581370646025c12cc6a70f4609642e786f50b8a249c30f42598d4e097204bc323026e1a9c04b85f90391025e1c4838706ea4de4145832306b604dc35387a3069a025cb248b412a920a7cc1f96070c4e22c446d86570b62484cbbd86c919c62e04b9f409787120e1c15680e10f461b34c4c907504b213c4c3a81f1142e0dc404b434d81c20c8c4d981c91c2a272c3a48795230627ec305946f0d961fd2145d379026e0c8c14586110d4e18641a680e11e7a24742fc86170b8e0d94448862706ea1b4c1ba835b29ba5bdc62e434d8516186430881370d4e0c8c1a68f3d2a7e25721a6c28b0c2e17e409b832326f208dc11d82ff031a2214c3a83892c9218d45a0428b826e1a9c3d1832312560724057953f05162a3c230428b826e1a9c191848483930384242413786460ebc09b81c9016202a405780e1128a0a2c1a687710f024e94957826d063209943359898869b02c405480af0516260c9b782653132037454e428b81c2185c92798991305072619183af026e0724145924f0c22186411d80e12c1e45f2145c465026d072619183af026e59840e486170515072619183af026e11ec23e937906b607241a6838706ea6224156989904ee0c6c13684a90bf227ec313932929ba33aa254d541034e639223ec1c906460ebc09b834d08fa07c44ce447d8342009c00b95592cc20e1c23d831d20ea09b416786852ce20ab411180cb12ea5d420e4c323075e5564b308137069a11f425482a509aa54fc26c831d26f634840e487b489b30c8c1d781370952088caac966103f2256a26ad60f063d12a619183af026e11f4156989920ea29ac4c1447daab20d340a8826902a2598412d847d03f207c44ad447d8c2e1e94b30831d04da162c681434d831a11ac8d581dd2ab20c7cc6a81a1289e0d34c4c447b87125d2c235955912be02a4b174137826e0e249cf4259a36a5c3c911929106360c643c098e2826f04dc1d78323069a0ab4237825908d74e94347848684b3556412c434d81c21e9403887590eb64e9438b846b30da096c18d4259a0ea63940f8820123561444c174137826e0d349cf41fd84b207f20b2c9d102ba575209bc137015604fc7508624826f0c8c1d7874309520e243a7801b27520aac4e58e1502ca1e0409b802102c209644898318826f0ebc19182ab1c2a272c3a184a902ca1b5c9bc847b026e07e4bdf831888f7088c11b8317131a274410493ed12c10596152874309521d3c3a4822305564de4b3089fb2ab211ec4b4898d11ee) (ReplayFast.packedGroup 6 0x6c09482ab01be17e4b078ea1008215842d4972d07c216b42d292d313f6195418f8ded252a11bc4f890eb1e9e126488b8e7680830aa4750960f0176101c26584e3019a0fdc00d81290bf248ac11184c70c32184405e89ad031a61b44a3856d010e121c344917d094212b417596930a1a1af47dc90f121d63d3c87a804121a1131e15480bb080e132c91582231d42138c26e80cd00360aac91e84c707220e54b6385590ef61c941ae812f028611748fb8c0b003e5d222acc39105561ebca0a8f7d04d20a6ca5644c78176101c265922b05520a941118ea10176101c26584dd019a006c134967f259212c422e8421124a1e3a258c397288655e2237c129055618dc5a8983f170d0aa623782ab0176101c2c480cd0036288c3108e15139620a450a8b570c3e59641df874b0e861d44c0f88ff201212f437d831907ea1acc010968d05520b3a237c2ab0c42132c08680cd09c64db44e5801b02521c24750960f090e4a54043831d1c8a004a145c1dd0515033609180cd0ea20aac2588b5708de178c50a85890c3e1c0400d830d0e8a0db43a1874b0176037c20386fb201223fc19a8bf52d265a3471b83d4896303343a8818d0e8a1d2c05d8611080e2524c3640cd8b1202ec15580cd031a12c416b82e30c3a5cb43108da50ab217a450f981f080e5b1c265849f014e0fd4bcd802100be06c60d8897a89630aac3fb40cd85560b843fb40bb84ce02ec066812926da138c1b740bb81760aac066923d2a62188205dc5cb05561614b9182a5019a27742588da50036173c4f184c7283a3a84b9982650ed245e405d45cf819a0aac7418621087a2d1a258c5e70ac6223ca0040cd819a1acc25880cd0e12121a258c0cd096227ec23e85ce8e13043439140cd8b960aacb9685850bae188445380ad019a369491e840511c21c2426581fb27e225b436c48e1855616142eb8f831449229e1558199019a3a842e585850e130aacb91923d2e5a188400d92d309ba0e44a0a87af09963df2066c2ab31a6188422e82ab0b0a5c8c6d2923d2e5a188405680a70e120bc41748d2109ba033420288a3099625b43d788a68e130aac384862109ba029c0568da5247a161413280eb0f5e28949f2897b11ae00c4202806291af04bc08582e68e473a8405e41c98e460e1c07087a30e92252426681c907e60ab400f94ed013d1c8e3d1874912921c8c2668ecf04d20fcc30584730a561ee6063845c8e471b4c3d193c122111b4e355977504d118e631c845c8d5716843eb46558e961abc34f87510e8a063452045c38b3e1f5a0a7c14f04d5146e30893a48a1b04a4599432b825237fa192c3832fd60ae4b32825b233e1c8c35541af98be23ac64b81af0f32235c59688e119163c0c195975318da213c47785c30b625d7a0d7cc9d035e317c4758c9711ae2cb428d83750a1a53ac1918137064a327c6158c3f06f21ee4627450d8a360dd40d78c5f0a1a324c32a8c9f06f2313c6158725288a5ed41a09665310519563d186a7258114360d788eb192e317c46b850d193e04dc32a451b91d61b4a0d7c8eb192e01bc61581af0a36327c4608d570da506be62f88e119164af40d794ea91d723ac26e8c6c91d7235c59688e11916317c78184df1939235e27088d68df31be4b5e48d7992e23ac62f932110a622cc0948ac32c56235a475cc9718be1d7c62f837511d6325c4708c8b0caa4a840d748eb827630aa471d29d2e19238647084cf1659238662f84c9192e13345078c9c89db099cc5841af98be30ac6ab8c7b035e2384b088c3f064a0c9c59684ed193923860fc88e109ca2cb2470c32b11c506be62f806f18da23840f781f9035e2cb478188e3864a327448b8c3e91c3317cb088c3f064a0c9c59688d789ce32720d7cc5f03f206bc649850f29d60c8c734409b81363082469c10f094d230e21e80b9088d22eea148c7c914f1b6451241c98d4e072433294b2851f24449eb828e914b1bfc23d92db0b3e167427b48a392ce182a450c0891499227616d927a8863156c21844d989b244fa44dc0851127129409146a5af561a92442c861285e459a0f3c0bf03ce48cc15147dda7de4d3a3d2c7a50fb90c3e187821091030b7c17084a6856b40cc83e903f056a4202420c6e3210111a63d18468837702640dd47ef8e961fba2ecc63d0bb1106633284188ae715f4904418b8ede21020abc157031504ae00c812a851315cc14441a18ef206820cfc1f9033d13fe2f684fe8e13199451845ab802e16aa331c26d27f10d362d0834c81bb1d0c06e40978556025a32fc0150cc514ae32f87088587009c161413983f604e219dc0210a55056e19d815a8ba716142e947adab2632ca3c7cf5d22f51b0e67689c68aeb15d475e40bd8ea202f224dc6c309351bee2b18a3e8de36364a7e41a18ee222020cfc1a1033d12be0c684ae85f7063417d413983de04e2377c4d52722182a33cc2b906310d761ca839106ba0bb220ec679083904768aa907b230e047480e46a5952e13ba0edc8fd2f3107660ed81d92f1e5e4a04dc09b155d18c6b9b96f68bab01a4c4581e90f5907167ea8fb2828b07140a2437183ba0dc22d5c02701122a022acd72d29be0bea13dc5eb2abe09ea29ed0a32dde452223bd1b3292e111a234c6a518090eee3bc91b7063a0b6451c43af958e2cc46388c9f08d2328201ac3af091e3cb401a8faa8773))) (q (ReplayFast.packedGroup 6 0xc8c0e0833f06820cd410281af30ce0c3c4ef42058382023c1a08335040d07ae8ab90a31c823d9a0e0c08f02a904ae0958123038202bc3a193c28383006c09181c105ae010451182e106da0d0400e8129011e0c8c6f684f32bd21efc21e98e88383010409581231446007400d81290fee1d0c3a8874b061a1da40c6836d2d2657a40e084c708fa0d1436a86d7249e076c71b814e8383048c09587f70ea20c34094818d04c616243c09659015a029c7d0948082570104094808f0646048c750858902564f0c41489cb1c2a118450a8743061a4a644c986f31bda13cc10291388257048c2c4960f04c604a409587510c220c340c693490d66519a095c43d0246162475082670036037c3fb861d05c20b5c8ea944d072e0f52047c08f057e3a7c0e0936d0082006c21e972d1b4a180409185890b8a1fdc16b82fb02550706057889326f5023e15f81c1011e1e9ca2087010c22288c07086b330da0d1436a8a4b055907060478589057e10f43fb94df2cce0b8417181c11d9a53e20e0c5890fee5cb4a6f82e105ae0bec00e812b872e0fe2084c5950bb9023e15f808d01c2138426f84e92e5a086408482df2b3a0d141c6839508ba132425081a3044a4c24096813f288a273c3b7877330de24dc255808f148e2a4a084c219011a0afc26f84e109d21324084845906ea023426f972d0fae17e415691d903d5042615f84e1011a137c2748da504321324b9687d70bf211740e08335055a098c36c812b021207c40f9853f06be0fcca0883dd004e10a4b6d43dd949a4f84bec435f803e018c526809e821307040958391055a13241ba85410ee62d6408493dd03d70fb42d44109894e5b6cbec80db021104ae112812b03d65b6a0e0c395044a070210cc35f057e138404684df09d2086430e85e9010a117210cc35f010a0afc07084e1011a137c2748da506be0864b9687d7087a13241ee83ed2aaa141a1eec2bf09c2023426f84e91b4a13241af84a101c208642b7972d0fae10f41ee82d504c65cfc01a83470a0e57a4afd90d3105e09043de8803101220ac46a94f5134e1cdc8ae4507aa7663a21eec9f907e62a6210cc4df09c208940a09309027e226c28e86f1068a1dc47af821886bf023415f84df09c213a4b9687d71b4a17e4264835f27ba5f041f695552a7606421afc4c92db6353401087f5183d0afe26f835f0c4202341ee84e104c6162415f43dd86be1624091435f8c42272c72d87a726da15040f98a6c857f0afc1ee84c913360dd42fc82ad31ba027c2d442eb93ee3f6a15fc4e913960f743a4835f05d60b7c1c282bf2522141cb6d42eb87ba13a42f58e1526f202e44cd874906ea1e9c1a2838b27a6589415692d1052e2d642ac89f914921fd4ada848105d636646d08d5926022b722acd37909d202e401a834505e60f744cd8559183d13a61ee899b06ea17e420b98dd09d21324b6085a9aaaa0642274c41709d253e21eec4872cba0f74257826704c60ab420b85af08d3132404f43dd885e63449bc83dd066a11a405c85a5abd25c2a1eec2630f4e385421798d10e3659742439379068a590cb9f8113099229d41f688c32aaa0f722acd5fb21a620bc3f997008a37462c3648ed922d514364738aad06d513ce6ab8a91264a157c62844c794461bf2234d6930e3655e220cc74508d10ce620c8341067110669bc84e7026e1c4c7a943d98e2e1c544ca8eb8869f04d44e4434389c202f61a1833f064602f20ebd6c5234d07060eb933d03b900761ec801d008217240e0834f01c2204c3a1861101710d3e0a8801d008203842c385c903821c342eb849f19861374310843d08320fdc34585b1069e5fccc7488a909e62ff4bab9562869f00740208151094a161ca6f834f08323b340a885248833054400e804103821c3407085c90bae0fdc1ec82670bf2161c34582db05ca1d44a6f86210b96139424f84dd198610f40a885b104ca1064bf99879161e22a42798bfd06525d5c32b930b113e236418d88ef0d721b9220cc1d103964dc43b241c1803a05441ec804101c22eda00ec3d902a2007420c972d0fae1a740e04419883206321ecc15107b2007437f888c803b054419b8751031a0072256ca0930c90f66252826702a2175c020952124b21d0c3a580e10b9212b423e81db07b2146c27280b90516186c3fe44ad82a2175c0209259055a03844b14499964a2cacc108b1888c31d4431185e505c21d44757846083eb1614b2c81f488df184c306898913f50da610b91d31c51097e00a801f04be260a18fc5530ac617a4bfb431d8cce26fa175c43d1a610aa6a7f915283635f8c9009459202104364a882f0819b43649b3903e817b3074616971b18510236020808c817717cc1b440879c8a0b2a020c2a9019a02ec00d84cb080e010422c80af015a029c04380bd0722043454a86eb02ba471205ec2a90176010422c84cb019a633c05e82ab010e48f41548041014e02b405d8407019a51b40d88781063e0c7432f8a951a42234a0d8c2a90082116405d84070996178c964810d8176033413440bd8552137405d84e30556021c3d7923d1b4a010405380af08b2101c26580cd00361624511849f28021874b33981f144a140437d92c911fe2a2415d81b0810f010405d82a9080e138c155810d14461d2c3a886550d3e06343c0924f0539010605d82a9080e138c26e80cd07ee) (q (ReplayFast.packedGroup 6 0x381c22291330a2214c44ff40c7825215842ae936d261a127c281814f2fd60e5c87680c71c4257620aac0450dfe03c4155849308f616742c382a50ac21e242ae85a30b3e148c1ba88a50cc613dc17082e50636127c0aa839130f6053c9868433088a54da0a7c12905561ebc21984c9088a2aa4aee814e82ab0aac2ce838302aa1db43d797a126f6075c26482b282ab3ef40d286ca81e3011437f81dd114a0b840788587092611ec2ce849f05ca198c2d1852302aa086405c91b304d6067415bc1470f7a4c14096421986ea194ca9b82192365055602281dd114a0b8437f80f10b0e124c23d859d0b3e13dc2d1866306360b943c485230d1616c427084c902aa0e0c11284db0ca6126c90a82b3888a26da0aac37508fe02e48d98b2515520e840aa814f104634cc034893883bb0acc022847b0b3a158437f8789094a0774c1782b70b46148c2c382bf248e127c09882d525b60cdc9bc80dd09de4d242228811075a1b4216ac58708f6158429186ff0f121574252982f093e04c42d1969509de4e04112826718ee21bc52882e6857f11ec2b0855d0a46161cb5e82b7894a3b32159c151056612942c380b908ee0dc2159c04508f6158437f87890aba148c2c38337094a127c15997f72d7a4dac21942b38f120acc2b491e108650ace22280b906e1049625182e681e3011423d85a301c5011602280f10b0e049424f81510c4211dc20284db0172504410cc445011629e452f412582a2011426d804501e200748d9840528221114923808b0c0e46cc07082670a4a3d9405c89b30402049409b4207a48e1112102d007319a62ba0ebc53b24b5067ebd087810c822cda022c0f10082099c1fb80df1eca067c25280451ece403400080370f8e1f8c24f8ed722a5011602081bb008a40742259020837746bc7c54045808a010406f83f700021f2c431853507ee50bc83f419f894a58240bd844b032b4b747c5417b9ece05c4806415595de1ba456c40ab8156067cbf740fb88ce099c1328111028e03ec8b7907f1fee42c207dc57b168a03ea0a3c0f922b104b65a2907f1e623fa42bd90a902e2203a088d0f92206412c7fb909a81e310141fb80f1022204b42bd84a5082a0f2443187cb168a04fe798907129ce3fa2096c11101e210141fb91491ece419402a857d1c460456252900c822300741fb9159168a41fa07dcf3120e240cc81f890b0b360bd4bc2885881f33d9c83290a321b200e417a81950a7903c600e83f701e2099c7a990f9007615ec1e48863101a480482540f184ce443a063c3a924764472049c21d2b7e1b1c7f6408fab6218fa046c2f70a4d002e04780710126002c047808d0686098c330866701e213bc07c82e1018d03e61a2838d148a5892063c0c701e2024c005808f011a0d0c330866705be0e0c44089bf0972579c20f89270e4d031e047808d0686024c07884ef0016098c330866702a20aac19194d9045a0e54a7780c70972220407d89bf09765554bc580b9147a50ea078c00b011e19843338151055619349c094d9072a0e44a7788f505a60d1c4df80c72db603c4013951d080603e4afd8111019a600c41887e510c20f2c7f28fab28fa41a2088cfaf211241bc4f4902281f323d412088031016201441591c701f2033415b98030a9616ec44240f9a1a6600c41740c78016023c15383e481271334047800b0cc20aac070846f06820e549c081b3071a262c39281510e0223d41ba808d012603c4096852903ad024e047808d0686002c33082ab01c211bc1a0839527020d6c333838d13161c7c37b926d0e4a1c0419e811506ea098c0a88323146e044c0e7813f01265554bc58b73018e111ca5c4093906e29ec0fb8092818f284ca3083a7109e1faca1689ee8017023400580c7064657da005c08f2702002a063c0c700160504047815101f2031caaa800b270203ee1a0808d06863d1a07cc0c7066a023c0a886610cce0d04aaa86fb040a002c04683430556162417188fd05ae127c311889103ba60bc9c08923015213bc1f58110818f023c005938102a9002e0478071011e02341a182ab08fe054419180c7022605ec0dd95552bf657a404284a52af20e5cad6803511ea434c1a0833505aa0d1c1209593105e200c0a38671238220ac15b82b3001603ec07c839d0a16170405f97a50782163455d824e8377023c046817b018e0aac44d88c308ba31920bdc08f011a031c1559795037654ec01a808d04c6023c0a882ab0c9a05ec97298e88377023c15397fb018e0d0c333815105560c8caf49579072e0d0419a82d52b260dacb718146818f023c046826302a219340638207006a06ecaf48f0b00dd06eea9d900722f606ec0bd4207811e0aac0e2c4590171031e047808d0686199c0a882ab0646031ca9d95792aaa0d0419a9593028e15040f997a509920234047866105565c9c1f787b91c59031e04782ab1186023413186610cce054432695e9200e1e4c0e280b9018e23f4491858d040e44945a2905a840f15d482a8fd52139031e04782ab0c9a0544131808d2bd2401c3c981c5017254740638115011e02341a182630cc2199c0a884a7137e248c3aa84ef093a19cc9ee877907de5e2a0e2c45d2b6a05ee7d481c51f91051ead69563148605ec0a341e581b2210c0f2420580e2023e046808e838318843a180b8825742cc840919316a63e32047c08f0256) (ReplayFast.packedGroup 6 0x202c3f280430afa30c422b91f529fe447c97e82d3183902d60d2834720ca15f400e94d50cfa455c8068043016a43e416b95030596428c1798241100647047188f66816b41940d2834729aa403400e91570cfa00fc7e6857d11d22024403883b119a078410981b306f60ddc304843d02f60cb417982d1020e042c05a4213834a0d1ca6a900d20ca15f4b1a8205893e454a0f0c34729aa4034832911f0d8a0b6c136810f0726075e8a981b32c6906961a3906521b20d2488f81d7201a03d40d281e1250e07e60bd90f883c34194021857d0482202c3f282e1241a0e2a0d2d06521b2075c80680430afa06920ebd06503ae077601c8f6683af00fc7e68349223e074c1a390650afa0e2c17281a58482456c40488d520ca2a948aa419f8c5206720adc2f305ea428ca56914914ee3d9a01fc15b033e403403c90650bf24ba440587d320ca00fc04c9155236647ea0cfc4a522b5067636e86e10dc615e20add065007e15f40ad824082cf05ec486415b900e2334784915482ab45248ab95552bf1020e0b98082828f277cafb855f028e31720a7cc71188e084c63541479692225c4ef413182521a54592412d94c216dc45d411d85563b1a08dc57729e22812088ca0d0dc6202450288d52a1d03ee35989eb0eb503c6a00841d24b1031e14b811a815717d42ab40a38c5e2662022c5630cf619f4aaf402d8e324f8a011c4fb0c5e582cb358b29093100760168151069a028c022858700460384055867d07ee007421e80fa815721dc260402d805a028c022843d0dfe099c1fb987909ca4e7a016c0a309ba02ac01680a307ee05441a6801d00460384022843d0dfe161c2d882670f6e099426d80c706b61444b2682bb282e18fcc7040c7887a1edc09a96e5025a250475a8663028d02ae05183f7008a10f405598e900de1294a1581bd2fe502ae37f815101460fdc24f834d003a011421e85870cc60b8417284630f6e099409680f8805b127c0a8834d003a00b402240a3893e05441a6801d008a1bfc2c3847b0f12596c2d180a301565044232845b0b5610ec0638e930545031e0fd81f30e0a1412055c02309b5028e23d8151069a1bfc0118789003a01142c3868b0b62028c233846508b60264204808b0876044405580c701e2381457f8d492636030cb9488891be61f7c267886d170503c62d880f10f1a382c38c872081e3519408e8b02818f127c0a886ff0046028c233834d0b621a2c00e80e1008a116c204847b0f121194045843b022202ac98282672bba51142c384a501e202642d197f9087a031c3cc811d28ca2b5c35f89530f7a082c5288146818f054437f80230146119c1a685b10d160074022845b081211ec3c48465011610ec08880ab04ce577409880c700c6351c1938d8c8263030c86a40ab81563e5c0988db715c2030c0314131823a34bc57186bf25690476316806303c25172055cdbd15ca4c546dc40a38b0e1bfc0a8834d093e11ec2cf84a504ce028cb2d80aa81e3080454b813109dd02ae64286a50901028e05180990155028e05180bf04ce11ec24f8151069a12942d18023003a011421e868b0b6204740788463029e4c142be87bd22a63d9c245900c829f36a456f97571b5504762c386ff02a2596c1a684808147031c00e80452c76028a063c1512da1028e063847b0b3e127c0a8834d0dfe12942d185872cb60074022843d01460474232826701e23a4c15198e5152e18da08ec151069a5042063c01d08b60112051c47b0b3e127c0a8834d0dfe129401180e10b0e028c13381512cb65fe435296bc814711ec24f8151069a1bfc25285a30046161c3c4801d008a10f434585b108ca099c0458463087603c408880a30d7e1b944778883115e031a088c15b2c6103c6aee8110818f0ca4193811d018e03c439c82050cc60ada078cde91bca5d7457b40c78d664412051cad3050a34e2031c62d249a4d02016c45b08ca0a847494023818e00b434f80450046099c37f8587003a028c0318465015a029c07893a504ca260a078c5870cc60e2c48f82650f61031e25294910089028e0518789054a5ada051c5c92e81018e0948023094a099c37f8b33003a018c1fb88a5018e296a031c267005a1bfc0948023166612947fe804526da10f403789ff037a12b41b788a4805b008c13382ab008a10f437f85870d6e4964446856b07ee4b4c22d8465072a022c0569579058e12b2011c045003a119407885c9003a099c155834d008a1bfc2c385b1015e02b405382650d46018c4bd86b309ba132c22d87af004615b49f285ec804704a42b38023005a1fa40b3819f0875018e07580a7015a02bc04c8129087a07e403186b303f20fdc26e84cb014600c49f888d6814737b411d818d0fd20c641ba89810492028c5fe987281e3007405580c7808a029c05682ab069a161c37f965b2f4211ec2d1953d0f1204a4075845b092a10ec986849f0ede4f7a055c01d08ca0116133804501e20aac24986ff08f6148c05592db02524db4277913316663d94c5040ab894a03c402286ff0a4611ec2ce85610f1215740aa97a10b0e0b9c0558433248e181c21b88e72c1e009cc5982d08157011437f80f105560554249812908f615843c485870156583c8d9828b31662aa2055c0f10556011437f852308f6168c2ce878902aa124c2cf85870b6202acbd081290556031c35984ef1bda))))) (q (q (q (ReplayFast.packedGroup 6 0x3c86197fb04fa542c8a7801f08363f3202dd0a31ece41945068807119a200c8e09159001e430c8a480f905423a7414197fb2c5a542c8a7911f1e46177c93b4043a0ca3d9c01c801122b200748ad800f045e3afc246826507ee428c133805321f256e4a258a0d042a05b440184050f6647048a4853d0b3651e4a698e9d05fa4e24064882700ee2052008d065003a456c2c0800f218617ac33285852f8a187c13287292146130c1418f67141a014c401880923822354127854b0d2d003e832800f22b2002c87c8011223e010c00e866522b61604035805b0fae09941fb90a31ece5414506817b10064704202853d06520bd461682d921b1016e00791590022447c021866500b601ae2cf859d13f65cb202dcf67001e45648328043003a456c506880911aa00e436d85810b0a19940cc87030dea1ca449380fd2b6619c48a9964b21b1010e0079159001643e4832915700d61b6c0ce900d11d2202441d805b0086455c832819d201a23a440488d500d61b6c1d180b522b621c48a981df28d24362021c043001e456400590f922ae41940ce900d11d2202441d806b0db6016e17982128087003c8ac800b21f241948ab806b0db60e8c05a915b033a4034438915305da1a1c08788e910122354401881b0022447ca4c834700865dec24e865d242e01742a68ccf1f99010e008911f016a003c8ac800b033a0bb4832806b0db60e8c8ad900d10e2454ca4c838309ce1ea43d58ded034a003c8ac800b21f2455c832819d201a23a440291c710161f2403586db074602d48ad887122a6200c0218011045e3d9c0bd8a770666452499486ed00b6259431496f6834b003c8ac819f801609a20cec4a122a6003c8ac800b016a041c87c906522ae456c3978242820f077483240b5894a004488f800f22b202d486c82db20ca40343a883a3072a127c0eb40b5801e456400590f922ae419480688e9101220ec03586db016a07e419840b5a01a0abc0079159001643e48ab906511d220148e38011223e1d442c4806b0db60e8c17a90a3076608dc32686610cce150c2dc88fd07ee55542c697992eea4764497406b801e456400590f920ca455c008911f00d6162433190d9016a30b4172900d1ece041607a94a8816b003c8ac800b21f24194008911f00d6162433190d922ae127c8a980ff094a40344748803101620ac3f297890652047a035c00f22b2002c134800f22b2002c8329157316a456c1d18f672976202446a82a9001e456400590f922b662d483291571ece52ec40291c70512452440488d5242e016e8ab83a30a9616f41fb84828023003c8ac800b20ca00448ad805b0e5201ac8ab98b5275e5f8a035c05b002201ac040408387b25cd2040c72922b641947b393af141901ae8aa90650022456c2c0800f22b2002c87c8665047e202c3e9880310363afc0d7806b229e1c349188fcd006a10f4a80406ba51624041a8862f0339016e008800f22b20dd402d86652e5a455403587d700eb0104315406b80160dd487c915b0e6e30bc3e79597072e60e4b2a405ba0ca003c8ac800b22ae5f8c40488d5002262d48ad8aed22a900fe310805b18f900460079159001643e400884a502f50046832801d22ae5f8c8aa880b0fca2a8c08a400f9ece02d401f85e120ca15f475f8039033e3f340d290f90482200c405881b0f9209cc004807500fa0204007911f03a6545c03780df010601aa007d065007e00e42be81a521f20904401881b2516041c2f0826f0c5e09cc03e8075002200244048847105647043d980b5033e3f340248ebf0cfe003c86c810503c208642a5825121465c641488a9524aa1f848a44219a0ca00e42be82411012235440191c1009208bc45c821922ae00748e5915a843331cc2c990a3152a45220f0c2f3235a0782007c27300fa003c004826f1de20ac420682f90cea12a414841e1a0ca0dd401c857d0482202446a81e0834b02d40cf889b1f99067e8328039007e15f474a4107a0ca00e405a803f0bc215f4120892111a2200c21e881b1c663f340838167855606ba083d851020e447a05ac03f0bc241942be900d008602d487c817b0482200c40d8273001e51da05acf67007e1784832857d1d7e0c8c13391572976200c40388051036470446691c704e609bc008828304c6428c71882870b2a0bcca5b80b50c9a059c88f82ad109a52540914167a01a099c8ab8ebf20ca15f42f083231ece52ec40388cd100a471c01f8803103609cc137826321460a1c2ca8011296e02d49458e331012211c083838106fe18240de8357046a114a083c73922a902d6301868d0b7100fe832857d068e069405a8107007e059c8a9949905e641948ad900d11f2202441d90f9033e084e0bd8330833f0bcc832915b201a23e440191c121f262d47b3817b04ca054485181af27fe5bbc2cb84012a09059e832915b201a059c87c403f816a456c832810721f206941a385e10afa08bc75f8105007e4faca4c82d105b233ec336911f06a21cd44ec8a5d1006201c466819f2f0100fe0d28105007e3f3402480b522b6419408390f9068e17e410994e30cda0b1c10c94f702b21f744e0826522ad086604580a9088a3082109d06513b2202446a82d903c3447c8ad906509424554bd19152820f00fc7e6889b201a02d48ad81a5007e0d1c0839153244652641699618820f419447c880911aa) (q (ReplayFast.packedGroup 6 0x57407182a7295a06943bc947124da004cbd281f3040207720f0d367001d07760ec91b70719004e31e807102ba06943bc82ab01c20f845ae85890016101441f80e3054e52b494f83df07ee04cc23a8acf0bce1de4153807128e2002c61681cd1d064894286923b2342289c1a782250025073600581e0834b002c07182a7295a101431e929f00e24efc3c5863b062607742c481a505560384bd281fb01aa0dcc0f28e830399079617482ed2ab60e420e6d57703990696038815d080a0fdc00581330a1a06947418c2d03c307849b3868083c3417cc5d904483bb002c07182a7295a18f43c58317062610149df82f3253e01c40ae947107c20f7c1fb82ab01c2188c2f484312f4a07ec0f9837309ba10b40f081b303b20794c6a81dd0cd6127c0198509001e4d9c81f81eb1fce0f1c7f541eb81ea49cc2a392de83c30dcc4619415072e1cc20eec0e103b263544d5838c83af2db43db415d801605740eb85ad01c5075e3328406834b002c2cc415d8016038c0eb800b0cce19843078615055603842b688fd11320ba433282a70c2e101c0d2967f179606ac1fa901912f24b340ae839109d617620ebc00b01c6183c30a82ab01c2199433386610c2e0a9c1fb843d0016101cb3f81ab0b5a4064a2b8ef5259a145474198e8835716b400586610cce0a9c3ed41a58c1e185415580e10016038c2d6856d0016038c03082ab09960214bff831c833b002c369418ba5ea4dfc6c741899f320e0c45e417f89be1aaa0a5d7fb219905260a4814b0f7505ee0c981ec82f3585cafe416d880a42a20b2c1ab20f9056e98281558f7a003a08ac77f1f15041e2d097bb099a1232082c6c302fd03feabc81a31d0503e6b05863509f50326b3a8656817754ec1be8a6103121c4443e8187246a18c46b040b5970a4ca45b14095803a048a049c89707ad02263cf879b18c10206932801d211501ee034809280ef03fc503405b97e20592008c57120fd003e022915920ca01dc7e6805b008a456483280771f9a4ba440191c1001e0044861405ba29e01ec8aa4011aff60044007805b218501de00790c320ca00448ab8f672976200c8e080810bea02d440488d5011201148ac915508b63aec806807722b61ddc8f990f90ce24364169827880ef003c861808920ca00448ab8f672976200c8e080810bea02d4022845b1d7640348aa914f20ca00448ab8f672976200c445807704da4364a6b820480ef3d9c03b804522b200448ab90651572025416d90f9020a436205ad065008a456488f8f670072453c76a91548103004400790c32a1622d4040409584c63d9c03b801122ae419417094bb0246200c15691c101030a0c0f54077808a00448ab800f2186419432682ab1d123d9c0408347054e5fec03b98270f4a542cbcb809506b254ac86c900d01ea52ec401880b10561f24ac082b122b6056c2fe82e121f102560088045001e430c326906522ae3d9c15397fb00ee609cbcb950b1d121e940449159229e177c04080392e3e0aac88f89bd11a224848a4843d0e6a02e48ad8a290bfa0b5cb3294ad01c50206326800f21864a440ff8077808a45648a785df20ca3f3491f8ede808b0044005800f21860114040405b85060a4c0f540458022002c02d98b5001e430c2f58353008a130c0bc4045801e430c008800b06a609a487c80bb10161f247b3805b316a162408380450faa3e448a49555080e096c4f98c3480b7041c03b805b00224194005800f2186025461680b502aa0d4c134827b057252b205dc01122ae4194a5d8f66816b0044832800f2186006c1d180b52a2a0904806952b006902d600790c3012a0d6486c801122ae0e8c4018805238e02ec32680b50b1a16e205dc00b21f2003c861801b0022455ca9382ad22b60a4c43390a2812b0044005800f218602061a9938280ef016c0058011001e430c03b98b5185a02ecbb0805b0022455c832800b21f201dcc5a800f2186456c61680bb074602042a88035048620148e38095016a033c31040bb86ce0d8417440b58bd6193474d82a70a86007c94f83f707e2555204ad0650022455c00590f900ee456c01a824310161f4c7e6800f21860e8c040877b0ef227ec30c871922aa447c72397f5229d02060408035012a396c1909722812b08e432682a7118e4e0c2c6818a810302ec2f580892ec21cfc74d871b13c501de00790c30016288c03b950901c501de008906507463f3424f84a522a64034891915480b700448ab90650016003c86183a30db601dc02d8eb9144619ec2c4864d1f2216342dc88c9101a545408a407780161e04c128661304e0f4450a809508b9016e008915720ca002c87c800f2186409c2f5801b0472016c220940b28125fec3c58035003e20644c4980b0b124524aaa884522b5016e832800f21860a4c141801122ae041c1218803008747040f54011801e430c00e80110db6054402185850102537a021d15920ca004400e915b13b2202446a86e70e664552008c011003a456c021855b0b42168c02d8076808705441338265008501de13390f880873d9c832801d22b643e45068807119a200c43291c1001e430c021855325a2155400891590b62428c02985d100b60f3c3da807705060a94127824d0a92165c17982f521b204e410480b51f9a169ca8e9543254e576c16640b5a39206bcb0b8dff0e1e10041148c9880ef) (ReplayFast.packedGroup 6 0x7661fb95550cbe0736264893a838f52342718dfe83572d1479841a783c23cc20d2d5831c6101fe094807f0b9906360948341067a52040914083831a020a0c5cbcf1556300410d80c8830f004c005804101720704235921308a9056602481c682a3050417882ed070622720a5c4cf1d9d038e0b48004818b42047988fe9018a40fa023c151008d016e02d84d8808f0a9c00980472322052c0ac80e3008e41f400991910c9a3bfa0acc013008e4644225800e8297011c8c540e38bbe17840a5917e808f0a9c007815901c6011c2d8864d2402202c4308187089650bc2d8961c830f480440388cd168a15ccaf6415982b205540714183ab7a003a0acc0132ff6111209fc13f2071038e0ac80e3001d05660ac8f31008e004c008864d0306181400785491ded060e467815d90c253cc00741598b6257ea071c52d008f004c83f800f02b20c8c071801302ba056402385b1002619340c190251ce10566009910f20fe0574131815882bb0ffc7c54159802642c40ac889b1f1605748104183802641fc0ac82ab0306061c0429020830f004c1918113093e118a0c1c01304c6443a0aec0370c9a3f520acc0d504960544009919113ee3e2a008c5770021055e29c85491b8504febfd9072822346cc54140d581aa055c7df40d59f9a3eb42c1811101aa04fc06f8f1504ca23140298fb481ab3f347d68583006a05641208805238e202441d832301aa04447ed8f3b251e0cc47e982f3298104fe26d80d585063c547e680351f5a04fc00e82651fbe3ed450680531006202c40491c110c22354127854b01a9044608881599f9a3eb43de843d2366111c0098b56822304440ab8fbf1e763f347d68583006a090440488d51006470419486db1e2a05647ef93ff2dde16342a58fd3080a1f5c7ee91f31fb1044678a81571f7e05c47d1815d1fb6587c7e6803b01ca04420aecfad1f9a160c00e8fdf141a202446a84a11fbe53fc7eb415984ca3ed20abc267027f3eb47e682eb1e2904462528fde81ab10443e8843d23661ca4048c0130c41016600b8059109a2dea00bc28301aa0c8cb0b80910f12005c09f8111177504fe129815920c644c433c878104fe504a00bc28301aa005c63541118646585c0888b7a81230c8c2079616802f0c8cb0b82ff01aa04fc00b87810ee641d40f88540802f585c1298323022209dc13a8017057616acc709291012207c4112907506324c9413485c302ae0b644ed81a72bb1055e00e85c3044a4abc96b4091ac2e094c19182a504ea005c15d98e10b5609dc10181572c2e0c8c18d815d012209a400e93c50a9e4b5a0aec09125220b6416e9425264a12845dc86392b69055e3b88779062a406413485870b0a0bb417481410ea60e42088c2530576056483182290f02044400b820331c10446831878104a6056433c811108bd04fe1e684e119f103566088c1f01aa2dea099c3832fd5044613f878904d10356b0b8253064614cc0ac8679190e4c94a964071826a4a8202cc05916f6307ca96801306ea5a54b8e953a80b313845bd403f84a6613a009c6650026101c03880130c7a120406c80d503e607ec15580e13056193401f843d0c2e5de422c84212aaa003c1d180350792216c8e3851b12b60ef201fc667027e01c4009982b0c7a2dcc02c8133007d016600994110556038418f863d0c261c648dc8058807f01c4009982b0c7a120406c80d503e607ec15580e1063e193400586230b12003c01f8c1f02ae017401a81110eba56d20abc63d090207cc0fd82ab2ef207640c380b92b6a3f6209fc00b01c504ce009955482233efc7e98fdb1f5a21147ef407180e2004c0a8955480e3199400780130c9a01c421e803f968a3cc483e803b007d01c60098407054e002c07182ab022202e44d981330c8a074c0388e2d04c20c5c1888c1f0d0a162417441338026003cb7f83a32766002c3e5880d240204fc82541118026101c1d18667054e003c00580e30556193401a811102d204ccada8135069e088443f815716e904ce7e98f151fb6060c3254111854e091c0998fdb20fa04445a2413380261934005803f0266480440291c70a863b6436d8b7b220504ce7d68111888621ea01fcb451c8641c2009c0130016038cbba84cb2591004e005815104d2004c76784bd0b5a120c0a8863d00e20aac070800b054e199c0d5841f253e52b430a8589107e129c2d695c700c218f415580e10776191409997a503f6035401f81352ab60442099c2ab0b5a571c3228ecf097a18f4b5284ff134200fc0a08111983e4e7caf9403f89621692009c6670016038c15394ad034a004c27282ab01c20f840ae8b5d0b12002c31e84050ef220fc2f3929f00e251c49df83f7007e04cc27f84b1039a30b417482b925ae144c393403f85560574005863d080a0f84070883f277e5e9406a815d055602e41fb807101c2002c0889641007e026a088c2ab00e20384005939f007f4b2c96b4013855603841f0815d034a2d742c4856f001618f42028779107e1c2c07182a7295a01c49df83f70bf206cc00997a50402035464381dd12d6556c01984eb06120dd4984835b03ca0444b058ca1007e145c0c5411183d604449b389e51fd1044608880050fc620241208dd520d107ae0f5800e8223408c7f28f1f022240420f5d3671e6205c481186e31fdd07960058bc083bb002c15580710c7a))) (q (ReplayFast.packedGroup 6 0xaac00f80d5089a10f422392310a11007e002800f00a20aac00f8269003a00941fb804d02e20124b048fe90f7a10f422581b70329013600782ab1e623e1c3de843d037610fc9188f7e809303ac076801f04d20074012800f07f6012483d916b24021ed4405820910c2016a024c01f04d20074012800f007603ac07680492402202c430804d2dd21ed4104805b89662692026c01f04d2007400780eb01da009401d80492402202c430810107ee0aac2088cc1087a00544d2897b036e04a441b95de80930fdc00782ab260a42043da857f04122694250843d20f2482c337885f0ec6235483f86970e521802012c00f01be069c01d803100a601b43e587c510c620149008025210100c69b39032803f03b407582a5000a003c028812901be08dc13283a300b6069c0b8803b00c2101c5bd86db003e018c0248101006201344c39595087a2692031c0df203e040c80a401f81da04a402882a504ca016c030840716f63edc00281a702e60aac00f80a5014e02ec3d186a725190186132823701da03ac15294ad00c216b403180410102012414f807f084e1284481808b07ea1294af783112dda178a040c0630082014400282a504ca016c0d38171001e58247f4819508962d12031c2a504ca016c02881291dba2dea02dc0ed01d60fdcaaa8081125e029c056813080371ef4afd4005801e037c00283a3012e006c394800504d22d8415283a30252037c1fb95552bf602042d6806107e65dd4497843d00c6034406a95ad10ea57a4aeb95ec803700141348b61054a0e8c094801b00b60fdcaaa80810b5a01841f9977500c6581406895ad0169016e094801b000a0e8c00780df034e00045b7805b0f8a010434a8805240241fa00dc00504d20a941d1800f01be006c0318081012f069c4fe80008103555400a94ac80c703b4075800f087a029c056805b07ee55542d6892f152a042c775405b81be4eb40d3401b80a204a404b800504d2091c15283a3001e035401a801b06ea059c09480df16322c8403780af0c5e4d5c996844f27464f24425401b9d4201440948097000a2c840378b1b00b62c4c94a961100363b94195405b8746037c7ac90572bd247fa002c265000a016c155806300821802031c1290102018c2328b24815f2e4c037406381be5dac91b96270e79016e02d800501aa0a942d8816702524db458c80af00de2cac31781bf2675016e0028063044603bc065960f1d4223742d8875d00b5018e094894280b7088c07780bf2f620354007816702522cd459d879f00c61024221845d16490016002801d054a0994007805102522c8458d80f300b601bcad68b13022e5fac1e98dfe80b704a409b8b31023a016a08bcb2100de56b458987a1118237fa079c0df213e3d6489f822720ad001615285b102ce04a41ba800503a60772002c37501da0a942d8816702520aac002804113363edc057cb19164229c459540058306007404c800f02ce04a404080af1e623e347c592011352202c40487bd28ee1f9446a85ff01e600143498117164102be00e82a50b6201440b3812903b202bc0eec06f1632207459041d9a0fe07648ca4183803a09940c141d981be160434c418381be3c847f48ff32046014c2ed413194562a52057c129026e02bc0984051a096060c02895f32096060c028800f07ee1ef4155843d1eca06de41481f48307160c00740518306426c132818300a244320c1d04b1ea6037ca7d4051a13606dc36d8f53055606bc06f904b23b600e412185772422440c9c98803101647fc004804f00a215242c78591103621840c190bb04e20a44412882724aa2254443884b08e20f5c62c8c5507be12d462d41839ea6006c53e910f0306441a0dbcf53055606bc06f82a52096476c2bb921123fe013c09683d7109649543838c171822283c1b48c1509a2304a096cc61181e31543178291104a209c44a88b328a6570462d84d118b902762fd81b680bf0aac0d785b7054a04a4005812304c61a2c01b903300be1374591405f8d16069c06f82171c561afc0d2803b001d00de15581af0b6e069c2d985b501be08bc01c91ff048653ec908821710062034858800d1c561aec40094b70bbe424cbfd90aa80470aac0d78129165e0f5c42788950fd60a9460b862f042e5b9c2b889df01be008c620814d109250b401b81030c6613246464023855606bc0948b2f07ae214c44382a5182e18bc10b96e70ae2277c11585b101be1374637802324ce035464288cb27360f3c224809d2aa5008e11589d3055606bc2a0936d0ee204b405680a712d630b200ac2ab07ee008c0ec81dd04565fe400e84ed03ca03ac0f5947303ee00540fe805f0ff22694add9619144d07ae01182ab07ee076413281dd045613b40f280eb27ea059c152842f2a7a04a4b5f95df2bba5754be8936d0bfe1eb44f0813083cb0aac1fb822b085e1e2493380ef302e26da0eec3f70046076409484ed09dd076636695590046598436d83f705560074276947303ea4c14b7481d902ce577c2ff885483b30fdc01186cd2ab213b4a39815a80470fdcaaa80231dba09a2011c0f90046129424f82ab001e5874225843f08c62d5c95940f982aa57ea011c3f72aaa618caf9812921a60764277917907d208dc06882a52bf605540948ded07ee555427784b702ce003c07c806f078617fc01194a5085507660ec87712619) (q (ReplayFast.packedGroup 6 0x602382630172002c002800101be00cc133840707124de4096837523a2156c10393ba800b00cc02380bb04c6099c096800505c21c041c692db0996127ca22840709e20fd2002c03309ba011c34780b91136129c01984cb0016099c2c583f7008e02ec075812d0396101cbeb89bf093a00141f081f8800b0dd40058005001e1e2c9b38643004501ce51086471e5e0fd2019c03300e60dd4a964073808e098c133812d0172072c44d81d100165554b0e81a100e6000406f955d14f613dcc0d4073817207440e581a10066011c05d812d0d1e22840dd809f12e2264425b8a631f3206242b24033808e02ec13380b926f200cc14a807308d25552039c00b17e500ce02380bb04c602e40e885410ee616ac05b8fb709c24de4141826701d6226c0d98375144200cc329955514c20642019c0330016422c25f95c7106e01cc1c782f306160314b8095fb2aa220ba062ca61025603343c290208047031483f40018002008a0c5c00103150566000815880ab00040e2403f80aa00fa142c05513ad03ee00080fa838300040e0428180aa106213ec001067109ee02a832484f3015445141db80aa076a13bc055102509d602a88e284e700044614271800218e20e4c001039109be02a86ee84c301541dc425180026142127c001075d093602a875c8137000404d424980aa1352121c0010a4908ee0008a98847301542fb423780aa1d320f1c00103c5083e000820e846b00045344231800229b2117c0550a3d00ae02a802a845b0154435422b80020ff2113c00114a5088e02a84848443015437c421980aa1e52109c055098102ce00080b2840b0004c4c408580020212101c001059107fe0008ac683fb000420941f980aa0a020fac0550ba507b6000883883d70004499412780aa049a0f2c05516b9077602a8f3c83b300044284191800206420e1c00129f106fe02a890e83770004c6e41a780020d6a0d2c0551481066e02a98d4832b0154605418d80aa61020c1c00113d50606000845482f70154910417380aa3bea0b3c0552595059600095b482bf0004a8e415d80aa5f3209fc001313504c602a986c825b00044d9412980023b4a091c00130cd047602a89f4822f015492741158002545a085c0551985040e000819a8203000422040f380aa1c72077c0552f3103b602a977281d7000473040e180aa261206fc0012e7d037602a896681a301544a740cb80aa251a05fc05502bd02de00080b68173000405c40bb80020ab205ac001045902b60008aca814f000455740a580022b0204ec0011535025e0008ab4812b0004562408180022ac203fc001156501de02a856c80db000455b406380022b42030c00115cd017e0008ada80b70004578405580020382028d5430bde4f2a027d5a9193101361cd817a808328841c5871b072900de02381ae804b087410a8d6109c22d52011d353070e03743ad401f803a09a200ac14d0e5500462718edc801b1ebc5174005897a070a000c001031a0012000c001000a025483e81670016098c008800d18c216dc0008f312066014c06f8e77001d0036002875f001a04a45958001000a025483e83230252017c597400d801a0004002809520fa0c8c01180050002025483e832300bd003600281230d1602540b3879f073200040058323055641fc83e83d70c9e098c427884b106a00940068015003e10f49358c99187a0c341ed9625191100360008005001641fc04a82a5001a3cc4131903300a641f42ca82310ae20aac06f88b90f860604bc3806d01aa226c20a402587ae214c44383b5076e2a2c838836908da16dc5398a6707be293a00fc001000a002c83f8167012a0c8c1eb884f106a098c819884b20fa193c798879f07320054718815d102d00560a686c109fa19d4182400d8bbe178409f4001854a003400a80050646059c1a08001034e3e242db802318c1000602680150002003c4d4961c80030014000800d009a048c345834104c60054005832301be578c8578c55006e31ba000c3f7002a001400f8263034e037c006804d0afa00e4120880b0f920004af190af2422013c1e7800b0646059c09183410d1604b401b8022803f0fdc026857d000a037c0d38025242100360068263000900360028123002a003485780151f12014c00f80510d161054026857d000a0c8c0b3812901be0904af1880323821c04a408c2d05e62844126400d800a059c00681a70b6e1c04616400d803e001402681670ca2193c3458051082a15f4117832301be010473e805500b60904908880310162034006882b0f920004380849f185a42b42d9809d2406018484a867700ee52dc40083470eea424a030c005061a307c2658d0c80b7037c8ed404180a6007c0288415000a04a406f8055034a0104036405587fe003a028c89b00090136002800b002a46447c5804993ee003a020c2f30f960d1446483b0803f007c007402584c642a200fd367000a035400a800b0496045200ac095000b003c01287bd000a0104012800f00a204a406f8f31002a0e8c13495fb16f6565402a8edd20e1005679880050082009400f82a5001e0aac06f801d04ca06dc2c28601210240cc2bf95cf08ba4c143f385a10d561bd450d4005803e1194012801f01aa583c002800f00a204a406f97d1186e005443981a7168a09940b24025803e0354007844f004a11348c64025801e) (ReplayFast.packedGroup 6 0x1400980bb00d601dcb2685b107120e141ba85f90cae032446f88b32c0e2f3c6ba8d511afa348c02f80c302a60132016c0130bf2040c10f818a800f001c01680330043004c0104033800e00b400d803300265cb46d2858901de127c0854033806a001401980d0806b1acc38c80132e6a01d2016c0070036004c0168405006a4cc405d4035801600d2016c01b000e00b40098da5080e02b4109402d800e00b4203801b0026002c05d9331005a00d69648268805b001c009802d000a101411d402d802602ec00d8611005a0e1413f8265000e084c3a88035092e1c642828a0b306d00d616c8687094d00c62eb81dc800f006c0098087003a09942c280f1133601ac36d80f327c6066437a870304f2293433680bb013e265c00283852c9a001c16c889c800f1ca421e8035001e001c018403580160bb408a96e9260a00d407e40f1810e00740fa801b087a004c00586ab01765044002800f0f6e061c00b40b7829e01ba043c01b087a004c00580bb010e01141348ecf0f6e5554007801703562d1401d86db20e206a483e40ad8bd25064b8b408780361864308800b010e1d440ee8719002602ec21e826903da3b3c102823504ae12047bb80050a0a003c961916d03ad021e00980bb0036002c043802d0c2202dc13481ed1d9e076411a84810fde0014178812709dd021e0098da52e5a011400980bb001609a41a9820511ce391451180ef0a025264092404b8026012c05680048097011400280130c4208ec005840501e2021c6d283f71ba2057422c8421009606540808779103e0b0c4dc813c820301140028013047610146e8800b04d20f7c6d280bb001b094c00640f189c60112043c04509c6001400980450c4208ec25083e324b201d4138842503360e52039d41109923b3a022c013010e002c009860104d20014022807300225042022c0130c02011404840cd887a0552056d1d90175021e2c483b301e100ce009874b0e9e1e8c03a40198cfa1d141174005800a033400c8033087a02b41fb80870016056c0e4819c815b00140809379015a54a427281368203033400c8005006610f40058c1f30f2138c00980cd0032001401984e50176045c6ff40338026006c1019379006503960c281cf016900160668019010e002c0808585001e041cb7f810f012210f45a29081000a039483e410f8b0a15542a880cd00160fdcaaa986323d1041e08080cd0aaa56942c281a08203033400c80870026537c048861d0bd20e5408080bb2cce117405884a703be043cc70410183a61172043c751036d006600c801b01224de405c80328033041c00980190043138c03a40198032021c007858500263694b96843d019a0404166802107e20602080c0870b0a002cc3186b4810f004c6d28107019a599c30e972329be5ccc0438013001601d4ba186cd31ca0402043c0131b4a0334b9194df2e66002cc3186010d69006621e800b020e033430c8487028a1c54065871b010e0b3c00c802704b6260a0a2c10700265cd43ab87a700ea02b40ce815a820f0334009867d144606dc0be84a5028a065c083417d8e961624005822f04ea25240d28165077e0fb40be829c836f004c51185892cce0efcb794197803a101a083c01d00260704007843d019a041c0c0d555015a002c27084df16f661da083c013144619f42c4800b30c608bca6f9732819b041c2708181019a002c007819720964d9c00581b30d5657720d9c00b2be5065e0058b33079a618caaa87d70b86168c18d418189be041e0c080cd032e002c1348585020d065e066801b001e02b421e81878f7a4c120c0c0cd2eea02b41329554815b004c2fc81af015a33e41a58cf2827b006c21e800b141261ca066c669027a002c00e83a3001e059421e83f7093e0f1442c9879168a0334415903310ae41e20b2c4dd00350566007800b30f22d1415a413d87ee004c005800f033e101409e8621087a1edc5a28196827b067c2028585001e0fdc3948031000e10f400d84d726f209ca003c00b001e1edc5a2903f27a2420417a80068257002c3eb8268822f0e2c1ca82c50e36186430881170e9e292c03b40e38026017606d80ba808b10f40058c2d00ba0112039c013017501763de80048067026c06a401b8122004c005801b13963854019805d00e600742c292312622396c0f28279030209944fd84e509961b64121844703f60804989831923da129c16c87fd314901ce00d84e30016004c00d809100ba01cc70a89cb017609a4129900480e7004c0058acd142a27ec0c0405d8a56004c005823504d100ce00d809100660994039805d030d01ce00d8013017202ec01982992a120994095812d1c2a101c8ec820d00e60602019c12b0122006c009800b017604f404283f704d216142eb984d0302080454b8203008a0c6459998948037024400d80850026002c05c827d036606dc0958045027a30b400280332402202c3f280e3318d006e00980d5036e004c048800b04d2056400d8b1102ca081413e96168037006c0224159808a1134b0e8045089a05640d0961704fa05920d0c00b04d2004c1024189889a58740b241598016442a09ec00b017204b4009838909220ba409e81590456597423582268257004c0e040ebaf9241ea062c0130d361d14117823a816f002c30c828103b900ce019901e800b001483e40338ec23ff2002c8412095)))) (q (q (ReplayFast.packedGroup 6 0x10f421a8272806300c400dc0550036307c02a801b0016001c5e082691d9e134c02c405582fe001a00dc00700d602c400d805d0f4e03248ec847300aa035407280e703b6021c04d40e7800e01ac00d80c901ca017405891d900aa03542f4804b001e09dc04384e103660624be840e58b5a26bc05a40c98096067200dc01b012101ae00384dd000e295c03580b1000e11a4058806b01ca0dd42fc94110191039600580e52be501ae00384df016201ac005835281cb001c26f84c909c201ac04f955516f5038e90c824481c35f843de4051a74a4e8402840a3850602c203bc62d0145011e023807681bf011c12740dd808e194a027c047009d036e0238ab881b3011c11840d3808e089a068c04710f100d60238034819f011c10240cb808e07b2064c0470321031602381c2817f011cbcf40bb808e5fe205bc047136d02d602380de8167011c6eb40ab808e341a03fc2252665019e1ba806680f307fc03f8379012d01d605c812d0002288425f893a80cf012cabc406589be001a013c01d004e01d4016403d83721f943e9803d0231003631780c1073e0874b0398350c6a256400688ab116e0194033925524fa24442f08079016608cc05587cc816714dc2938e310292205a055c0c10326063c14740778c92036c129941323b25ebc06f80ab00ee17441a9407780ee0b140c640b1808e02ea056c6a70445020e27180830f46001c353827d10d1020e3538341000e088a025c04b0d4e002c3ad404b8d4e020a022c77b0095004e00980448153016460f40898c9a0222052c33d04f5021e257800680eb004c03a406b8026266a012c21b0049017e005821880bb4de4003404f8422025a026c21502ed012e2f88438808b105c00340358756001a019c57b024100ae034865a80435f8400783ff246d006e21e80f8800f001c2658007099a006c010802b000e002c2fc84cf006a00cc05b962902f100ce2fc8013035e008400d806f020613d445888db0cae00cc2db804e806b004c0d78007001631ac5958c99014a102c0738c3d2cde3052019c1af1c16581ca708787115a1d9c2db88e51942564c3a0401b804200ac00380130016006c1c181a32c52278c2c481508037004c05d801b019e00cc14c829b0056001c00580350b1259bc0a840358042001c00d843d0026002c30e82650bd23ce422e800f016202a4c3c97f3017e02cc5a28a211e6241f47f4852131d100ce010800b0066172c1344033800e002c8bc802b00360a8c0fd81f301ae034c070824d1d9a02c407080d301ae0804076889d050900860098021000e006c005871b0c221864015897702e602ec019874927210086015801b0c22001c30c8173002602ec01980450e9e008402584a1009600ac0a0813b016a006c00980bb025e050c39d80450e9e1e8c30880070c3205cc0198977001600d42ae804d0d9e0ba40b183a4809b004c05d8257033d00d63d1877300361844009800b087a06fc134804d2eea00d43db404d8036004c005826903b21dcc0bd404b808a004c005874f0056006c30880070c3205cc05d803305e1011600d8611000e18640b98013017604745258235008a133409540458996001a01ac0070036184430c802b12ee37fa019c74b0e8a292c13b402b8036001c265802b0c2218640028013001600c41f380cb01761924b378261037e133c59981b3183d00c60028013047500ae0028013008a0f7c11d4007800e00ac025402d80261802006d83330bd001e00980bb000e00ac006802780260662006c00d0016004c1348ecf06a6001c35683d103da504c273801b087a1edcaaa948c801b138c003c02b0026002c3d7800d000e3694b96801d0b1218fca6f8a250db21ffca09400d8056004c00d843d00160034767972d040a1f5caaa96170f6d003601580132e5a04aa003c00d2af6004c0158da50f5e001c00d800b005a4d7c01394ed00620aec7228151072100c6009972d1b4a002c13485852f8a172c512824308be2a0436c81fb0306505405884ea804f00b4009802b1b4a001c013849d00ea60ec1c8402d802600ac6d2800b005a2d6406e8268805b004c015972d1b4a1ebc005802d0db2249cbe28268805b00ac00581330cf24b5c0b08166801b004c0158da50036002c06d82210b0a09a400d80db0c922064212802b00263694110855306765044003800b040a003403a872706c60e0c1ae80e5024e2462015c01b002600ac016803500620e1405d80df23b207642128166806300b43a8803300361864308800b006206b201ac02b005a00cc3a7801b0c32004c01a8221017619244df40358056006c01983f7005a1d243a787510c3218440058007087a080406c80db094e47b48be8bf9006a26fc1098158806b004c23c823a806700ac009805d0056004c0198649017500ce01687490e9e00ac00d861900161dac4798480805b00ac016801b01c61864308800b018a07741b2965d2f3900b60158013005a02eca08809f0d56004c0058353017500b600d802b01c6184400980752f5e04c2015c0050d6600ac005802d2b2e0012016c00b0036184430c8005005600b400980fb09dd00b635485c703b900ae00981af00360dd40028389001600b40158007002617e4037820f011200ccb7b932d0c5a214c640987f190500ce2fc8c5d307e3162016c00507120dd400985b1005a06bc00d86110c32) (q (ReplayFast.packedGroup 6 0x1054ac6880301620a0c4fb80428027098c20a958d1016218440191c1001602c41418f211c823fc432c94f28013315c592821700ba213c3f5817503d205349958062800f00340048267000e002400e9597002600546ff8bc11bfe001c004801d07ee0244002802d0dbe037a00ac013016200dc0038009003a0bc408985b10db6012c2eb826f005a0064047864924ca0b0411f88091076005458f8079150a01a40618f5325f201340a6832e802b006401b8f5900e2078c0348791012e0204094801480270024003801d2b2e002415c82bd0162001c2768265003a0bc400b8013310a1744202802902ce035c4b64013803a13bc3c4800502825f141cb80131eb21ef489381e2802f023c366823731c9002600680b1000e002419f833506820b5c00b81e0804b00dc044806d186a31546378b2304b2299445f401780160c8c1fb8091000a037c02b8323012211a414a8139002e12fc25e82090a7e031a00bc139052a4ed4063853f03ee26c2004c00d0162001c004811305ba005cacb826926ce23d411f880911aa094c12381c71ea6440487e811b0db6006426e8026803330d4017814d1645005e00482dd016209a41298255000e565c1fb8269002e3d4cb1c81cd03f9005e6ff80651bfe012cb2a801100ad0026058826904a6095c1a98283000e006433e805901160024272803700da009435684e1002e051a004c68b00fa4d9c0d88803103601ac3fd8009120203bc87b407d96462c8404e84e3099609646ff8b2f137638aa004d08b26ce06c440587e51006206c20a8b9100d61fec7a98ffd21fe49d4ab9816b02de06d4004807d0a5e4842045c26904a60954045955507ee133c49d408b87ee016400c808b00322c8435686b31bfe0244aa6807f163d022eaf9806b8d5a399202cc2690362202c3f28f59200e44ec4fb8b6b21d6047c341951b01ee446c1fb8e3e8043118c007844b0a11001e00382d90019001e00382db0019001e0108006808b1144007400780d60784003800f01360994006841524ca0fdc12088091076001c007809b0f7a02c41ba843d01723d943f6838301163a3424480b5008a117c30580588137032c1fb916d0f7a10f403a402185a60032003c00f13ce008404d8007000a00b204dc00f082a4994120880b10c20442010c06b03c2003c01087bc8123069c043c147006d016601b80591bfe04fc12e807105e64d7431680c30b7e0cba03dd5551689017e8b2805f1fa101ceacb800c80e300dc590809d26ba2c9a017c03718aa52340178b22805700dc0918d812bee44542ea802b18b9019e09d800c80c3033c6ff405fa4ea431a023c0371bfe582c09f80472eba588412e40279bfe009a02ac01d00310146252803480830ba4006403f870a003201ac2e7001900c6176800c80330bc4006cc1d001a1374006801909be30b200ccc1f014e003405084e11635003660e80070032631c018800d020a637a006cc290ebe00c401b80a70032631c58d899f134630a400380ad185e145c610892926520034af583751d063034366825f20ea08e48d54031806e029c00c98c7163630a43ce8031022601ec41640319852006458d8037014e631c0518c0d29d657ac366832320ea07c412f92ab00ce04dc74180ff06ea001c0ea8099047246fc06d92dc8033029c614800700624aaca7580a306ea303401a80672af200645044035864601c2018cc29006a00c4613850f00de02f403840318062001c01a875b0d164e942738c2d1852029c10e84cf1386309403796f12652146450496771842418c9a64035860630a2018cc291372637c18189c280334e948314013887a017a002c7a7006201449e281f103e6006400284650026014426484dd000a119422d808b00324f140f787a7093e1d1c8f0803512922efc2118130806b1e9c00c8051000a116c9e281ef093e478434f86af04da4de4018822d0956247a009c0410ea5001600c805128824f1401887a726f200143a4801304c21924058401387161d2430c8611000a002c0f881ef016200fca088649129204740098f7c803301449e281ef00621e9c26e84c900aa001401a871b252a4a643ab8019054100d601a800480ab014426484dd0f4e116c23283010eb24e84045803517490146028937900aa017e05c91b280ab00c49e2820b04522c9462b84df09ba13243fe805d109e01546e48d9b0142018202ece29169202ca02ac8ef015633c44968c2c80a305943d38031001615040f9800500a21a9c02581c90902017c2aa805480a31e9c018800b0a8207cc0028051016201cc134405589ae476405840518b0a02fa018c01b006100d605894111d9e02d2018c4c9006a4de405c87a70a8207cc270803109be014426e86b32a824abc05880d3018a027c06e8a17016e37fc410405189ba00d40188e4709be4de405c87a70a8207cc359971d2a821d4c40c893d016d00d622d8465278a07cc028803500aa1a8435880d880ab5504062403588b611943d39379010a057c02886b3006901463d39291070a014201ad541255e1d4c17680d3258d00c63d3801b1369009e0d38eb113bd006e00384dd0016001c0358031003600d401380912aaa10f4c3c98e900b21f04a9d40358036002c003806b01625044018804b0f4e0154aaa801d0b0a10bcb5885c30e4200d4069871b27210156025805d001601648769879264a) (ReplayFast.packedGroup 5 0x1754027400380020054003908b000641fc00682e305ae000481f8fe920f6007c0074015800241fc1fb8001001e3cc4840907b0076112c3b187330a9a0a32009c001001a0c8c1a1833500260054003c001001a0dd416982df05c257ec0034015abf60092009c001068600341fb84dd0026005400c82d705c6003c83f800120ae3fa481f80f5006641ea00cc00120fe098c0078099015e226c000908b082a006479880012066014c296801a803f03d4090401b801a203c66e83c902ae216442f885d0ca2470446a88cd003604247188e4109f203043ec81ea80370004817877d206d005600980148033000483e401580025dac23280eb04d5004e00682e105be0b4c1ba83f7000f0004011800e8007415c000c01b0002000c0038013010a00d2009c0cd002a000c24f8001002600741ba825109ba0084a9b40138002033400a801f0006001c009892f010a0a6403a8034802700040668015000e014400980cd002a0004001801d093e09440104013819a005400e8012802b000c00080070082094401840038036000c91b8154802701ec00740038036055400180852365002601b816900d2399402780930129000e00793670002001c018801d007208f440587e52be620bcb8081711ce50006006800b0006003c900880911aa000400482df05c63d648ca80071e9a3e545f889a680130004006800905c23d64001800b1e4a001c7a6800f0b061894aa840098002002c007801300290006133800d001e480440488d50006002c00082df05c64d9c00383ff277a43a4396919a8003099c007800126ce0034170800f0b06000c005800707fe404c9de90e92aa206f48cc400184ce003c9b38155087a003400382ef0002003c00583ff01c1000e004889b0005002600c800b246e1ef4001889b0032002c91b8019001a000c16f8f5913b20b8c7b8857d1012235439a80071e9219c4348848f01c61e5c0898335067e0d041918009087a1e0a001c00d06820cfc19a84152b1a003c00c800300260b847ac80cd0d66009c7c34013801a001c00982ee804f201c466880b10c2112c39c85452afa2c9402d8d370816376a00cc267001e26a4024918a802727340004003801e000c4d4824b1e2d000e007801304ce1054ac6880b10c21f4c00c8027089e2804a79913b037200f40348002804f26a413389f71fc1006612589f71f49005691b87bc8027099c00980151eda092c78c401584ce002c070800d05c2099c00a8263082a5634401882b0afa002c0038fd1214a03a486e8053068e03d49c6915101624a44141805e802b40441258fa480270054005923700261054ac6880b10c2011200ac26304ce))) (q (ReplayFast.packedGroup 4 0x9c95b40098006139400184e1000a000c1a1800704d2052caaa4007815257da002c4e70007001400582670005001600284dd000e002403081a7000a0fdc01b960b04d216c4022801f00ee5172004c4e3000b0044002800d003600840f18009003a1e24be280168013008401b8269004a091c067800918aa2c8c61a8c6f042e2d24419830680130024068401b801a2dec0308dff04d21e2400cc0010066131449d8035004e4c72008c00d012237fc01984ee801b137c0068083005500360d38011001a523409496eb006e1e74132801d0b62581ca2e88ab0ece189c41e824900720dd49948b21188a00f4975400d80520032008c01904d20044aaa401981060064a46802a803331ac62a8c710fe201bc0208f692a59005e00d80190e66008a006c00d002e02c2022c0470161010e086800c80830294006403d83ce02c201cc26f001900d604f80b0806759bc05840319c8a0032017c0b108be0032016d5db001900a6058964d001900060009304804f0ae400640258002413a011c001209900860008f28803f0004819401b8002414200cc00120a5005600090708027000479840078002412a001c001001a0d04009801905c6001c0018335067e0c8c82b8091004a001403f8015006d00660008003000e1d6cafd8b7f18e1005606f8079163e) (q (ReplayFast.packedGroup 2 0x2ec3c48007010e002c478960728ba22ac3b38627005e0034033802d0061003641e8b9106ea00fc9948c33188a0d540c9803d0119002e1a18018800300240018343026a321c02a87b506ea0004a9640058012007413285b100060d0c1078005010e01cc10780370722002c478945d0c4e00bc03380428017) (ReplayFast.packedGroup 1 0x184e100120994051800302d200041fb84050026007c00a800f02da3a7401d90ce80030024132801d0b6200dc00183430002083c03780050106)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39791 : (runProg 6 (evenMask 217) (s39791,get4 s39791 0) p39791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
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
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h40 h68 h82 h84 h86 h88 h96 h98 h104 h106 h108 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39791 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,(R Z7118 u98 98),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),(R Z4412 u26 26),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5187,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2774,Z5867,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z211 1),Z3680,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u1 Z211 1)⟩,⟨Z1075,Z4700,Z1075,Z1075⟩,⟨(R Z2028 u104 104),(R (R Z5392 u22 22) u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2953 113),(R (R Z6267 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3875,(R Z7651 u98 98),(R u65 Z434 65)⟩,⟨Z1356,Z4900,Z1356,Z1356⟩,⟨(R Z2342 u110 110),(R Z5553 u26 26),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u108 Z3113 108),(R Z6690 u110 110),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4146 u96 96),(R (R Z7801 u40 40) u104 104),(R u108 Z601 108)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5051,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2550 49),(R Z5741 u96 96),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3257 127),(R (R Z6859 u68 68) u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3524,(R (R Z7156 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u79 Z785 79),Z4468,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1899,(R (R (R Z5331 u22 22) u26 26) u86 86),Z1899,Z1899⟩,⟨(R Z2803 u86 86),(R Z5994 u68 68),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R Z272 u22 22),Z3739,Z7351,(R Z272 u22 22)⟩,⟨Z1171,Z4747,Z1171,Z1171⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5417 u22 22) u86 86),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z2998,(R Z6454 u98 98),Z2998,Z2998⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3980,(R Z7691 u98 98),(R (R Z484 u26 26) u42 42)⟩,⟨Z1393,(R (R (R Z4941 u22 22) u86 86) u96 96),Z1393,Z1393⟩,⟨(R Z2371 u42 42),(R Z5603 u96 96),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3164 127),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4258 u22 22) u26 26) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5086 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),Z5758,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3274 63),(R Z6891 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,(R (R Z7223 u82 82) u110 110),(R u1 Z42 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4546 u96 96),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1930,(R (R Z5350 u22 22) u86 86),Z1930,Z1930⟩,⟨(R u127 Z2846 127),Z6078,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3774,Z7441,(R u15 Z308 15)⟩,⟨Z1268,(R (R Z4795 u22 22) u86 86),Z1268,Z1268⟩,⟨(R u108 Z2225 108),(R Z5509 u26 26),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3031 63),(R (R (R Z6542 u40 40) u98 98) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4052,Z7720,(R u106 Z504 106)⟩,⟨(R u84 Z1435 84),(R Z4976 u26 26),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2504 u104 104) u110 110),Z5643,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3201,(R Z6782 u68 68),Z3201,Z3201⟩⟩,⟨⟨Z692,(R (R Z4284 u22 22) u86 86),Z692,Z692⟩,⟨Z1724,Z5125,Z1724,Z1724⟩,⟨(R Z2673 u20 20),Z5788,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3328,(R Z6978 u110 110),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R (R Z7248 u82 82) u98 98),(R u65 Z130 65)⟩,⟨Z969,Z4620,Z969,Z969⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R (R Z5371 u22 22) u86 86) u96 96),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u88 Z2889 88),(R Z6182 u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z374 u24 24),Z3832,(R (R (R Z7614 u40 40) u104 104) u110 110),(R Z374 u24 24)⟩,⟨Z1327,Z4864,Z1327,Z1327⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z5533 u26 26) u96 96),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3084,(R (R Z6630 u40 40) u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z555 79),Z4104,(R (R Z7764 u98 98) u110 110),(R u79 Z555 79)⟩,⟨Z1482,(R Z5010 u96 96),Z1482,Z1482⟩,⟨(R u113 Z2533 113),(R Z5713 u96 96),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3233 63),(R Z6837 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4332,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1797,Z5155,Z1797,Z1797⟩,⟨(R u49 Z2707 49),Z5832,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3412,(R Z7031 u110 110),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3493,Z7122,(R u1 Z8 1)⟩,⟨(R u79 Z757 79),(R Z4426 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,Z5191,Z1871,Z1871⟩,⟨(R Z2778 u22 22),Z5871,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3688,(R (R Z7289 u82 82) u110 110),(R u65 Z226 65)⟩,⟨Z1148,Z4712,Z1148,Z1148⟩,⟨Z2096,(R (R Z5404 u22 22) u86 86),Z2096,Z2096⟩,⟨Z2961,Z6402,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z447 65),Z3881,(R Z7663 u110 110),(R u65 Z447 65)⟩,⟨Z1369,(R Z4910 u96 96),Z1369,Z1369⟩,⟨Z2347,(R Z5558 u26 26),Z2347,Z2347⟩,⟨Z3119,Z6710,Z3119,Z3119⟩⟩,⟨⟨(R u108 Z610 108),Z4156,(R (R Z7821 u40 40) u104 104),(R u108 Z610 108)⟩,⟨Z1545,(R (R Z5073 u22 22) u86 86),Z1545,Z1545⟩,⟨(R u113 Z2572 113),(R Z5745 u96 96),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z6866 u40 40) u68 68) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3543,(R Z7168 u110 110),(R u65 Z29 65)⟩,⟨(R u79 Z791 79),Z4490,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1906,(R (R (R Z5336 u22 22) u26 26) u86 86),Z1906,Z1906⟩,⟨(R u63 Z2808 63),(R Z6006 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z282,Z3756,(R (R Z7363 u40 40) u104 104),Z282⟩,⟨(R u88 Z1218 88),Z4763,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2189,(R Z5426 u26 26),Z2189,Z2189⟩,⟨Z3004,(R Z6479 u110 110),Z3004,Z3004⟩⟩,⟨⟨(R u106 Z489 106),(R Z3996 u26 26),(R Z7696 u98 98),(R u106 Z489 106)⟩,⟨Z1404,(R (R Z4946 u22 22) u86 86),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5607 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3177,(R (R Z6752 u68 68) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4264 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1628 u24 24),Z5094,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2634 113),Z5764,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3295 127),(R Z6906 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R Z7229 u82 82),(R u65 Z66 65)⟩,⟨Z934,Z4568,Z934,Z934⟩,⟨Z1934,(R (R Z5354 u22 22) u86 86),Z1934,Z1934⟩,⟨(R u127 Z2852 127),Z6125,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3800,(R Z7452 u98 98),(R u15 Z320 15)⟩,⟨Z1282,(R (R Z4815 u26 26) u96 96),Z1282,Z1282⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5516 u26 26),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3049 127),(R (R Z6554 u98 98) u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4070,(R (R (R Z7734 u40 40) u98 98) u104 104),(R u15 Z513 15)⟩,⟨Z1452,Z4982,Z1452,Z1452⟩,⟨(R u49 Z2514 49),Z5648,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3212,(R (R Z6808 u68 68) u98 98),Z3212,Z3212⟩⟩,⟨⟨Z703,(R (R Z4296 u22 22) u86 86),Z703,Z703⟩,⟨Z1735,(R Z5140 u96 96),Z1735,Z1735⟩,⟨(R u84 Z2683 84),Z5805,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3357,Z6989,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z159,Z3647,(R (R (R Z7253 u82 82) u98 98) u110 110),Z159⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),Z4636,(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨Z1989,(R (R Z5377 u22 22) u86 86),Z1989,Z1989⟩,⟨(R u88 Z2903 88),(R Z6202 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3849,Z7630,(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1336 u82 82),Z4871,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u108 Z2285 108),(R (R Z5538 u26 26) u96 96),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R Z3095 u44 44),(R (R (R Z6639 u40 40) u104 104) u110 110),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z565,Z4112,Z7773,Z565⟩,⟨Z1493,Z5016,Z1493,Z1493⟩,⟨(R u113 Z2537 113),(R Z5720 u96 96),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3241 63),(R (R Z6842 u68 68) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4360,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1809,Z5160,Z1809,Z1809⟩,⟨(R u113 Z2732 113),Z5836,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3432,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3500,(R Z7134 u98 98),(R u1 Z14 1)⟩,⟨(R u15 Z761 15),Z4440,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1880,(R (R Z5317 u22 22) u86 86),Z1880,Z1880⟩,⟨Z2787,(R Z5954 u68 68),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z237 65),Z3704,(R Z7297 u98 98),(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),Z4722,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2108 u42 42),(R (R Z5408 u22 22) u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2987 u26 26),Z6414,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z455,Z3885,(R Z7682 u110 110),Z455⟩,⟨Z1381,Z4917,Z1381,Z1381⟩,⟨Z2356,(R Z5578 u26 26),Z2356,Z2356⟩,⟨(R u63 Z3128 63),(R Z6720 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4176,(R (R Z7830 u40 40) u104 104),(R u15 Z620 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R (R Z5077 u22 22) u86 86) u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2596 49),(R Z5749 u96 96),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3266 63),(R Z6871 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3560,(R (R Z7178 u82 82) u98 98),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4498,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1913,(R (R Z5340 u22 22) u86 86),Z1913,Z1913⟩,⟨(R u63 Z2820 63),Z6030,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z291,Z3761,(R (R Z7381 u40 40) u104 104),Z291⟩,⟨(R Z1256 u26 26),(R (R Z4786 u22 22) u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2211 u44 44),(R Z5455 u96 96),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3009,Z6504,Z3009,Z3009⟩⟩,⟨⟨Z496,Z4012,(R (R Z7705 u40 40) u104 104),Z496⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z4951 u22 22) u86 86),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5615,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3189,(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),Z3189,Z3189⟩⟩,⟨⟨Z669,(R (R (R Z4272 u22 22) u86 86) u96 96),Z669,Z669⟩,⟨Z1659,(R Z5106 u26 26),Z1659,Z1659⟩,⟨Z2647,Z5780,Z2647,Z2647⟩,⟨Z3317,Z6920,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3617,(R Z7236 u82 82),(R u1 Z90 1)⟩,⟨(R Z941 u20 20),Z4576,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1944,(R (R Z5361 u22 22) u86 86),Z1944,Z1944⟩,⟨Z2870,(R (R Z6142 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z335 79),Z3817,Z7567,(R u79 Z335 79)⟩,⟨Z1287,Z4829,Z1287,Z1287⟩,⟨(R u108 Z2273 108),(R Z5522 u26 26),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3057 127),(R (R Z6575 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4078 u96 96),(R Z7745 u98 98),(R u15 Z524 15)⟩,⟨Z1456,Z4987,Z1456,Z1456⟩,⟨(R u113 Z2525 113),(R Z5659 u96 96),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3221,(R (R Z6819 u68 68) u98 98),Z3221,Z3221⟩⟩,⟨⟨Z711,(R (R Z4304 u22 22) u86 86),Z711,Z711⟩,⟨Z1770,(R Z5145 u96 96),Z1770,Z1770⟩,⟨(R u84 Z2689 84),Z5811,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3375,(R Z6998 u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3656,(R (R (R Z7258 u40 40) u82 82) u104 104),(R Z166 u20 20)⟩,⟨(R Z1046 u22 22),Z4676,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2002 u40 40),(R (R Z5381 u22 22) u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2921 49),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z406,Z3861,Z7640,Z406⟩,⟨(R Z1340 u82 82),Z4875,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2295,(R Z5542 u26 26),Z2295,Z2295⟩,⟨(R u108 Z3100 108),(R (R Z6646 u40 40) u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z579,(R (R Z4125 u22 22) u86 86),(R (R Z7781 u40 40) u104 104),Z579⟩,⟨Z1497,Z5024,Z1497,Z1497⟩,⟨(R u49 Z2542 49),(R Z5724 u96 96),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3249 127),(R (R Z6847 u68 68) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4378 u26 26) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1814,Z5164,Z1814,Z1814⟩,⟨(R u113 Z2743 113),Z5857,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3452,(R Z7058 u98 98),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R Z7148 u110 110),(R u65 Z21 65)⟩,⟨(R u15 Z765 15),Z4456,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1893,(R (R (R Z5327 u22 22) u26 26) u86 86),Z1893,Z1893⟩,⟨Z2796,(R Z5979 u68 68),Z2796,Z2796⟩⟩,⟨⟨Z247,Z3722,(R Z7333 u98 98),Z247⟩,⟨(R u88 Z1161 88),Z4733,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2116 106),(R (R Z5413 u22 22) u86 86),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6439,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R Z480 u26 26),Z3934,Z7687,(R Z480 u26 26)⟩,⟨Z1388,(R (R Z4937 u22 22) u86 86),Z1388,Z1388⟩,⟨Z2363,(R Z5587 u96 96),Z2363,Z2363⟩,⟨(R u127 Z3153 127),(R Z6728 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4188,(R Z7849 u110 110),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5082 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2609 49),Z5753,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3270 63),(R Z6882 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3582,(R (R (R Z7195 u40 40) u82 82) u104 104),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4512,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1922,(R (R Z5346 u22 22) u86 86),Z1922,Z1922⟩,⟨(R u127 Z2834 127),(R Z6062 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z297 u86 86),Z3765,(R Z7424 u98 98),(R Z297 u86 86)⟩,⟨Z1262,(R (R Z4790 u22 22) u86 86),Z1262,Z1262⟩,⟨(R u108 Z2218 108),Z5495,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3018,Z6530,Z3018,Z3018⟩⟩,⟨⟨(R u106 Z500 106),Z4036,(R (R (R Z7714 u40 40) u104 104) u110 110),(R u106 Z500 106)⟩,⟨Z1424,(R Z4970 u26 26),Z1424,Z1424⟩,⟨(R Z2477 u44 44),Z5628,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3197,(R (R Z6763 u68 68) u82 82),Z3197,Z3197⟩⟩,⟨⟨Z688,(R (R Z4278 u22 22) u86 86),Z688,Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5112 u26 26),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2669 u20 20),Z5784,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3324,Z6971,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R (R Z7244 u82 82) u110 110),(R u65 Z126 65)⟩,⟨(R u84 Z951 84),Z4588,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1960,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1960,Z1960⟩,⟨(R (R Z2883 u24 24) u40 40),Z6159,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3828,(R (R (R Z7590 u40 40) u98 98) u104 104),(R u79 Z344 79)⟩,⟨Z1320,(R Z4850 u96 96),Z1320,Z1320⟩,⟨(R u108 Z2277 108),(R Z5527 u26 26),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3068,Z6598,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z544 79),Z4088,(R (R (R Z7752 u40 40) u98 98) u104 104),(R u79 Z544 79)⟩,⟨Z1478,(R Z5004 u96 96),Z1478,Z1478⟩,⟨(R u113 Z2529 113),(R Z5708 u96 96),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3227 u110 110),(R (R (R Z6832 u40 40) u68 68) u104 104),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4312 u22 22) u86 86),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1787,Z5151,Z1787,Z1787⟩,⟨Z2694,Z5815,Z2694,Z2694⟩,⟨Z3394,(R (R (R Z7018 u40 40) u104 104) u110 110),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3670,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u1 Z200 1)⟩,⟨(R Z1070 u86 86),Z4688,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2022,(R (R Z5386 u22 22) u86 86),Z2022,Z2022⟩,⟨(R u113 Z2940 113),(R Z6226 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3866,(R (R (R Z7645 u40 40) u98 98) u104 104),(R u1 Z420 1)⟩,⟨Z1345,Z4890,Z1345,Z1345⟩,⟨Z2319,(R Z5547 u26 26),Z2319,Z2319⟩,⟨Z3108,(R (R Z6651 u40 40) u104 104),Z3108,Z3108⟩⟩,⟨⟨(R Z588 u44 44),Z4132,Z7794,(R Z588 u44 44)⟩,⟨Z1504,Z5047,Z1504,Z1504⟩,⟨(R u49 Z2546 49),(R Z5731 u96 96),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3253 127),(R (R Z6852 u68 68) u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4400 u26 26),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1821,Z5183,Z1821,Z1821⟩,⟨Z2753,Z5863,Z2753,Z2753⟩,⟨Z3460,(R Z7103 u110 110),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,Z7119,(R u1 Z4 1)⟩,⟨(R u79 Z752 79),(R Z4420 u26 26),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5188,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2775 u22 22),Z5868,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z213 1),Z3683,(R Z7282 u82 82),(R u1 Z213 1)⟩,⟨Z1129,Z4704,Z1129,Z1129⟩,⟨Z2029,(R (R Z5393 u22 22) u86 86),Z2029,Z2029⟩,⟨(R u113 Z2955 113),(R Z6310 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3878,(R (R Z7653 u40 40) u104 104),(R u65 Z437 65)⟩,⟨Z1361,Z4901,Z1361,Z1361⟩,⟨(R Z2343 u110 110),(R Z5554 u26 26),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u108 Z3114 108),(R Z6698 u110 110),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z603,Z4150,(R Z7813 u110 110),Z603⟩,⟨Z1532,Z5052,Z1532,Z1532⟩,⟨(R u49 Z2551 49),(R Z5742 u96 96),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3258 127),(R Z6860 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3536,(R (R Z7157 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R u79 Z786 79),(R Z4470 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1900,(R (R (R Z5332 u22 22) u26 26) u86 86),Z1900,Z1900⟩,⟨(R Z2804 u86 86),(R Z5998 u68 68),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R Z273 u22 22),Z3742,(R (R (R Z7355 u40 40) u98 98) u104 104),(R Z273 u22 22)⟩,⟨Z1181,(R (R Z4752 u22 22) u86 86),Z1181,Z1181⟩,⟨(R u106 Z2172 106),(R (R Z5420 u26 26) u96 96),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3001 106),(R (R Z6466 u40 40) u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z3986 u22 22) u86 86),(R (R Z7693 u98 98) u110 110),(R (R Z485 u26 26) u42 42)⟩,⟨Z1394,(R (R Z4942 u22 22) u86 86),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5604 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3165 127),(R (R Z6744 u68 68) u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4259 u22 22) u26 26) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5087 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2624 113),Z5759,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3291 127),(R (R Z6894 u40 40) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,(R Z7224 u82 82),(R u1 Z43 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4548 u96 96),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1931,(R (R Z5351 u22 22) u86 86),Z1931,Z1931⟩,⟨(R u127 Z2847 127),Z6098,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3793,(R (R (R Z7446 u40 40) u98 98) u104 104),(R u15 Z309 15)⟩,⟨Z1273,(R (R Z4796 u22 22) u86 86),Z1273,Z1273⟩,⟨Z2229,(R (R Z5510 u26 26) u96 96),Z2229,Z2229⟩,⟨(R u63 Z3036 63),(R (R (R Z6543 u40 40) u98 98) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4058 u22 22) u86 86),(R Z7727 u110 110),(R u106 Z505 106)⟩,⟨(R u84 Z1440 84),(R Z4977 u26 26),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2509 49),Z5644,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3203,(R (R Z6783 u68 68) u98 98),Z3203,Z3203⟩⟩,⟨⟨Z694,(R (R Z4290 u22 22) u86 86),Z694,Z694⟩,⟨Z1725,Z5128,Z1725,Z1725⟩,⟨Z2679,Z5791,Z2679,Z2679⟩,⟨Z3351,(R Z6982 u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3641,(R (R Z7249 u82 82) u98 98),(R Z139 u68 68)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4628,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R Z1975 u98 98) u110 110),(R (R (R Z5372 u22 22) u86 86) u96 96),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u88 Z2892 88),(R Z6186 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z375 u40 40),Z3842,(R (R Z7615 u40 40) u104 104),(R Z375 u40 40)⟩,⟨Z1330,Z4865,Z1330,Z1330⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z5534 u26 26) u96 96),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3086,(R (R Z6631 u40 40) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z556 79),Z4106,(R (R Z7765 u98 98) u110 110),(R u79 Z556 79)⟩,⟨Z1483,(R Z5011 u96 96),Z1483,Z1483⟩,⟨(R u113 Z2534 113),(R Z5714 u96 96),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3234 63),(R (R Z6839 u68 68) u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4336,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1798,Z5156,Z1798,Z1798⟩,⟨(R u49 Z2719 49),Z5833,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3417,(R Z7042 u82 82),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R Z7124 u110 110),(R u1 Z9 1)⟩,⟨Z758,(R Z4428 u96 96),Z758,Z758⟩,⟨Z1873,Z5192,Z1873,Z1873⟩,⟨(R Z2779 u22 22),Z5872,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z227 65),Z3697,(R Z7290 u82 82),(R u65 Z227 65)⟩,⟨(R Z1150 u24 24),Z4715,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2104 u42 42),(R (R Z5405 u22 22) u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2965,Z6406,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),Z3882,(R (R (R Z7669 u40 40) u104 104) u110 110),(R u65 Z449 65)⟩,⟨Z1370,Z4911,Z1370,Z1370⟩,⟨Z2350,(R Z5573 u26 26),Z2350,Z2350⟩,⟨Z3124,(R Z6713 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R Z612 u68 68),Z4160,(R (R (R Z7827 u40 40) u104 104) u110 110),(R Z612 u68 68)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R (R Z5074 u22 22) u26 26) u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R (R Z2593 u82 82) u98 98),(R Z5746 u96 96),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨(R u127 Z3263 127),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3553,Z7170,(R u65 Z30 65)⟩,⟨(R u79 Z793 79),Z4492,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1907,(R (R (R Z5337 u22 22) u26 26) u86 86),Z1907,Z1907⟩,⟨(R u63 Z2811 63),(R Z6018 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z284,Z3758,(R (R Z7370 u40 40) u104 104),Z284⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4764,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2203,(R Z5427 u26 26),Z2203,Z2203⟩,⟨Z3006,Z6482,Z3006,Z3006⟩⟩,⟨⟨Z491,Z4000,(R (R Z7698 u40 40) u104 104),Z491⟩,⟨Z1413,(R (R Z4948 u22 22) u86 86),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5608,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3182,(R (R Z6753 u68 68) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4266 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1629,(R Z5102 u26 26),Z1629,Z1629⟩,⟨(R u113 Z2635 113),Z5765,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3296 127),(R (R Z6907 u82 82) u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),Z3614,(R (R (R Z7231 u40 40) u82 82) u104 104),(R (R (R Z87 u68 68) u82 82) u98 98)⟩,⟨Z935,Z4570,Z935,Z935⟩,⟨Z1941,(R (R Z5355 u22 22) u86 86),Z1941,Z1941⟩,⟨Z2855,(R Z6130 u98 98),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z328 79),Z3810,(R (R (R Z7470 u40 40) u104 104) u110 110),(R u79 Z328 79)⟩,⟨Z1283,(R Z4816 u26 26),Z1283,Z1283⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5517 u26 26),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3050 127),(R Z6558 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4072,(R Z7739 u98 98),(R u15 Z517 15)⟩,⟨Z1453,Z4983,Z1453,Z1453⟩,⟨(R u49 Z2515 49),Z5649,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3214,(R (R (R Z6811 u40 40) u68 68) u104 104),Z3214,Z3214⟩⟩,⟨⟨Z705,(R (R Z4298 u22 22) u86 86),Z705,Z705⟩,⟨(R Z1736 u42 42),(R Z5142 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2685,Z5807,Z2685,Z2685⟩,⟨Z3359,Z6990,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3649,(R (R Z7254 u82 82) u98 98),(R Z162 u20 20)⟩,⟨Z1023,Z4640,Z1023,Z1023⟩,⟨Z1990,(R (R Z5378 u22 22) u86 86),Z1990,Z1990⟩,⟨(R Z2906 u104 104),(R (R (R Z6205 u40 40) u82 82) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u88 Z382 88),Z3854,(R Z7633 u98 98),(R u88 Z382 88)⟩,⟨Z1337,Z4872,Z1337,Z1337⟩,⟨(R u108 Z2286 108),(R (R Z5539 u26 26) u96 96),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R Z3096 u44 44),(R (R (R Z6640 u40 40) u104 104) u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z567,Z4114,(R (R (R Z7778 u40 40) u104 104) u110 110),Z567⟩,⟨Z1494,Z5017,Z1494,Z1494⟩,⟨(R u113 Z2538 113),(R Z5721 u96 96),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3244 63),(R (R (R Z6844 u68 68) u98 98) u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4364,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1811,Z5161,Z1811,Z1811⟩,⟨(R u113 Z2733 113),Z5853,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3434,(R Z7047 u82 82),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R Z7135 u98 98),(R u1 Z18 1)⟩,⟨(R u15 Z762 15),Z4446,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1885,(R (R Z5321 u22 22) u86 86),Z1885,Z1885⟩,⟨Z2790,(R Z5959 u68 68),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z238 65),Z3716,(R (R Z7300 u40 40) u104 104),(R u65 Z238 65)⟩,⟨(R u88 Z1156 88),Z4724,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2110 106),(R (R Z5409 u22 22) u86 86),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z6422 u40 40) u104 104),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z459,Z3886,(R Z7683 u110 110),Z459⟩,⟨Z1382,Z4918,Z1382,Z1382⟩,⟨Z2357,(R Z5580 u26 26),Z2357,Z2357⟩,⟨(R u63 Z3140 63),(R (R Z6721 u68 68) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4178,(R (R Z7831 u40 40) u104 104),(R u15 Z621 15)⟩,⟨(R Z1551 u86 86),(R (R Z5078 u22 22) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2597 49),(R Z5750 u96 96),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3267 63),(R (R Z6878 u68 68) u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z35,Z3572,(R (R (R Z7181 u40 40) u82 82) u104 104),Z35⟩,⟨(R u49 (R u1 Z830 1) 49),Z4500,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1918,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1918,Z1918⟩,⟨(R u63 Z2824 63),Z6050,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3762,(R (R Z7382 u40 40) u104 104),(R Z294 u86 86)⟩,⟨(R Z1257 u26 26),(R (R Z4787 u22 22) u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2212 u44 44),(R Z5460 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u106 Z3010 106),(R (R Z6506 u40 40) u104 104),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z497,Z4020,(R Z7708 u110 110),Z497⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z4966 u26 26),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2454,Z5619,Z2454,Z2454⟩,⟨Z3194,(R (R Z6758 u68 68) u82 82),Z3194,Z3194⟩⟩,⟨⟨Z671,(R (R Z4274 u22 22) u86 86),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5109 u26 26),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2652,Z5781,Z2652,Z2652⟩,⟨Z3318,Z6921,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R Z7237 u82 82),(R u1 Z91 1)⟩,⟨(R u84 Z948 84),Z4580,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1946 u40 40),(R (R Z5362 u22 22) u86 86),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2880 u40 40),(R (R Z6143 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3820,(R (R Z7571 u40 40) u104 104),(R u79 Z340 79)⟩,⟨Z1315,Z4830,Z1315,Z1315⟩,⟨(R u108 Z2274 108),(R Z5523 u26 26),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3061 127),Z6578,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4080 u96 96),(R (R (R Z7748 u40 40) u98 98) u104 104),(R u15 Z531 15)⟩,⟨Z1465,Z4988,Z1465,Z1465⟩,⟨(R u113 Z2526 113),Z5668,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3224 u110 110),(R (R (R Z6822 u40 40) u68 68) u104 104),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z714,(R (R Z4306 u22 22) u86 86),Z714,Z714⟩,⟨Z1773,(R Z5146 u96 96),Z1773,Z1773⟩,⟨(R u84 Z2691 84),Z5812,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3378,(R (R Z7002 u40 40) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3658,(R (R (R Z7265 u40 40) u82 82) u104 104),(R Z167 u20 20)⟩,⟨(R Z1048 u22 22),Z4679,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2015,(R (R Z5382 u22 22) u86 86),Z2015,Z2015⟩,⟨(R u49 Z2927 49),(R Z6210 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3862,Z7641,(R u1 Z411 1)⟩,⟨Z1341,Z4878,Z1341,Z1341⟩,⟨Z2300,(R Z5543 u26 26),Z2300,Z2300⟩,⟨Z3101,(R (R Z6647 u40 40) u104 104),Z3101,Z3101⟩⟩,⟨⟨Z582,(R (R Z4126 u22 22) u86 86),Z7784,Z582⟩,⟨Z1499,Z5026,Z1499,Z1499⟩,⟨(R u49 Z2543 49),(R Z5726 u96 96),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3250 127),(R Z6848 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4380 u26 26) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1815,Z5178,Z1815,Z1815⟩,⟨(R u113 Z2744 113),Z5858,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3454,(R (R Z7061 u40 40) u104 104),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,Z7150,(R u65 Z22 65)⟩,⟨(R u15 Z766 15),Z4460,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1894,(R (R (R Z5328 u22 22) u26 26) u86 86),Z1894,Z1894⟩,⟨Z2800,(R Z5982 u68 68),Z2800,Z2800⟩⟩,⟨⟨Z262,Z3724,(R (R Z7336 u40 40) u104 104),Z262⟩,⟨(R u88 Z1162 88),(R (R Z4735 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2119 106),(R (R Z5414 u22 22) u86 86),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z2992,Z6442,Z2992,Z2992⟩⟩,⟨⟨(R Z481 u42 42),Z3942,(R Z7688 u98 98),(R Z481 u42 42)⟩,⟨Z1389,(R (R (R Z4938 u22 22) u26 26) u86 86),Z1389,Z1389⟩,⟨Z2364,(R Z5598 u96 96),Z2364,Z2364⟩,⟨(R u127 Z3154 127),(R (R Z6731 u68 68) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4254 u22 22) u86 86),Z7852,(R u15 Z633 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5083 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),Z5755,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3271 63),(R Z6884 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,(R Z7216 u82 82),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4514 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,(R (R Z5347 u22 22) u86 86),Z1923,Z1923⟩,⟨(R u127 Z2837 127),(R (R Z6074 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z298 u86 86),Z3767,(R (R Z7427 u40 40) u104 104),(R Z298 u86 86)⟩,⟨Z1264,(R (R Z4791 u22 22) u86 86),Z1264,Z1264⟩,⟨(R u108 Z2219 108),Z5503,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3019 63),(R Z6534 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4040,(R (R Z7715 u40 40) u104 104),(R u106 Z501 106)⟩,⟨(R u84 Z1428 84),(R Z4971 u26 26),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2478 u40 40),Z5630,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3198,(R (R Z6769 u68 68) u98 98),Z3198,Z3198⟩⟩,⟨⟨Z689,(R (R Z4279 u22 22) u86 86),Z689,Z689⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5116 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2670 u20 20),Z5785,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3325,(R Z6972 u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R Z7245 u82 82),(R u65 Z127 65)⟩,⟨(R u84 Z952 84),Z4592,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u110 110),(R (R (R Z5367 u22 22) u86 86) u96 96),(R (R (R Z1971 u98 98) u104 104) u110 110),(R (R (R Z1971 u98 98) u104 104) u110 110)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6162,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3829,(R (R Z7593 u98 98) u110 110),(R u79 Z346 79)⟩,⟨Z1321,(R Z4855 u96 96),Z1321,Z1321⟩,⟨(R u108 Z2278 108),(R Z5528 u26 26),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3071,(R (R Z6603 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z545 79),Z4092,(R (R (R Z7753 u40 40) u98 98) u104 104),(R u79 Z545 79)⟩,⟨Z1479,(R Z5007 u96 96),Z1479,Z1479⟩,⟨(R u113 Z2530 113),(R Z5709 u96 96),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3228 u110 110),(R Z6833 u68 68),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4316 u26 26),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1788,Z5152,Z1788,Z1788⟩,⟨Z2700,Z5816,Z2700,Z2700⟩,⟨Z3395,(R (R Z7019 u40 40) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3672,(R (R (R (R Z7274 u40 40) u82 82) u104 104) u110 110),(R u1 Z201 1)⟩,⟨(R Z1071 u86 86),Z4692,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2024 u104 104),(R (R Z5387 u22 22) u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2943 113),(R Z6230 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3868,(R (R Z7648 u98 98) u110 110),(R u1 Z423 1)⟩,⟨Z1349,Z4894,Z1349,Z1349⟩,⟨Z2338,(R Z5548 u26 26),Z2338,Z2338⟩,⟨(R u108 Z3109 108),(R Z6658 u110 110),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4136 u26 26),Z7795,(R Z590 u44 44)⟩,⟨Z1510,Z5048,Z1510,Z1510⟩,⟨(R u49 Z2547 49),(R Z5738 u96 96),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3254 127),(R Z6854 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4404 u26 26),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1822,Z5184,Z1822,Z1822⟩,⟨Z2755,Z5864,Z2755,Z2755⟩,⟨Z3463,Z7107,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,Z7120,(R u1 Z5 1)⟩,⟨(R u79 Z753 79),Z4422,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u108 Z1852 108),Z5189,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2776 u22 22),Z5869,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z221 65),Z3684,(R (R Z7287 u82 82) u110 110),(R u65 Z221 65)⟩,⟨Z1141,Z4708,Z1141,Z1141⟩,⟨Z2083,(R (R Z5395 u22 22) u86 86),Z2083,Z2083⟩,⟨(R u113 Z2956 113),Z6314,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3879,(R Z7656 u110 110),(R u65 Z440 65)⟩,⟨Z1364,(R (R Z4905 u22 22) u86 86),Z1364,Z1364⟩,⟨(R Z2344 u110 110),(R Z5555 u26 26),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u108 Z3116 108),Z6702,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z604 108),Z4152,Z7815,(R u108 Z604 108)⟩,⟨Z1533,Z5053,Z1533,Z1533⟩,⟨(R u113 Z2568 113),(R Z5743 u96 96),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3259 127),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3539,(R Z7159 u110 110),(R u65 Z27 65)⟩,⟨(R u79 Z788 79),Z4476,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1901,(R (R (R Z5334 u22 22) u26 26) u86 86),Z1901,Z1901⟩,⟨(R Z2805 u86 86),(R (R (R Z6002 u40 40) u68 68) u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z275,Z3745,(R Z7359 u98 98),Z275⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4757 u96 96),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5421 u26 26),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3002,(R (R Z6467 u40 40) u104 104),Z3002,Z3002⟩⟩,⟨⟨Z486,(R (R Z3988 u22 22) u86 86),(R Z7694 u98 98),Z486⟩,⟨Z1400,(R (R Z4943 u22 22) u86 86),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5605 u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3166 127),(R Z6746 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4260 u22 22) u26 26) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5091 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),Z5760,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3292 127),Z6898,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3601,(R Z7227 u82 82),(R u1 Z44 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4556,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1932,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1932,Z1932⟩,⟨(R u127 Z2849 127),(R Z6102 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3794,(R Z7447 u98 98),(R u15 Z315 15)⟩,⟨Z1274,(R (R Z4797 u22 22) u86 86),Z1274,Z1274⟩,⟨Z2235,(R Z5511 u26 26),Z2235,Z2235⟩,⟨(R u63 Z3037 63),(R (R (R Z6544 u40 40) u98 98) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z506,(R (R Z4060 u22 22) u86 86),Z7730,Z506⟩,⟨(R Z1443 u96 96),(R Z4980 u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2510 49),Z5645,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3208,(R (R (R Z6786 u40 40) u68 68) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z695,(R (R Z4292 u22 22) u86 86),Z695,Z695⟩,⟨(R Z1733 u42 42),(R Z5138 u96 96),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u84 Z2680 84),Z5792,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3352,Z6984,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z146,Z3642,(R (R (R (R Z7250 u40 40) u82 82) u98 98) u104 104),Z146⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4632,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u110 110),(R (R Z5373 u22 22) u86 86),(R (R (R Z1976 u98 98) u104 104) u110 110),(R (R (R Z1976 u98 98) u104 104) u110 110)⟩,⟨(R u88 Z2898 88),(R (R Z6194 u82 82) u98 98),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3847,(R (R Z7616 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨Z1333,Z4866,Z1333,Z1333⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z5536 u26 26) u96 96),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R Z3092 u44 44),(R (R Z6632 u40 40) u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4107,(R Z7766 u98 98),(R u79 Z557 79)⟩,⟨Z1490,Z5012,Z1490,Z1490⟩,⟨(R u113 Z2535 113),(R Z5715 u96 96),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3235 63),(R (R Z6840 u68 68) u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4340,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1801,Z5157,Z1801,Z1801⟩,⟨(R u113 Z2727 113),Z5834,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3418,(R (R Z7043 u82 82) u98 98),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3496,(R (R (R Z7130 u40 40) u98 98) u104 104),(R u1 Z11 1)⟩,⟨(R u15 Z759 15),Z4432,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1874,(R (R (R Z5313 u22 22) u26 26) u86 86),Z1874,Z1874⟩,⟨Z2781,(R Z5887 u82 82),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z232 65),Z3699,(R Z7291 u82 82),(R u65 Z232 65)⟩,⟨(R Z1151 u24 24),Z4716,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2105 u42 42),(R (R Z5406 u22 22) u86 86),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2966,(R Z6410 u98 98),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z450 65),Z3883,(R (R Z7670 u40 40) u104 104),(R u65 Z450 65)⟩,⟨Z1371,Z4912,Z1371,Z1371⟩,⟨Z2351,(R Z5576 u26 26),Z2351,Z2351⟩,⟨(R u63 Z3125 63),(R (R Z6714 u68 68) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z618,Z4168,(R (R (R Z7828 u40 40) u104 104) u110 110),Z618⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5075 u22 22) u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2594,(R Z5747 u96 96),Z2594,Z2594⟩,⟨Z3264,(R (R (R Z6868 u40 40) u68 68) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3557,(R Z7176 u82 82),(R u65 Z31 65)⟩,⟨(R Z810 u96 96),Z4494,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1911,(R (R (R Z5338 u22 22) u26 26) u86 86),Z1911,Z1911⟩,⟨(R u63 Z2814 63),(R Z6022 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z286,Z3759,(R (R Z7377 u40 40) u104 104),Z286⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4767,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2204,Z5449,Z2204,Z2204⟩,⟨(R u106 Z3007 106),Z6490,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u106 Z492 106),Z4002,Z7702,(R u106 Z492 106)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z4949 u22 22) u86 86),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5611,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3183,(R (R (R Z6754 u68 68) u82 82) u98 98),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4268 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),(R (R Z5104 u26 26) u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2636 113),Z5775,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3298 127),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z88,Z3615,(R (R Z7234 u82 82) u110 110),Z88⟩,⟨(R Z938 u20 20),Z4572,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1942,(R (R Z5359 u22 22) u86 86),Z1942,Z1942⟩,⟨Z2859,(R Z6131 u98 98),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z331 79),Z3813,(R (R Z7471 u40 40) u104 104),(R u79 Z331 79)⟩,⟨Z1285,(R Z4820 u26 26),Z1285,Z1285⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5518 u26 26),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3051 127),(R Z6562 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4074,(R Z7740 u98 98),(R u15 Z518 15)⟩,⟨Z1454,Z4985,Z1454,Z1454⟩,⟨(R u49 Z2518 49),Z5650,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3216,(R Z6816 u68 68),Z3216,Z3216⟩⟩,⟨⟨Z708,(R (R Z4300 u22 22) u86 86),Z708,Z708⟩,⟨(R Z1737 u42 42),(R Z5143 u96 96),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u84 Z2686 84),Z5809,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3372,(R (R (R Z6994 u40 40) u98 98) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3651,(R (R Z7255 u82 82) u98 98),(R Z164 u20 20)⟩,⟨Z1038,Z4644,Z1038,Z1038⟩,⟨(R Z1998 u40 40),(R (R Z5379 u22 22) u86 86),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2912,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u88 Z393 88),Z3858,(R (R Z7636 u40 40) u104 104),(R u88 Z393 88)⟩,⟨(R Z1338 u82 82),Z4873,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u108 Z2288 108),(R (R Z5540 u26 26) u96 96),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R Z3097 u44 44),(R (R Z6642 u40 40) u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z573,Z4116,(R (R Z7779 u40 40) u104 104),Z573⟩,⟨Z1495,Z5019,Z1495,Z1495⟩,⟨(R u113 Z2540 113),(R Z5722 u96 96),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3247 63),(R (R Z6845 u68 68) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4368,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1812,Z5162,Z1812,Z1812⟩,⟨(R u113 Z2738 113),Z5854,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3437,(R (R Z7049 u82 82) u110 110),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R (R Z7138 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),Z4448,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1886,(R (R Z5323 u22 22) u86 86),Z1886,Z1886⟩,⟨Z2791,(R (R Z5962 u68 68) u82 82),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z239 65),Z3719,(R (R Z7325 u40 40) u104 104),(R u65 Z239 65)⟩,⟨(R u88 Z1158 88),Z4728,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2113 106),(R (R Z5411 u22 22) u86 86),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6426,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z460,(R (R Z3911 u22 22) u86 86),(R Z7684 u110 110),Z460⟩,⟨Z1383,Z4919,Z1383,Z1383⟩,⟨Z2358,(R Z5581 u26 26),Z2358,Z2358⟩,⟨(R u127 Z3151 127),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4180,(R (R Z7832 u40 40) u104 104),(R u15 Z622 15)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5079 u22 22) u86 86),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2598 49),(R Z5751 u96 96),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3268 63),(R (R Z6879 u68 68) u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R (R Z7184 u82 82) u110 110),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4504,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1919,(R (R Z5342 u22 22) u86 86),Z1919,Z1919⟩,⟨(R u63 Z2826 63),Z6054,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z295,Z3763,(R Z7413 u98 98),Z295⟩,⟨(R Z1259 u26 26),(R (R (R Z4788 u22 22) u86 86) u96 96),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2214 u44 44),(R Z5463 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u106 Z3011 106),Z6512,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u106 Z498 106),Z4028,Z7710,(R u106 Z498 106)⟩,⟨(R u84 Z1422 84),(R (R Z4968 u26 26) u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2475 u40 40) u44 44),Z5623,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3195,(R (R (R Z6760 u68 68) u82 82) u110 110),Z3195,Z3195⟩⟩,⟨⟨Z677,(R (R Z4276 u22 22) u86 86),Z677,Z677⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5110 u26 26),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2658,Z5782,Z2658,Z2658⟩,⟨Z3319,(R (R Z6925 u40 40) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R (R Z7238 u82 82) u98 98),(R u1 Z92 1)⟩,⟨(R u84 Z949 84),Z4584,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z1947 u40 40),(R (R (R Z5363 u22 22) u86 86) u96 96),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2881 u24 24),(R (R Z6144 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),Z3823,Z7585,(R u79 Z341 79)⟩,⟨Z1317,Z4834,Z1317,Z1317⟩,⟨(R u108 Z2275 108),(R Z5524 u26 26),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3062 127),Z6590,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4084,(R (R (R (R Z7750 u40 40) u98 98) u104 104) u110 110),(R u79 Z539 79)⟩,⟨Z1470,(R Z5002 u96 96),Z1470,Z1470⟩,⟨(R u113 Z2527 113),Z5671,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3225,(R (R Z6829 u68 68) u98 98),Z3225,Z3225⟩⟩,⟨⟨Z718,(R (R Z4308 u22 22) u86 86),Z718,Z718⟩,⟨Z1774,(R Z5147 u96 96),Z1774,Z1774⟩,⟨(R u84 Z2692 84),Z5813,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3380,(R (R Z7009 u40 40) u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z194,Z3661,(R (R Z7268 u82 82) u110 110),Z194⟩,⟨Z1063,Z4680,Z1063,Z1063⟩,⟨Z2016,(R (R Z5384 u22 22) u86 86),Z2016,Z2016⟩,⟨(R u49 Z2930 49),(R (R Z6218 u82 82) u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3863,Z7642,(R u1 Z414 1)⟩,⟨Z1343,Z4879,Z1343,Z1343⟩,⟨Z2313,(R Z5545 u26 26),Z2313,Z2313⟩,⟨(R u108 Z3105 108),(R (R Z6648 u40 40) u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z586,(R (R Z4127 u22 22) u86 86),(R Z7791 u110 110),Z586⟩,⟨Z1500,Z5027,Z1500,Z1500⟩,⟨(R u49 Z2544 49),(R Z5728 u96 96),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3251 127),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4384 u26 26),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1817,Z5179,Z1817,Z1817⟩,⟨(R u113 Z2745 113),Z5859,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3456,Z7066,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R (R (R Z7154 u40 40) u104 104) u110 110),(R u65 Z23 65)⟩,⟨(R u15 Z767 15),Z4462,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1896,(R (R (R (R Z5329 u22 22) u26 26) u86 86) u96 96),Z1896,Z1896⟩,⟨(R Z2801 u86 86),(R Z5983 u68 68),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z270 u22 22),Z3733,(R Z7343 u98 98),(R Z270 u22 22)⟩,⟨(R u88 Z1165 88),(R Z4737 u26 26),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2135,(R (R Z5415 u22 22) u86 86),Z2135,Z2135⟩,⟨Z2995,Z6446,Z2995,Z2995⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z3958,(R Z7689 u98 98),(R (R Z482 u26 26) u42 42)⟩,⟨Z1390,(R (R Z4939 u22 22) u86 86),Z1390,Z1390⟩,⟨Z2368,(R Z5599 u96 96),Z2368,Z2368⟩,⟨(R u127 Z3162 127),(R Z6737 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4256 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5084 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2621 113),Z5756,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3272 63),Z6885,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R (R Z7217 u82 82) u98 98),(R u1 Z40 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4534 u96 96),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1924,(R (R Z5348 u22 22) u86 86),Z1924,Z1924⟩,⟨(R u127 Z2840 127),(R (R Z6075 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z299 u86 86),Z3769,(R Z7434 u98 98),(R Z299 u86 86)⟩,⟨Z1265,(R (R Z4793 u22 22) u86 86),Z1265,Z1265⟩,⟨(R u108 Z2223 108),Z5504,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3024 63),(R Z6538 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z502,Z4044,(R (R Z7716 u40 40) u104 104),Z502⟩,⟨(R u84 Z1429 84),(R Z4974 u26 26),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2479 u40 40) u44 44),Z5639,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3199,(R Z6773 u68 68),Z3199,Z3199⟩⟩,⟨⟨Z690,(R (R Z4280 u22 22) u86 86),Z690,Z690⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5118,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2671 u20 20),Z5786,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3326,Z6974,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R Z7246 u82 82),(R u65 Z128 65)⟩,⟨(R u84 Z953 84),Z4600,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R (R (R Z1972 u98 98) u104 104) u110 110),(R (R (R Z5369 u22 22) u86 86) u96 96),(R (R (R Z1972 u98 98) u104 104) u110 110),(R (R (R Z1972 u98 98) u104 104) u110 110)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6166,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z349,Z3830,(R Z7594 u98 98),Z349⟩,⟨Z1324,Z4859,Z1324,Z1324⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5529 u26 26),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3075,(R (R Z6604 u40 40) u104 104),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z550 79),Z4098,(R (R Z7755 u98 98) u110 110),(R u79 Z550 79)⟩,⟨Z1480,(R Z5008 u96 96),Z1480,Z1480⟩,⟨(R u113 Z2531 113),(R Z5711 u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3229 u110 110),(R (R Z6835 u68 68) u110 110),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R Z722 u110 110),Z4320,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1789,Z5153,Z1789,Z1789⟩,⟨(R u49 Z2701 49),Z5824,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3397,(R (R Z7020 u40 40) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3675,(R (R (R Z7275 u40 40) u82 82) u104 104),(R u1 Z206 1)⟩,⟨(R Z1072 u86 86),Z4696,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2025 u104 104),(R (R Z5388 u22 22) u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z6265 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3873,(R Z7649 u98 98),(R u1 Z424 1)⟩,⟨Z1350,Z4897,Z1350,Z1350⟩,⟨Z2339,(R Z5550 u26 26),Z2339,Z2339⟩,⟨Z3110,Z6662,Z3110,Z3110⟩⟩,⟨⟨Z594,Z4140,(R (R (R Z7799 u40 40) u104 104) u110 110),Z594⟩,⟨Z1516,Z5049,Z1516,Z1516⟩,⟨(R u49 Z2548 49),(R Z5739 u96 96),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3255 127),(R Z6855 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4406 u26 26),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1828,Z5185,Z1828,Z1828⟩,⟨Z2761,Z5865,Z2761,Z2761⟩,⟨Z3464,(R (R Z7111 u40 40) u104 104),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,(R (R Z7121 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z754 79),Z4424,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z5190,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨(R Z2777 u22 22),Z5870,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z225 65),Z3686,(R (R Z7288 u82 82) u110 110),(R u65 Z225 65)⟩,⟨Z1142,Z4710,Z1142,Z1142⟩,⟨Z2095,(R (R Z5396 u22 22) u86 86),Z2095,Z2095⟩,⟨(R u113 Z2958 113),(R (R Z6323 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3880,(R (R Z7660 u40 40) u104 104),(R u65 Z446 65)⟩,⟨Z1366,Z4908,Z1366,Z1366⟩,⟨(R Z2345 u110 110),(R Z5556 u26 26),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u108 Z3117 108),Z6706,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 Z607 108),Z4154,(R (R (R Z7819 u40 40) u104 104) u110 110),(R u108 Z607 108)⟩,⟨Z1536,Z5054,Z1536,Z1536⟩,⟨(R u113 Z2569 113),(R Z5744 u96 96),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3260 127),(R (R (R (R Z6865 u40 40) u68 68) u104 104) u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3542,(R Z7167 u110 110),(R u65 Z28 65)⟩,⟨(R u79 Z789 79),Z4484,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1905,(R (R (R Z5335 u22 22) u26 26) u86 86),Z1905,Z1905⟩,⟨Z2806,(R (R (R Z6003 u40 40) u68 68) u104 104),Z2806,Z2806⟩⟩,⟨⟨Z277,Z3746,(R Z7360 u98 98),Z277⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4759,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u110 110),(R Z5422 u26 26),(R (R u106 (R Z2187 u98 98) 106) u110 110),(R (R u106 (R Z2187 u98 98) 106) u110 110)⟩,⟨(R u106 Z3003 106),Z6470,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z488,Z3992,(R Z7695 u98 98),Z488⟩,⟨Z1401,(R (R Z4944 u22 22) u86 86),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5606 u96 96),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3175,(R (R Z6748 u68 68) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4262 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1627 u24 24),Z5093,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2633 113),Z5762,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3293 127),(R Z6905 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3602,(R (R Z7228 u82 82) u98 98),(R u1 Z45 1)⟩,⟨Z917,Z4560,Z917,Z917⟩,⟨Z1933,(R (R Z5353 u22 22) u86 86),Z1933,Z1933⟩,⟨(R u127 Z2850 127),Z6118,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3799,(R Z7450 u98 98),(R u15 Z318 15)⟩,⟨Z1277,(R (R Z4798 u22 22) u86 86),Z1277,Z1277⟩,⟨Z2241,(R Z5512 u26 26),Z2241,Z2241⟩,⟨(R u127 Z3045 127),(R Z6546 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z512,(R Z4068 u26 26),(R Z7733 u98 98),Z512⟩,⟨Z1447,Z4981,Z1447,Z1447⟩,⟨(R u49 Z2511 49),Z5647,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3210,(R Z6807 u68 68),Z3210,Z3210⟩⟩,⟨⟨Z702,(R (R Z4294 u22 22) u86 86),Z702,Z702⟩,⟨(R Z1734 u42 42),(R Z5139 u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u84 Z2682 84),Z5802,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3355,(R (R Z6985 u40 40) u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z152,Z3644,(R (R Z7251 u82 82) u98 98),Z152⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4635,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1977,(R (R Z5374 u22 22) u86 86),Z1977,Z1977⟩,⟨(R u88 Z2900 88),(R Z6198 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3848,(R (R Z7617 u40 40) u104 104),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1335 u82 82),Z4870,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z5537 u26 26) u96 96),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R Z3094 u44 44),(R (R (R Z6638 u40 40) u104 104) u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z562,Z4108,(R Z7767 u98 98),Z562⟩,⟨Z1491,Z5015,Z1491,Z1491⟩,⟨(R u113 Z2536 113),(R Z5716 u96 96),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3238 63),(R (R (R (R Z6841 u40 40) u68 68) u98 98) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4356,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,Z5159,Z1808,Z1808⟩,⟨(R u113 Z2731 113),Z5835,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3420,(R Z7045 u82 82),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,(R (R Z7133 u98 98) u110 110),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),Z4436,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1879,(R (R (R Z5316 u22 22) u86 86) u96 96),Z1879,Z1879⟩,⟨Z2782,Z5943,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z233 65),Z3703,Z7296,(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),Z4720,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2107 u42 42),(R (R Z5407 u22 22) u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2986 u42 42),(R Z6411 u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z452 65),Z3884,(R (R Z7671 u40 40) u104 104),(R u65 Z452 65)⟩,⟨Z1377,Z4916,Z1377,Z1377⟩,⟨Z2352,(R Z5577 u26 26),Z2352,Z2352⟩,⟨(R u63 Z3127 63),(R Z6719 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4172,(R (R (R Z7829 u40 40) u104 104) u110 110),(R u15 Z619 15)⟩,⟨(R Z1549 u96 96),(R (R Z5076 u22 22) u86 86),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2595 49),(R Z5748 u96 96),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3265 63),(R (R Z6870 u68 68) u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3559,(R Z7177 u82 82),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4496,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1912,(R (R (R Z5339 u22 22) u26 26) u86 86),Z1912,Z1912⟩,⟨(R u63 Z2815 63),(R Z6026 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z288,Z3760,(R (R Z7380 u40 40) u104 104),Z288⟩,⟨Z1235,(R (R (R Z4785 u22 22) u26 26) u86 86),Z1235,Z1235⟩,⟨(R Z2210 u44 44),(R Z5454 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u106 Z3008 106),(R Z6494 u98 98),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u106 Z495 106),Z4004,Z7703,(R u106 Z495 106)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z4950 u22 22) u86 86),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5614,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3188,(R (R Z6755 u68 68) u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4270 u22 22) u86 86) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),(R Z5105 u26 26),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2645,Z5779,Z2645,Z2645⟩,⟨(R Z3316 u96 96),(R Z6916 u82 82),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R Z7235 u82 82),(R u1 Z89 1)⟩,⟨(R Z940 u20 20),Z4575,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1943,(R (R Z5360 u22 22) u86 86),Z1943,Z1943⟩,⟨Z2860,Z6138,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z334 79),Z3816,(R (R Z7472 u40 40) u104 104),(R u79 Z334 79)⟩,⟨Z1286,(R Z4822 u26 26),Z1286,Z1286⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5519 u26 26),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3056 127),(R Z6566 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4076,(R (R (R Z7741 u40 40) u98 98) u104 104),(R u15 Z519 15)⟩,⟨Z1455,Z4986,Z1455,Z1455⟩,⟨(R u49 Z2524 49),(R Z5653 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3218,(R Z6818 u68 68),Z3218,Z3218⟩⟩,⟨⟨Z709,(R (R Z4302 u22 22) u86 86),Z709,Z709⟩,⟨Z1765,(R Z5144 u96 96),Z1765,Z1765⟩,⟨(R u84 Z2688 84),Z5810,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3373,(R (R Z6997 u98 98) u110 110),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3652,(R (R Z7256 u82 82) u98 98),(R Z165 u20 20)⟩,⟨(R Z1045 u22 22),Z4648,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2001 u40 40),(R (R Z5380 u22 22) u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2920 49),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3860,(R Z7639 u110 110),(R (R Z401 u68 68) u104 104)⟩,⟨(R Z1339 u82 82),Z4874,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u108 Z2293 108),(R (R Z5541 u26 26) u96 96),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3099,(R (R Z6643 u40 40) u104 104),Z3099,Z3099⟩⟩,⟨⟨Z576,Z4120,(R (R Z7780 u40 40) u104 104),Z576⟩,⟨Z1496,Z5020,Z1496,Z1496⟩,⟨Z2541,(R Z5723 u96 96),Z2541,Z2541⟩,⟨(R u127 Z3248 127),(R (R Z6846 u68 68) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4374 u26 26),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1813,Z5163,Z1813,Z1813⟩,⟨(R u113 Z2739 113),Z5856,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3451,(R Z7050 u82 82),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R (R Z7145 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u15 Z764 15),Z4452,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1891,(R (R Z5325 u22 22) u86 86),Z1891,Z1891⟩,⟨Z2793,(R Z5978 u68 68),Z2793,Z2793⟩⟩,⟨⟨Z244,Z3721,Z7332,Z244⟩,⟨(R u88 Z1159 88),Z4732,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2115 106),(R (R Z5412 u22 22) u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6434 u110 110),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z470,(R Z3918 u26 26),Z7686,Z470⟩,⟨Z1387,Z4920,Z1387,Z1387⟩,⟨Z2362,(R Z5583 u26 26),Z2362,Z2362⟩,⟨(R u127 Z3152 127),(R (R Z6727 u68 68) u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4184,(R Z7838 u110 110),(R u15 Z630 15)⟩,⟨Z1553,(R (R Z5080 u22 22) u86 86),Z1553,Z1553⟩,⟨(R u49 Z2607 49),(R Z5752 u96 96),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u63 Z3269 63),(R Z6881 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,(R Z7187 u82 82),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4506,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1920,(R (R Z5343 u22 22) u86 86),Z1920,Z1920⟩,⟨Z2829,Z6059,Z2829,Z2829⟩⟩,⟨⟨(R Z296 u86 86),Z3764,(R (R Z7416 u40 40) u104 104),(R Z296 u86 86)⟩,⟨(R Z1260 u26 26),(R (R Z4789 u22 22) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2217 108),Z5469,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3013,(R Z6518 u110 110),Z3013,Z3013⟩⟩,⟨⟨Z499,Z4032,(R (R Z7712 u40 40) u104 104),Z499⟩,⟨Z1423,(R Z4969 u26 26),Z1423,Z1423⟩,⟨(R (R Z2476 u40 40) u44 44),Z5624,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3196,(R (R Z6762 u68 68) u82 82),Z3196,Z3196⟩⟩,⟨⟨Z682,(R (R Z4277 u22 22) u86 86),Z682,Z682⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5111 u26 26),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2664,Z5783,Z2664,Z2664⟩,⟨Z3320,Z6960,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R (R (R Z7241 u40 40) u82 82) u104 104),(R u1 Z104 1)⟩,⟨(R u84 Z950 84),Z4586,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1948 u40 40),(R (R (R Z5364 u22 22) u86 86) u96 96),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6154 u110 110),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3826,Z7586,(R u79 Z343 79)⟩,⟨Z1318,Z4835,Z1318,Z1318⟩,⟨(R u108 Z2276 108),(R Z5526 u26 26),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 Z3063 127),Z6594,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4086,(R (R (R Z7751 u40 40) u98 98) u104 104),(R u79 Z543 79)⟩,⟨Z1471,(R Z5003 u96 96),Z1471,Z1471⟩,⟨(R u113 Z2528 113),Z5705,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3226 u110 110),(R Z6830 u68 68),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4310 u22 22) u86 86),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1782,Z5148,Z1782,Z1782⟩,⟨(R u84 Z2693 84),Z5814,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3392,(R (R Z7016 u40 40) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3666,(R Z7270 u82 82),(R u1 Z199 1)⟩,⟨Z1065,Z4684,Z1065,Z1065⟩,⟨Z2019,(R (R Z5385 u22 22) u86 86),Z2019,Z2019⟩,⟨(R u49 Z2932 49),(R Z6222 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3864,(R Z7644 u98 98),(R u1 Z415 1)⟩,⟨Z1344,Z4882,Z1344,Z1344⟩,⟨Z2315,(R Z5546 u26 26),Z2315,Z2315⟩,⟨(R u108 Z3107 108),(R (R Z6650 u40 40) u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4128 u22 22) u86 86),(R Z7792 u110 110),(R Z587 u44 44)⟩,⟨Z1503,Z5034,Z1503,Z1503⟩,⟨(R u49 Z2545 49),(R Z5730 u96 96),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3252 127),(R Z6850 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4392 u26 26),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1818,Z5182,Z1818,Z1818⟩,⟨Z2750,Z5860,Z2750,Z2750⟩,⟨Z3458,(R Z7072 u98 98),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3521,(R (R Z7155 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u15 Z768 15),Z4464,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1897,(R (R (R Z5330 u22 22) u26 26) u86 86),Z1897,Z1897⟩,⟨(R Z2802 u86 86),(R (R Z5990 u68 68) u98 98),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R Z271 u22 22),Z3735,(R (R Z7346 u40 40) u104 104),(R Z271 u22 22)⟩,⟨Z1168,(R Z4740 u96 96),Z1168,Z1168⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5416 u22 22) u86 86),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u106 Z2997 106),Z6450,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3976,(R (R (R Z7690 u40 40) u98 98) u104 104),(R (R Z483 u26 26) u42 42)⟩,⟨Z1392,(R (R Z4940 u22 22) u86 86),Z1392,Z1392⟩,⟨(R Z2369 u42 42),(R Z5600 u96 96),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3163 127),(R (R Z6738 u68 68) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4257 u22 22) u26 26) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5085 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2622 113),Z5757,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3273 63),Z6889,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R (R (R Z7220 u40 40) u82 82) u104 104),(R u1 Z41 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4538 u96 96),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1929,(R (R Z5349 u22 22) u86 86),Z1929,Z1929⟩,⟨(R u127 Z2841 127),(R (R Z6076 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z300,Z3773,(R (R Z7437 u40 40) u104 104),Z300⟩,⟨Z1267,(R (R Z4794 u22 22) u86 86),Z1267,Z1267⟩,⟨(R u108 Z2224 108),Z5506,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3025 63),(R (R (R Z6541 u40 40) u98 98) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4048,(R (R Z7717 u40 40) u104 104),(R u106 Z503 106)⟩,⟨(R u84 Z1434 84),(R Z4975 u26 26),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u108 Z2499 108),Z5640,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3200,(R Z6778 u68 68),Z3200,Z3200⟩⟩,⟨⟨Z691,(R (R Z4282 u22 22) u86 86),Z691,Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5123,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2672 u20 20),Z5787,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3327,(R (R Z6975 u40 40) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,(R Z7247 u82 82),(R u65 Z129 65)⟩,⟨Z960,Z4616,Z960,Z960⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R (R Z5370 u22 22) u86 86) u96 96),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2886,(R Z6174 u82 82),Z2886,Z2886⟩⟩,⟨⟨Z353,Z3831,(R (R Z7612 u40 40) u104 104),Z353⟩,⟨Z1326,Z4860,Z1326,Z1326⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z5532 u26 26) u96 96),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3080,Z6622,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z551 79),Z4100,(R (R Z7763 u98 98) u110 110),(R u79 Z551 79)⟩,⟨Z1481,(R Z5009 u96 96),Z1481,Z1481⟩,⟨(R u113 Z2532 113),(R Z5712 u96 96),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3232 63),(R Z6836 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z723 u110 110),Z4324,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1796,Z5154,Z1796,Z1796⟩,⟨(R u49 Z2706 49),Z5829,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3399,(R (R Z7021 u40 40) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3679,(R (R (R Z7276 u40 40) u82 82) u104 104),(R u1 Z207 1)⟩,⟨(R Z1074 u86 86),Z4698,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2027 u104 104),(R (R Z5389 u22 22) u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2952 113),(R (R Z6266 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3874,(R Z7650 u98 98),(R u1 Z426 1)⟩,⟨Z1355,Z4899,Z1355,Z1355⟩,⟨Z2341,(R Z5551 u26 26),Z2341,Z2341⟩,⟨(R u108 Z3111 108),Z6670,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u108 Z595 108),Z4144,(R (R Z7800 u40 40) u104 104),(R u108 Z595 108)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5050,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2549 49),(R Z5740 u96 96),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3256 127),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4408 u26 26),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1834,Z5186,Z1834,Z1834⟩,⟨Z2767,Z5866,Z2767,Z2767⟩,⟨Z3465,(R Z7114 u110 110),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39791 ok39791)
