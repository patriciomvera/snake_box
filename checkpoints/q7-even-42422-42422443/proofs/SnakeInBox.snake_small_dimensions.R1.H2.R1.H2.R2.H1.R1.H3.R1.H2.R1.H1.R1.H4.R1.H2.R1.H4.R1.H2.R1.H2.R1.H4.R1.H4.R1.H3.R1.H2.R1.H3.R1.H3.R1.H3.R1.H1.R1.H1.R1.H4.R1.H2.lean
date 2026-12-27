import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s28348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087703086) (lf 57349) (lf 57349)) (node (lf 102816619602099) (lf 102258876825646) (lf 102816619602099) (lf 102816619602099)) (node (lf 53332287348809) (lf 891817742196850748) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389615731) (lf 852024) (lf 8389615731) (lf 8389615731))) (node (node (lf 7453250302387237781643) (lf 963877535123947578) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 173727132655674) (lf 102266661994554) (lf 173727132655674) (lf 173727132655674)) (node (lf 15101305051) (lf 972854491232010252) (lf 15101305051) (lf 15101305051)) (node (lf 3178765) (lf 8707854102468317904964) (lf 3178765) (lf 3178765))) (node (node (lf 12282159251) (lf 12079972368) (lf 12282159251) (lf 12282159251)) (node (lf 57730333745221) (lf 1116992771468492854) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 311332) (lf 7986815079) (lf 7986815079)) (lf 3342661)) (node (node (lf 1319055) (lf 98966247964696) (lf 1319055) (lf 1319055)) (node (lf 1071978770998051014) (lf 9150593984532266614870) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679219) (lf 1098987168514752550) (lf 7852679219) (lf 7852679219)) (lf 3178869))) (node (node (node (lf 1204363) (lf 112155286855726) (lf 1204363) (lf 1204363)) (node (lf 134702322573461) (lf 7516717102) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709622509769) (lf 990900776048754758) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727329235005) (lf 8117450201319434911804) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1140973579) (lf 10939760704) (lf 1140973579) (lf 1140973579)) (node (lf 70922862567481) (lf 927853685504589900) (lf 70922862567481) (lf 70922862567481)) (node (lf 12987084341976450695200) (lf 8707773006888699510796) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490073) (lf 13556842570) (lf 3490073) (lf 3490073))) (node (node (lf 10805780629) (lf 112162266251280) (lf 10805780629) (lf 10805780629)) (node (lf 99740291233317385788735498) (lf 1117002666804314176) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 972880879511109668) (lf 1925227) (lf 1925227)) (lf 3359055)) (node (node (lf 6509830161) (lf 83570400428056) (lf 6509830161) (lf 6509830161)) (node (lf 1089988771729391762) (lf 891817738975625228) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121131109) (lf 9002893906963499352106) (lf 8121131109) (lf 8121131109)) (lf 3506557))) (node (node (node (lf 10000375941) (lf 102266662314042) (lf 10000375941) (lf 10000375941)) (node (lf 135801968418967) (lf 1008923970718318638) (lf 135801968418967) (lf 135801968418967)) (node (lf 1794139) (lf 1826920) (lf 1794139) (lf 1794139)) (node (lf 2105583) (lf 9002956967253887303740) (lf 2105583) (lf 2105583))) (node (node (lf 5570453523) (lf 113262784806990) (lf 5570453523) (lf 5570453523)) (node (lf 97926681079912863791333380) (lf 1117012566435889242) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 990873288056274964) (lf 1892581) (lf 1892581)) (node (lf 3244331) (lf 129756868477016) (lf 3244331) (lf 3244331))) (node (node (lf 14698111115) (lf 136347495432208) (lf 14698111115) (lf 14698111115)) (node (lf 42336231399437) (lf 123153624596544) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 990902974870536228) (lf 15772246187) (lf 15772246187)) (lf 3539291)) (node (node (lf 30239724199943) (lf 9150512885654113337368) (lf 30239724199943) (lf 30239724199943)) (node (lf 7852466245) (lf 1062954525352886292) (lf 7852466245) (lf 7852466245)) (node (lf 7986896951) (lf 9002893911361545863218) (lf 7986896951) (lf 7986896951)) (lf 107214866432016))) (node (node (node (lf 1138699) (lf 837769597188259894) (lf 1138699) (lf 1138699)) (node (lf 67624059232299) (lf 900819993112412214) (lf 67624059232299) (lf 67624059232299)) (node (lf 9224371956933029675162) (lf 76969572335628) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067521) (lf 8707773037675025088580) (lf 8658067521) (lf 8658067521))) (node (node (lf 99516071190675) (lf 13087244400) (lf 99516071190675) (lf 99516071190675)) (node (lf 98531217821735768159698950) (lf 100063880151094) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315726437) (lf 108861583835156) (lf 7315726437) (lf 7315726437)) (node (lf 3391803) (lf 1098997064119681112) (lf 3391803) (lf 3391803))) (node (node (lf 846764701211852940) (lf 927825091356901400) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 121509793800333) (lf 1008916275210747976) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 103358120001574) (lf 7584211047) (lf 7584211047)) (lf 3342691)) (node (node (lf 1400973) (lf 119858847760430) (lf 1400973) (lf 1400973)) (node (lf 103367511432038939215052822) (lf 891817740988891178) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077785) (lf 1098981670956531768) (lf 66528306077785) (lf 66528306077785)) (lf 837759151089598488)))) (node (node (node (node (lf 90119) (lf 107214597963822) (lf 90119) (lf 90119)) (node (lf 133603213615283) (lf 963872580610506798) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106505241) (lf 1004413780731969604) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846315739) (lf 1062964968028782648) (lf 16846315739) (lf 16846315739))) (node (node (lf 1206973497100812292) (lf 107214866874426) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12685107381) (lf 117659824472128) (lf 12685107381) (lf 12685107381)) (node (lf 794719) (lf 1098955282677432332) (lf 794719) (lf 794719)) (node (lf 3375377) (lf 9003074065242245660740) (lf 3375377) (lf 3375377))) (node (node (lf 14429905047) (lf 109955994992656) (lf 14429905047) (lf 14429905047)) (node (lf 13490512069) (lf 7527172404258653405242) (lf 13490512069) (lf 13490512069)) (node (lf 16040911047) (lf 11945787428) (lf 16040911047) (lf 16040911047)) (lf 3260743)) (node (node (lf 1269903) (lf 7527091320773662916632) (lf 1269903) (lf 1269903)) (node (lf 8781650092016033906830) (lf 1008926171620704346) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 14764703782) (lf 16577896691) (lf 16577896691)) (lf 3375481))) (node (node (node (lf 1597587) (lf 123151745138723) (lf 1597587) (lf 1597587)) (node (lf 134152566751380) (lf 963880277192015918) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311441666201) (lf 1062960575552520266) (lf 119311441666201) (lf 119311441666201)) (node (lf 114852675792889672658288700) (lf 7969885255928744820796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5301985295) (lf 109964249923656) (lf 5301985295) (lf 5301985295)) (node (lf 11806492703664705568800) (lf 112162266546252) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1153045214564942040) (lf 9396092940) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522847) (lf 8117513259410799607882) (lf 3522847) (lf 3522847))) (node (node (lf 972865490711134356) (lf 12080513040) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 129207314784459) (lf 981896874993221696) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742763) (lf 891820483057057828) (lf 7315742763) (lf 7315742763)) (lf 3162451)) (node (node (lf 15100813465) (lf 8265042148516679974936) (lf 15100813465) (lf 15100813465)) (node (lf 5973368901) (lf 14966423564) (lf 5973368901) (lf 5973368901)) (node (lf 136355885498596) (lf 115460130095146) (lf 136355885498596) (lf 136355885498596)) (lf 3408255))) (node (node (node (lf 4765048839) (lf 12080930880) (lf 4765048839) (lf 4765048839)) (node (lf 135252682399894) (lf 1008926169741606958) (lf 135252682399894) (lf 135252682399894)) (node (lf 104576584825608357357961290) (lf 15839518828) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056431) (lf 990895279094595644) (lf 2056431) (lf 2056431))) (node (node (lf 14161191059) (lf 117660831318102) (lf 14161191059) (lf 14161191059)) (node (lf 918844288368394372) (lf 123157382922336) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876131) (lf 972858889278373908) (lf 1876131) (lf 1876131)) (node (lf 3457327) (lf 134155183489116) (lf 3457327) (lf 3457327))) (node (node (lf 14832328853) (lf 963882476215304208) (lf 14832328853) (lf 14832328853)) (node (lf 59929625468997) (lf 7896125307828606435400) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930661) (lf 852004) (lf 68727060930661) (lf 68727060930661)) (lf 3318163)) (node (node (lf 10847144912192639614982) (lf 963853891463200792) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6241689621) (lf 122609103093796) (lf 6241689621) (lf 6241689621)) (node (lf 16712130775) (lf 118759201898546) (lf 16712130775) (lf 16712130775)) (lf 112161125400592))) (node (node (node (lf 5033271307) (lf 918841538581725238) (lf 5033271307) (lf 5033271307)) (node (lf 94905178124558541550600218) (lf 981884786405228598) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321755) (lf 972854491231846412) (lf 6510321755) (lf 6510321755)) (node (lf 8657969249) (lf 120959433146436) (lf 8657969249) (lf 8657969249))) (node (node (lf 99516071190661) (lf 819738698689216528) (lf 99516071190661) (lf 99516071190661)) (node (lf 127008023109831) (lf 9150485880549023481910) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852630117) (lf 120956211920916) (lf 7852630117) (lf 7852630117)) (lf 3326269)) (node (node (lf 990895282450497676) (lf 83570400280600) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 990904631520952460) (lf 109959485194312) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943823) (lf 12616957990) (lf 16040943823) (lf 16040943823)) (lf 3178861)) (node (node (lf 1941645) (lf 12080611374) (lf 1941645) (lf 1941645)) (node (lf 118211661586583) (lf 105014769811498) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 972885277557686328) (lf 66527500640313) (lf 66527500640313)) (lf 900827138058944536)))) (node (node (node (node (lf 1106053) (lf 107214866432046) (lf 1106053) (lf 1106053)) (node (lf 133602945163411) (lf 1116994970222805038) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510288921) (lf 14966882372) (lf 6510288921) (lf 6510288921)) (node (lf 16846119099) (lf 1098999263142838328) (lf 16846119099) (lf 16846119099))) (node (node (lf 1207006482650996740) (lf 113262784528448) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 1564735) (lf 136351522422848) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 107761535320076) (lf 1843423) (lf 1843423)) (node (lf 3522833) (lf 120959567364166) (lf 3522833) (lf 3522833))) (node (node (lf 48932092846101) (lf 123151745138704) (lf 48932092846101) (lf 48932092846101)) (node (lf 1663051) (lf 8265060181606887161914) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 115454224302116) (lf 66527500755017) (lf 66527500755017)) (lf 3424585)) (node (node (lf 1564823) (lf 9150404799263056248856) (lf 1564823) (lf 1564823)) (node (lf 5839151123) (lf 12818571320) (lf 5839151123) (lf 5839151123)) (node (lf 16577880243) (lf 972892974139195430) (lf 16577880243) (lf 16577880243)) (lf 3539321))) (node (node (node (lf 2483134469) (lf 13087146030) (lf 2483134469) (lf 2483134469)) (node (lf 31339772796967) (lf 109959484866606) (lf 31339772796967) (lf 31339772796967)) (node (lf 136904298930329) (lf 14497079384) (lf 136904298930329) (lf 136904298930329)) (node (lf 1056891) (lf 9002920938456868274236) (lf 1056891) (lf 1056891))) (node (node (lf 1224996691971784716) (lf 963882483530252364) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 614467) (lf 1008919578309034062) (lf 614467) (lf 614467)) (node (lf 1153045214564909216) (lf 9002956940865608237068) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260709) (lf 8707854105766852788298) (lf 3260709) (lf 3260709))) (node (node (lf 6107389979) (lf 900819985864507408) (lf 6107389979) (lf 6107389979)) (node (lf 8634058124478226456770) (lf 112158508154944) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040960235) (lf 972885277557686308) (lf 16040960235) (lf 16040960235)) (lf 3359063)) (node (node (lf 417827) (lf 7600977376260437671960) (lf 417827) (lf 417827)) (node (lf 7852499027) (lf 1062954524816015372) (lf 7852499027) (lf 7852499027)) (node (lf 134706416615604) (lf 129753781469226) (lf 134706416615604) (lf 134706416615604)) (lf 3539327))) (node (node (node (lf 13355835527) (lf 117659825102934) (lf 13355835527) (lf 13355835527)) (node (lf 66524816023577) (lf 123152819290158) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733439179) (lf 16376389748) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023615) (lf 7453376426261984362564) (lf 2023615) (lf 2023615))) (node (node (lf 14161240211) (lf 119859854573658) (lf 14161240211) (lf 14161240211)) (node (lf 1630279) (lf 837769590544482358) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 9932570644) (lf 1892515) (lf 1892515)) (node (lf 3227955) (lf 8117540285406610391122) (lf 3227955) (lf 3227955))) (node (node (lf 12684894357) (lf 1117015860944044048) (lf 12684894357) (lf 12684894357)) (node (lf 12249124504285601153092) (lf 9150503904843137646664) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13429788193594314408012) (lf 990907372917112868) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3473761)) (node (node (lf 10994736881380318601250) (lf 1116976278525575192) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12544200349672228290580) (lf 12818645028) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 16577781975) (lf 134152364916786) (lf 16577781975) (lf 16577781975)) (lf 123156241842192))) (node (node (node (lf 9597722763) (lf 107214598438966) (lf 9597722763) (lf 9597722763)) (node (lf 138001260109995) (lf 100067638738998) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369947) (lf 9395552268) (lf 8389369947) (lf 8389369947)) (node (lf 17249009888) (lf 7969939303522319876164) (lf 17249009888) (lf 17249009888))) (node (node (lf 3691192343) (lf 918817891967762448) (lf 3691192343) (lf 3691192343)) (node (lf 7896134315035445444742) (lf 918834387058524214) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852564517) (lf 7969939277134040809492) (lf 7852564517) (lf 7852564517)) (lf 3440961)) (node (node (lf 270351) (lf 837768496938434584) (lf 270351) (lf 270351)) (node (lf 1062970472097415308) (lf 8265123241897275113548) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13577380161132323242088) (lf 909834881834975270) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3285391)) (node (node (lf 11142328850567594852390) (lf 918834384642424878) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798002144061571222) (lf 891817741525762098) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554777) (lf 13556596792) (lf 136905775554777) (lf 136905775554777)) (lf 963859940656201752)))) (node (node (node (node (lf 1597573) (lf 13086752814) (lf 1597573) (lf 1597573)) (node (lf 8929061900174174208146) (lf 113254932676654) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66526963769417) (lf 1099000917779185732) (lf 66526963769417) (lf 66526963769417)) (node (lf 70926889558125) (lf 7305793462074738245692) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1155205) (lf 123158389325888) (lf 1155205) (lf 1155205)) (node (lf 516143) (lf 963880283500363848) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 108861046964236) (lf 1843297) (lf 1843297)) (node (lf 3375385) (lf 972886378143219782) (lf 3375385) (lf 3375385))) (node (node (lf 10330573028833030774806) (lf 100067638165520) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 99740291233317385855918146) (lf 918844280247222336) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13282160193960349040712) (lf 134148203675684) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3244363)) (node (node (lf 2214797329) (lf 900803493190172696) (lf 2214797329) (lf 2214797329)) (node (lf 133605092909203) (lf 860285394758287372) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007157) (lf 1098997064119549990) (lf 2007157) (lf 2007157)) (lf 3391869))) (node (node (node (lf 4630814725) (lf 8322048046) (lf 4630814725) (lf 4630814725)) (node (lf 65424633258023) (lf 1117004865827602478) (lf 65424633258023) (lf 65424633258023)) (node (lf 1117015867454570648) (lf 14764728412) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 974959) (lf 12617318460) (lf 974959) (lf 974959))) (node (node (lf 149535729000460) (lf 1117004870861127756) (lf 149535729000460) (lf 149535729000460)) (node (lf 1663171) (lf 117659824685142) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 882786895388770324) (lf 876647) (lf 876647)) (node (lf 3211559) (lf 129756465823826) (lf 3211559) (lf 3211559))) (node (node (lf 1794203) (lf 109955995140112) (lf 1794203) (lf 1794203)) (node (lf 8634058124478159274122) (lf 1008926169741606976) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 1098986069003108388) (lf 16040943819) (lf 16040943819)) (lf 3539287)) (node (node (lf 160535408844834) (lf 918817894384107544) (lf 160535408844834) (lf 160535408844834)) (node (lf 7852417045) (lf 1004410478975811604) (lf 7852417045) (lf 7852417045)) (node (lf 8121147495) (lf 11945836594) (lf 8121147495) (lf 8121147495)) (lf 12080930832))) (node (node (node (lf 1253509) (lf 12080930928) (lf 1253509) (lf 1253509)) (node (lf 1405189058732695576) (lf 8322416686) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 121510733373595) (lf 666609713080860684) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105473) (lf 111063828348996) (lf 2105473) (lf 2105473))) (node (node (lf 1677893651) (lf 1117015865977405536) (lf 1677893651) (lf 1677893651)) (node (lf 98531217821735768226848834) (lf 918834384642506806) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990851) (lf 7748515297854340235284) (lf 1990851) (lf 1990851)) (node (lf 3178809) (lf 9003002015344788996178) (lf 3178809) (lf 3178809))) (node (node (lf 12684796045) (lf 837753097467314200) (lf 12684796045) (lf 12684796045)) (node (lf 112713566560397) (lf 9150548940839411433544) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 129749620686884) (lf 15906676941) (lf 15906676941)) (lf 3162467)) (node (node (lf 15772115115) (lf 12080119854) (lf 15772115115) (lf 15772115115)) (node (lf 48934106587207) (lf 778278) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440393785) (lf 972880879511109688) (lf 66528440393785) (lf 66528440393785)) (lf 10939760656))) (node (node (node (lf 13624270987) (lf 102265520652346) (lf 13624270987) (lf 13624270987)) (node (lf 9224227824150619963546) (lf 981886985428484154) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057741) (lf 882782497342423052) (lf 68725987057741) (lf 68725987057741)) (node (lf 3227907) (lf 8117540277710028996676) (lf 3227907) (lf 3227907))) (node (node (lf 10268893331) (lf 1008889885857349648) (lf 10268893331) (lf 10268893331)) (node (lf 1646665) (lf 927841587118587958) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 9002983966861419020308) (lf 16443547845) (lf 16443547845)) (lf 3547567)) (node (node (lf 188431) (lf 927840489486008344) (lf 188431) (lf 188431)) (node (lf 12322920488879339913230) (lf 1008918475039309900) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200706664) (lf 1062957271447273510) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3457393)) (node (node (lf 11289668611578869858322) (lf 1008906378532012078) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6510288983) (lf 103360468844600) (lf 6510288983) (lf 6510288983)) (node (lf 136905708437720) (lf 1098989367538040888) (lf 136905708437720) (lf 136905708437720)) (lf 1116999920173121560))))) (node (node (node (node (node (lf 90117) (lf 100059182383139) (lf 90117) (lf 90117)) (node (lf 100617462112403) (lf 900822184887795758) (lf 100617462112403) (lf 100617462112403)) (node (lf 66526963769431) (lf 12819333180) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615707) (lf 15838576696) (lf 8389615707) (lf 8389615707))) (node (node (lf 1155085) (lf 1008908582051905594) (lf 1155085) (lf 1155085)) (node (lf 1423205656265465914) (lf 109963242963008) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 14832853197) (lf 990868890009927692) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 9003002007648207601732) (lf 3244301) (lf 3244301))) (node (node (lf 14429642899) (lf 100059182383120) (lf 14429642899) (lf 14429642899)) (node (lf 1477229061188665412) (lf 918836583665762362) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 7047274567) (lf 882798990016725028) (lf 7047274567) (lf 7047274567)) (lf 3162439)) (node (node (lf 1564833) (lf 1116991673835913240) (lf 1564833) (lf 1564833)) (node (lf 999912930287337614) (lf 1008923972597448790) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986896979) (lf 13556596774) (lf 7986896979) (lf 7986896979)) (lf 3277173))) (node (node (node (lf 1335435) (lf 112163272884270) (lf 1335435) (lf 1335435)) (node (lf 134702859460757) (lf 136347495432238) (lf 134702859460757) (lf 134702859460757)) (node (lf 136904298930391) (lf 13557555274) (lf 136904298930391) (lf 136904298930391)) (node (lf 68726792364093) (lf 882808888037507132) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1140973575) (lf 13087244352) (lf 1140973575) (lf 1140973575)) (node (lf 11806492703664705601592) (lf 963882482523619404) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 12987084341976450662432) (lf 115458116829196) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3359007) (lf 129755928952906) (lf 3359007) (lf 3359007))) (node (node (lf 119307817394325) (lf 117659824472080) (lf 119307817394325) (lf 119307817394325)) (node (lf 120410416455883) (lf 109959484866624) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449976939) (lf 990895278289027108) (lf 7449976939) (lf 7449976939)) (lf 3440975)) (node (node (lf 6510092321) (lf 83571205734424) (lf 6510092321) (lf 6510092321)) (node (lf 1089990970752647314) (lf 909832137485139980) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13724936103172250681444) (lf 108863060230186) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3539325))) (node (node (node (lf 13221601413) (lf 102266661527610) (lf 13221601413) (lf 13221601413)) (node (lf 104465887019158) (lf 117655261069358) (lf 104465887019158) (lf 104465887019158)) (node (lf 51133398278219) (lf 15838576703) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105567) (lf 8117540273311982485564) (lf 2105567) (lf 2105567))) (node (node (lf 10134659219) (lf 113262784905294) (lf 10134659219) (lf 10134659219)) (node (lf 125907840344261) (lf 119858848039002) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 882786895388786708) (lf 1925349) (lf 1925349)) (node (lf 3260715) (lf 134154915053656) (lf 3260715) (lf 3260715))) (node (node (lf 14698373275) (lf 1008916274136809488) (lf 14698373275) (lf 14698373275)) (node (lf 59929625469003) (lf 136347495825472) (lf 59929625469003) (lf 59929625469003)) (node (lf 1941613) (lf 14093533220) (lf 1941613) (lf 1941613)) (lf 3277149)) (node (node (lf 56628540203047) (lf 927825094444171288) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973254165) (lf 1099000914557960212) (lf 5973254165) (lf 5973254165)) (node (lf 7986667575) (lf 108863597101106) (lf 7986667575) (lf 7986667575)) (lf 10939269136))) (node (node (node (lf 1006739467) (lf 878304194132918326) (lf 1006739467) (lf 1006739467)) (node (lf 32439015923739) (lf 918834391621926966) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029609626) (lf 882782497342259212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658034801) (lf 9002920942854914785348) (lf 8658034801) (lf 8658034801))) (node (node (lf 12147925139) (lf 136352529088632) (lf 12147925139) (lf 12147925139)) (node (lf 118211393167559) (lf 7527172402059630149686) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852597349) (lf 111060607123476) (lf 7852597349) (lf 7852597349)) (node (lf 3178813) (lf 9003074076237361938520) (lf 3178813) (lf 3178813))) (node (node (lf 990879889287708812) (lf 963853888912736280) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 130305886822541) (lf 9150593976835685220424) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211023) (lf 458790) (lf 7584211023) (lf 7584211023)) (lf 3178857)) (node (node (lf 1941675) (lf 123157382692910) (lf 1941675) (lf 1941675)) (node (lf 103367511432038389123694614) (lf 12819185706) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66528306077753) (lf 909834881834975288) (lf 66528306077753) (lf 66528306077753)) (lf 878304192119652376)))) (node (node (node (node (lf 155655) (lf 102258474074147) (lf 155655) (lf 155655)) (node (lf 133602810945683) (lf 981886979388424238) (lf 133602810945683) (lf 133602810945683)) (node (lf 66526426882073) (lf 13153894463) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846315707) (lf 1098993765584617528) (lf 16846315707) (lf 16846315707))) (node (node (lf 9887797105876965343236) (lf 107214866972730) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12685107381) (lf 119858847760448) (lf 12685107381) (lf 12685107381)) (node (lf 778331) (lf 103363488743436) (lf 778331) (lf 778331)) (node (lf 3440913) (lf 111063962566726) (lf 3440913) (lf 3440913))) (node (node (lf 7896026202252887867526) (lf 112155286683664) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14564270279) (lf 900822187572265018) (lf 14564270279) (lf 14564270279)) (node (lf 16577781959) (lf 103358120001572) (lf 16577781959) (lf 16577781959)) (lf 3293511)) (node (node (lf 1564827) (lf 7600878297068635340824) (lf 1564827) (lf 1564827)) (node (lf 1728595) (lf 1117015861212676192) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 852006) (lf 16846332147) (lf 16846332147)) (lf 3424633))) (node (node (node (lf 7158066364012550996100) (lf 123151745310766) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1098981675319574676) (lf 981894675969933358) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 136903762043033) (lf 14094426194) (lf 136903762043033) (lf 136903762043033)) (node (lf 114852675792889672121417788) (lf 891816087292264508) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13892706443) (lf 1117002671837872200) (lf 13892706443) (lf 13892706443)) (node (lf 1597507) (lf 1117004869854494796) (lf 1597507) (lf 1597507)) (node (lf 1013431976714764448) (lf 129751768203276) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178789) (lf 9002956974950468698186) (lf 3178789) (lf 3178789))) (node (node (lf 1269787) (lf 136351522422800) (lf 1269787) (lf 1269787)) (node (lf 120410282221707) (lf 1008918473160097856) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449960491) (lf 909834881834975268) (lf 7449960491) (lf 7449960491)) (lf 3342675)) (node (node (lf 303139) (lf 900803495874592792) (lf 303139) (lf 303139)) (node (lf 7852466259) (lf 945860934504169484) (lf 7852466259) (lf 7852466259)) (node (lf 1117027414004498612) (lf 118758665027626) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3441023))) (node (node (node (lf 1171591) (lf 12080144448) (lf 1171591) (lf 1171591)) (node (lf 35737953558553) (lf 119854284357678) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357961242) (lf 16375513151) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056383) (lf 9003002003250161090620) (lf 2056383) (lf 2056383))) (node (node (lf 12013723795) (lf 1117010368419266646) (lf 12013723795) (lf 12013723795)) (node (lf 8412634141899923931268) (lf 136351522422896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 1098959680723795988) (lf 1925351) (lf 1925351)) (node (lf 3506479) (lf 15838576744) (lf 3506479) (lf 3506479))) (node (node (lf 14832328845) (lf 112157702848528) (lf 14832328845) (lf 14832328845)) (node (lf 51132458639373) (lf 8043699260418551283784) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930637) (lf 15838576676) (lf 68727060930637) (lf 68727060930637)) (lf 3375457)) (node (node (lf 88859811120685952352403462) (lf 8265123213309972791320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7852498965) (lf 1564708) (lf 7852498965) (lf 7852498965)) (node (lf 16712130743) (lf 120958225186866) (lf 16712130743) (lf 16712130743)) (lf 113262784528400))) (node (node (node (lf 2885804043) (lf 963877534855512118) (lf 2885804043) (lf 2885804043)) (node (lf 94905178124557991190806554) (lf 1008906384169500726) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555817037) (lf 990868890009763852) (lf 53332555817037) (lf 53332555817037)) (node (lf 8657969217) (lf 13154189380) (lf 8657969217) (lf 8657969217))) (node (node (lf 12147925125) (lf 837753097467133968) (lf 12147925125) (lf 12147925125)) (node (lf 118211393151111) (lf 900819989354315830) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315693637) (lf 9932963860) (lf 7315693637) (lf 7315693637)) (lf 3350935)) (node (node (lf 990895282853150860) (lf 1116976278525034520) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1062962225558880396) (lf 1117002667073142856) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911055) (lf 972880879511109670) (lf 16040911055) (lf 16040911055)) (lf 3244397)) (node (node (lf 129754989936780) (lf 837769590141796398) (lf 129754989936780) (lf 129754989936780)) (node (lf 135804116066455) (lf 97862910672946) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950943320) (lf 1062957271447273528) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 918823944382414872)))) (node (node (node (node (lf 1138821) (lf 4295344163) (lf 1138821) (lf 1138821)) (node (lf 6863008549520194945170) (lf 102262903357486) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8120901705) (lf 1004418178778546244) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084845) (lf 129749620686904) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1155211) (lf 117660831105088) (lf 1155211) (lf 1155211)) (node (lf 532543) (lf 12080611392) (lf 532543) (lf 532543)) (node (lf 1827035) (lf 7969876222341210996748) (lf 1827035) (lf 1827035)) (node (lf 3277077) (lf 13288407110) (lf 3277077) (lf 3277077))) (node (node (lf 10330428900450345598996) (lf 7516569616) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 50033081294923) (lf 918836586081779770) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642341) (lf 118753161838628) (lf 66528037642341) (lf 66528037642341)) (lf 3457353)) (node (node (lf 1564815) (lf 819738703387082776) (lf 1564815) (lf 1564815)) (node (lf 102158438020456222074355730) (lf 107764958093380) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315731) (lf 1098993765584617510) (lf 16846315731) (lf 16846315731)) (lf 3187075))) (node (node (node (lf 4630618117) (lf 136352529055790) (lf 4630618117) (lf 4630618117)) (node (lf 31339772698647) (lf 963882476215304238) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903761928345) (lf 14496292952) (lf 136903761928345) (lf 136903761928345)) (node (lf 1056879) (lf 115461338054716) (lf 1056879) (lf 1056879))) (node (node (lf 149534722342924) (lf 981896882039767116) (lf 149534722342924) (lf 149534722342924)) (node (lf 680003) (lf 113261778174030) (lf 680003) (lf 680003)) (node (lf 843877) (lf 8707836057283482812428) (lf 843877) (lf 843877)) (node (lf 3309861) (lf 118761349382226) (lf 3309861) (lf 3309861))) (node (node (lf 1269907) (lf 918834384642424848) (lf 1269907) (lf 1269907)) (node (lf 8043708269824413548682) (lf 1117005965339246656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846266603) (lf 990899676335603748) (lf 16846266603) (lf 16846266603)) (lf 3408215)) (node (node (lf 1400995) (lf 7896125281440327368728) (lf 1400995) (lf 1400995)) (node (lf 6241804309) (lf 1062972117002059788) (lf 6241804309) (lf 6241804309)) (node (lf 136355885383860) (lf 134151828045866) (lf 136355885383860) (lf 136355885383860)) (lf 89620398407696))) (node (node (node (lf 13355901063) (lf 117660831875158) (lf 13355901063) (lf 13355901063)) (node (lf 1405158271937331224) (lf 1117015860944044078) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 138003542139091) (lf 1099000918718709842) (lf 138003542139091) (lf 138003542139091)) (node (lf 1958111) (lf 108864805060676) (lf 1958111) (lf 1958111))) (node (node (lf 14161436819) (lf 1117012567442522202) (lf 14161436819) (lf 14161436819)) (node (lf 47834058006599) (lf 8264979114614571089974) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990891) (lf 945837291111645204) (lf 1990891) (lf 1990891)) (node (lf 3277107) (lf 8707836095766389784658) (lf 3277107) (lf 3277107))) (node (node (lf 14832378005) (lf 136347764326416) (lf 14832378005) (lf 14832378005)) (node (lf 12249124504285601103884) (lf 918844283468480584) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13429788191944845590604) (lf 1098993765584617508) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3490145)) (node (node (lf 10994736874783047434250) (lf 1116976278794076184) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12544308438262711205908) (lf 103360468844582) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 16577781943) (lf 9003001997752602951730) (lf 16577781943) (lf 16577781943)) (lf 123158389325840))) (node (node (node (lf 10403029131) (lf 1116999922186387510) (lf 10403029131) (lf 10403029131)) (node (lf 7010609527555859234970) (lf 102266661503034) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718605901) (lf 1062926485121449996) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162371) (lf 8117513256112264724548) (lf 3162371) (lf 3162371))) (node (node (lf 5838675991) (lf 927825091356721168) (lf 5838675991) (lf 5838675991)) (node (lf 8486430125394151096454) (lf 9150503894947532996662) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 9002956945263654748180) (lf 6778560549) (lf 6778560549)) (lf 3473729)) (node (node (lf 221207) (lf 98966247571480) (lf 221207) (lf 221207)) (node (lf 1695823) (lf 9150566957436944203852) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171752) (lf 13153894438) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3375473)) (node (node (lf 11142328850567594852366) (lf 927841584031383598) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061472918) (lf 12819251250) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956283609) (lf 972888576092618808) (lf 141303956283609) (lf 141303956283609)) (lf 963877532842246168)))) (node (node (node (node (lf 1138823) (lf 109964249595950) (lf 1138823) (lf 1138823)) (node (lf 8929061901273685835922) (lf 117653516058670) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287234073) (lf 13289119814) (lf 53332287234073) (lf 53332287234073)) (node (lf 70926889558077) (lf 107764756545596) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 13758472325) (lf 10939662400) (lf 13758472325) (lf 13758472325)) (node (lf 1564859) (lf 1008916279774150728) (lf 1564859) (lf 1564859)) (node (lf 12987084341976450695256) (lf 111060070252556) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3408153) (lf 115462277578826) (lf 3408153) (lf 3408153))) (node (node (lf 10268893333) (lf 102266661453840) (lf 10268893333) (lf 10268893333)) (node (lf 99739700883462732043010058) (lf 981894675969933376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196222757368004680) (lf 882808885621522468) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3342667)) (node (node (lf 4362346521) (lf 918817891968090136) (lf 4362346521) (lf 4362346521)) (node (lf 133605361344659) (lf 105012756152332) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121131123) (lf 11408965674) (lf 8121131123) (lf 8121131123)) (lf 3416479))) (node (node (node (lf 1155205) (lf 13087244334) (lf 1155205) (lf 1155205)) (node (lf 65424633159703) (lf 112158508154926) (lf 65424633159703) (lf 65424633159703)) (node (lf 1117012018962432152) (lf 14967079004) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 115457138689183988937637950) (lf 129754989428796) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1204243) (lf 112163273277516) (lf 1204243) (lf 1204243)) (node (lf 1728707) (lf 117659824783446) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 9932406804) (lf 942183) (lf 942183)) (node (lf 3227943) (lf 134154512400466) (lf 3227943) (lf 3227943))) (node (node (lf 12550627475) (lf 112155286831120) (lf 12550627475) (lf 12550627475)) (node (lf 1679437) (lf 119855089664064) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 13288128548) (lf 16040943787) (lf 16040943787)) (lf 3359067)) (node (node (lf 1315106069256880132) (lf 9150503878454858579992) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6241853509) (lf 12819005460) (lf 6241853509) (lf 6241853509)) (node (lf 8121147479) (lf 8117414167024857743410) (lf 8121147479) (lf 8121147479)) (lf 13087703056))) (node (node (node (lf 1646725) (lf 13087703152) (lf 1646725) (lf 1646725)) (node (lf 1531963) (lf 136347764326446) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 7231790286609372577804) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067577) (lf 7969903274725300846660) (lf 8658067577) (lf 8658067577))) (node (node (lf 1677893637) (lf 123158389555296) (lf 1677893637) (lf 1677893637)) (node (lf 98530627489893313900199942) (lf 927841584031465526) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990819) (lf 7969876226739257507860) (lf 1990819) (lf 1990819)) (node (lf 3211577) (lf 9003074072938827055186) (lf 3211577) (lf 3211577))) (node (node (lf 14832279693) (lf 83567179055128) (lf 14832279693) (lf 14832279693)) (node (lf 130306960629963) (lf 963880279742267464) (lf 130306960629963) (lf 130306960629963)) (node (lf 130307833233612) (lf 134148204068900) (lf 130307833233612) (lf 130307833233612)) (lf 3195235)) (node (node (lf 15771984011) (lf 109963242962990) (lf 15771984011) (lf 15771984011)) (node (lf 65426781003847) (lf 860285396771553322) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440295513) (lf 990895278289027128) (lf 66528440295513) (lf 66528440295513)) (lf 13087244304))) (node (node (node (lf 11476885643) (lf 900827140340645946) (lf 11476885643) (lf 11476885643)) (node (lf 9224227823600260169882) (lf 1008908583192756282) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369933) (lf 909804095509299212) (lf 8389369933) (lf 8389369933)) (node (lf 3285391) (lf 972885278631592004) (lf 3285391) (lf 3285391))) (node (node (lf 10268893319) (lf 83570400100368) (lf 10268893319) (lf 10268893319)) (node (lf 48933166964805) (lf 9150593966940080570422) (lf 48933166964805) (lf 48933166964805)) (node (lf 134156258156740) (lf 9003001981259928535060) (lf 134156258156740) (lf 134156258156740)) (lf 3178821)) (node (node (lf 86441664369572614215221262) (lf 963869286505037848) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131405532717255) (lf 1117004865827897420) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 1098986069003108390) (lf 1990771) (lf 1990771)) (lf 3482023)) (node (node (lf 11289920815357227327522) (lf 100063074762798) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 5973401673) (lf 516152) (lf 5973401673) (lf 5973401673)) (node (lf 140754200477912) (lf 14093533240) (lf 140754200477912) (lf 140754200477912)) (lf 89620399226904))))) (node (node (node (node (node (lf 155653) (lf 100066497314862) (lf 155653) (lf 155653)) (node (lf 133602945179827) (lf 918836583665713198) (lf 133602945179827) (lf 133602945179827)) (node (lf 53332287348761) (lf 12617244732) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615675) (lf 16375513144) (lf 8389615675) (lf 8389615675))) (node (node (lf 42332338626571) (lf 1008913531397734458) (lf 42332338626571) (lf 42332338626571)) (node (lf 173731159187514) (lf 112162266251328) (lf 173731159187514) (lf 173731159187514)) (node (lf 15101305037) (lf 76972793724940) (lf 15101305037) (lf 15101305037)) (node (lf 3293453) (lf 1062957271447568452) (lf 3293453) (lf 3293453))) (node (node (lf 12282159239) (lf 102258474074128) (lf 12282159239) (lf 12282159239)) (node (lf 1477237858288345156) (lf 981886979388473402) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 7047274535) (lf 11408850980) (lf 7047274535) (lf 7047274535)) (lf 3211591)) (node (node (lf 1826977) (lf 98966248063000) (lf 1826977) (lf 1826977)) (node (lf 1071978770998050958) (lf 117656066588758) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255332435) (lf 1062960569982205990) (lf 8255332435) (lf 8255332435)) (lf 3342709))) (node (node (node (lf 1597579) (lf 113262784528430) (lf 1597579) (lf 1597579)) (node (lf 103366241173652) (lf 8322023470) (lf 103366241173652) (lf 103366241173652)) (node (lf 123709622509721) (lf 13556768842) (lf 123709622509721) (lf 123709622509721)) (node (lf 114852675792889672658419804) (lf 9002893916859104002108) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3154255887) (lf 963880284506996808) (lf 3154255887) (lf 3154255887)) (node (lf 96718788228421268288241696) (lf 981896881033134156) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 141302345474265) (lf 118756651761676) (lf 141302345474265) (lf 141302345474265)) (node (lf 3473695) (lf 134153975529546) (lf 3473695) (lf 3473695))) (node (node (lf 14563877013) (lf 119858847760400) (lf 14563877013) (lf 14563877013)) (node (lf 129206509478091) (lf 927853678659469376) (lf 129206509478091) (lf 129206509478091)) (node (lf 8255283307) (lf 103361072824356) (lf 8255283307) (lf 8255283307)) (lf 3457359)) (node (node (lf 1319065) (lf 7527172385566955733016) (lf 1319065) (lf 1319065)) (node (lf 8929206034056095482002) (lf 12818939916) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641320629) (lf 111062083518506) (lf 136905641320629) (lf 136905641320629)) (lf 3359103))) (node (node (node (lf 13221666949) (lf 107214867431482) (lf 13221666949) (lf 13221666949)) (node (lf 135252682399922) (lf 1117010363385823278) (lf 135252682399922) (lf 135252682399922)) (node (lf 67626072694859) (lf 15839256684) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105535) (lf 972880880585080892) (lf 2105535) (lf 2105535))) (node (node (lf 10403094675) (lf 981902379597906006) (lf 10403094675) (lf 10403094675)) (node (lf 112713432342661) (lf 123157382824032) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 9932423188) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 14764802140) (lf 3359023) (lf 3359023))) (node (node (lf 10403094669) (lf 1117002666804314128) (lf 10403094669) (lf 10403094669)) (node (lf 51132458688525) (lf 8322416704) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727060930667) (lf 14496235556) (lf 68727060930667) (lf 68727060930667)) (lf 3293533)) (node (node (lf 10847144912193109418018) (lf 8265105198911463276568) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7852466197) (lf 107764957872164) (lf 7852466197) (lf 7852466197)) (node (lf 16712130803) (lf 111062620389426) (lf 16712130803) (lf 16712130803)) (lf 13086752784))) (node (node (node (lf 1812045835) (lf 107214598045750) (lf 1812045835) (lf 1812045835)) (node (lf 67623924949035) (lf 927841590876684342) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956382669815962) (lf 909804095509135372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658034785) (lf 115461874925636) (lf 8658034785) (lf 8658034785))) (node (node (lf 10268876933) (lf 83565970915344) (lf 10268876933) (lf 10268876933)) (node (lf 127007486189767) (lf 8265042165009354391606) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047258181) (lf 115458653700116) (lf 7047258181) (lf 7047258181)) (node (lf 3244349) (lf 9003074078436385194076) (lf 3244349) (lf 3244349))) (node (node (lf 990895282853200020) (lf 981868287690653720) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 130306960629901) (lf 1008916276016054344) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584210991) (lf 134148203675686) (lf 7584210991) (lf 7584210991)) (lf 3211625)) (node (node (lf 1548429) (lf 12080513070) (lf 1548429) (lf 1548429)) (node (lf 119311441748167) (lf 11409285162) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528305946681) (lf 13153894456) (lf 66528305946681) (lf 66528305946681)) (lf 89620398735384)))) (node (node (node (node (lf 155659) (lf 102265520603182) (lf 155659) (lf 155659)) (node (lf 102816619585683) (lf 1008908577555300398) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510288969) (lf 13154902084) (lf 6510288969) (lf 6510288969)) (node (lf 16846250203) (lf 1098997064119550008) (lf 16846250203) (lf 16846250203))) (node (node (lf 1207006482650996746) (lf 112161125400640) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 1548475) (lf 123157382692928) (lf 1548475) (lf 1548475)) (node (lf 778327) (lf 7969840193544191967244) (lf 778327) (lf 778327)) (node (lf 3457297) (lf 115462009143366) (lf 3457297) (lf 3457297))) (node (node (lf 1253401) (lf 117653515911184) (lf 1253401) (lf 1253401)) (node (lf 14564270277) (lf 9150485882748046737466) (lf 14564270277) (lf 14564270277)) (node (lf 135255904018630) (lf 107756703383588) (lf 135255904018630) (lf 135255904018630)) (lf 3342663)) (node (node (lf 1826971) (lf 8264961083723387158552) (lf 1826971) (lf 1826971)) (node (lf 6107619411) (lf 136347764326512) (lf 6107619411) (lf 6107619411)) (node (lf 16443662547) (lf 15838576678) (lf 16443662547) (lf 16443662547)) (lf 3449251))) (node (node (node (lf 1089541) (lf 123158389325870) (lf 1089541) (lf 1089541)) (node (lf 134153036538004) (lf 1008916274136809518) (lf 134153036538004) (lf 134153036538004)) (node (lf 136904298930377) (lf 14093639762) (lf 136904298930377) (lf 136904298930377)) (node (lf 114852565098911132447113276) (lf 111063291478076) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 13892706439) (lf 109959484866627) (lf 13892706439) (lf 13892706439)) (node (lf 565315) (lf 112162266644556) (lf 565315) (lf 565315)) (node (lf 9445746397716005191840) (lf 134149814779916) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195173) (lf 8707836091368343273546) (lf 3195173) (lf 3195173))) (node (node (lf 3959644179) (lf 12080611344) (lf 3959644179) (lf 3959644179)) (node (lf 120410416439435) (lf 112157702848576) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255266859) (lf 13153894436) (lf 8255266859) (lf 8255266859)) (lf 3391829)) (node (node (lf 319523) (lf 9150485864056349065240) (lf 319523) (lf 319523)) (node (lf 5973368853) (lf 972882532268441612) (lf 5973368853) (lf 5973368853)) (node (lf 136355885498548) (lf 120957688315946) (lf 136355885498548) (lf 136355885498548)) (lf 3473791))) (node (node (node (lf 1237127) (lf 112163273736268) (lf 1237127) (lf 1237127)) (node (lf 66524816023607) (lf 1117012562409111598) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357895706) (lf 16376127604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023663) (lf 1062952873401057340) (lf 2023663) (lf 2023663))) (node (node (lf 14161207443) (lf 117660831416406) (lf 14161207443) (lf 14161207443)) (node (lf 1026930679425286276) (lf 12080611440) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990887) (lf 93468420816916) (lf 1990887) (lf 1990887)) (node (lf 3162419) (lf 16375513192) (lf 3162419) (lf 3162419))) (node (node (lf 14832607387) (lf 1117004865827602448) (lf 14832607387) (lf 14832607387)) (node (lf 59928551661581) (lf 8265060189303468556360) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314408036) (lf 16375513124) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3408225)) (node (node (lf 1400875) (lf 9150593950447406153752) (lf 1400875) (lf 1400875)) (node (lf 7852302357) (lf 778276) (lf 7852302357) (lf 7852302357)) (node (lf 16577880279) (lf 11946229810) (lf 16577880279) (lf 16577880279)) (lf 117660831105040))) (node (node (node (lf 2885902347) (lf 981891933365026870) (lf 2885902347) (lf 2885902347)) (node (lf 103916399648923) (lf 100067638640694) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057755) (lf 882782497342275596) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657838145) (lf 129755526299716) (lf 8657838145) (lf 8657838145))) (node (node (lf 810731505810817156) (lf 83567178874896) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 127007486173319) (lf 7896125297933001785398) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315693605) (lf 129752305074196) (lf 7315693605) (lf 7315693605)) (lf 3375425)) (node (node (lf 270363) (lf 83571205586968) (lf 270363) (lf 270363)) (node (lf 1062970472097464460) (lf 8265105227498765598796) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131407344877774) (lf 990895278289027110) (lf 131407344877774) (lf 131407344877774)) (lf 3260781)) (node (node (lf 25841409253391) (lf 100059853537326) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061571270) (lf 846774592856358962) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445950812216) (lf 1098986069003108408) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 918841536568459288)))) (node (node (node (node (lf 1204357) (lf 10939269166) (lf 1204357) (lf 1204357)) (node (lf 8929061901273753084066) (lf 109955995140142) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5973286937) (lf 107764958167108) (lf 5973286937) (lf 5973286937)) (node (lf 68727732084797) (lf 134148204068920) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 13758472331) (lf 119859854393408) (lf 13758472331) (lf 13758472331)) (node (lf 516155) (lf 918844287226576968) (lf 516155) (lf 516155)) (node (lf 1827031) (lf 8117450174931155845132) (lf 1827031) (lf 1827031)) (node (lf 3293461) (lf 129755660517446) (lf 3293461) (lf 3293461))) (node (node (lf 10330573015638421454868) (lf 136347495284752) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 58829979639883) (lf 9150503897146556252218) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642313) (lf 6979780644) (lf 66528037642313) (lf 66528037642313)) (lf 3539273)) (node (node (lf 8191210140627507527822) (lf 7527109335172172431384) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 133605361377491) (lf 860268902083624972) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 118754235842598) (lf 16846315699) (lf 16846315699)) (lf 3219847))) (node (node (node (lf 2483200005) (lf 8321876003) (lf 2483200005) (lf 2483200005)) (node (lf 65424767508519) (lf 1008918473160097838) (lf 65424767508519) (lf 65424767508519)) (node (lf 1117015867454570696) (lf 14967046232) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1007735) (lf 118759872987196) (lf 1007735) (lf 1007735))) (node (node (lf 1224996691971784716) (lf 1008918479804039244) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1614019) (lf 113261778272334) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 9002983962463372509196) (lf 876645) (lf 876645)) (node (lf 3326245) (lf 120960372670546) (lf 3326245) (lf 3326245))) (node (node (lf 1269899) (lf 927841584031383568) (lf 1269899) (lf 1269899)) (node (lf 8634004080183119200394) (lf 113258019799104) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726091) (lf 107759119400996) (lf 15906726091) (lf 15906726091)) (lf 3424599)) (node (node (lf 1466531) (lf 8043699234030272217112) (lf 1466531) (lf 1466531)) (node (lf 7852417093) (lf 1098983321835044876) (lf 7852417093) (lf 7852417093)) (node (lf 2023543) (lf 9003001993354556440618) (lf 2023543) (lf 2023543)) (lf 107212584452112))) (node (node (node (lf 1253511) (lf 119859855130714) (lf 1253511) (lf 1253511)) (node (lf 1405189058732695606) (lf 123153624596526) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 121510733439131) (lf 120959097700444) (lf 121510733439131) (lf 121510733439131)) (node (lf 1958079) (lf 7748524331441874059332) (lf 1958079) (lf 1958079))) (node (node (lf 7748434236364146507923) (lf 119859854671962) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 47833655336967) (lf 9150422830154240180278) (lf 47833655336967) (lf 47833655336967)) (node (lf 1925315) (lf 103364025614356) (lf 1925315) (lf 1925315)) (node (lf 3326259) (lf 9002984000946279481426) (lf 3326259) (lf 3326259))) (node (node (lf 14832377997) (lf 98966247424024) (lf 14832377997) (lf 14832377997)) (node (lf 121509793849541) (lf 8265105225299742343240) (lf 121509793849541) (lf 121509793849541)) (node (lf 13429788193594314358860) (lf 1062968266563715108) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3514795)) (node (node (lf 10994736881380117200906) (lf 100067638165550) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12544308438262711091220) (lf 516134) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 16577650871) (lf 882808885621522488) (lf 16577650871) (lf 16577650871)) (lf 13087146000))) (node (node (node (lf 13624254603) (lf 100066497888310) (lf 13624254603) (lf 13624254603)) (node (lf 9224227824150620029098) (lf 900822192135667770) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321741) (lf 97865930522636) (lf 6510321741) (lf 6510321741)) (node (lf 3187075) (lf 8707809066472044118084) (lf 3187075) (lf 3187075))) (node (node (lf 5838659603) (lf 963853888912556048) (lf 5838659603) (lf 5838659603)) (node (lf 8486466154191170060422) (lf 918834387863830582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 972858890352525332) (lf 16443613413) (lf 16443613413)) (lf 3506497)) (node (node (lf 221199) (lf 900818891721736216) (lf 221199) (lf 221199)) (node (lf 61028197556295) (lf 981896877275037772) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723052) (lf 945863679390810150) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3408241)) (node (node (lf 11142328850567594819598) (lf 963870381587218478) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 11946156082) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284696) (lf 990902974870536248) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 1008913529116033048)))) (node (node (node (node (lf 1204359) (lf 112155286683683) (lf 1204359) (lf 1204359)) (node (lf 103915996995733) (lf 119852807749678) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526963769369) (lf 13288333382) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727329366109) (lf 7748515319844572790844) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1679501) (lf 13087146048) (lf 1679501) (lf 1679501)) (node (lf 1564855) (lf 109963243290696) (lf 1564855) (lf 1564855)) (node (lf 12986944728738600517664) (lf 7969903243938975268876) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3424537) (lf 118760812511306) (lf 3424537) (lf 3424537))) (node (node (lf 119307280507029) (lf 12080119824) (lf 119307280507029) (lf 119307280507029)) (node (lf 99740291179273090748661770) (lf 1008916274136809536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196226605860044872) (lf 891816085010481188) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3391821)) (node (node (lf 6509830169) (lf 927825091357048856) (lf 6509830169) (lf 6509830169)) (node (lf 1089990970954113218) (lf 882810539720867852) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389566579) (lf 7305793452179133595690) (lf 8389566579) (lf 8389566579)) (lf 3441021))) (node (node (node (lf 1220741) (lf 100067639058486) (lf 1220741) (lf 1220741)) (node (lf 93696104730989123407855638) (lf 1117005965339246638) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9150593986187843141784) (lf 1564776) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2105595) (lf 134153036005436) (lf 2105595) (lf 2105595))) (node (node (lf 3422724115) (lf 981897981551394894) (lf 3422724115) (lf 3422724115)) (node (lf 1613893) (lf 1008926175378800730) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 945837291111481364) (lf 942187) (lf 942187)) (node (lf 3309863) (lf 120960775323736) (lf 3309863) (lf 3309863))) (node (node (lf 14698111123) (lf 113254932676624) (lf 14698111123) (lf 14698111123)) (node (lf 51132458688581) (lf 123152819290176) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846250187) (lf 945864778902454308) (lf 16846250187) (lf 16846250187)) (lf 3391835)) (node (node (lf 1315106069256880132) (lf 918817895189413912) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7852499033) (lf 9932890132) (lf 7852499033) (lf 7852499033)) (node (lf 8121147447) (lf 846774593460338738) (lf 8121147447) (lf 8121147447)) (lf 107214597963792))) (node (node (node (lf 1646745) (lf 12080930940) (lf 1646745) (lf 1646745)) (node (lf 33539064487979) (lf 837769598329110582) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675210) (lf 81373255860236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067569) (lf 8117477227315245695044) (lf 8658067569) (lf 8658067569))) (node (node (lf 1243006692703223812) (lf 136352529055856) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 98531217785703672605851654) (lf 1008906378532094006) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 882786897804951572) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277113) (lf 9003002018643323879512) (lf 3277113) (lf 3277113))) (node (node (lf 14832607381) (lf 900803493190025240) (lf 14832607381) (lf 14832607381)) (node (lf 121509793849485) (lf 981894677446475848) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 1099008059235991588) (lf 1957999) (lf 1957999)) (lf 3228003)) (node (node (lf 1053944578863022218) (lf 112162266251310) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 103366625961301253300994070) (lf 105014769418282) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440295481) (lf 103361072824376) (lf 66528440295481) (lf 66528440295481)) (lf 89620398587928))) (node (node (node (lf 13624369291) (lf 918841538850160698) (lf 13624369291) (lf 13624369291)) (node (lf 1548349) (lf 102266661896250) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441861196) (lf 9395699724) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3293443) (lf 8707836088069808390212) (lf 3293443) (lf 3293443))) (node (node (lf 12282175639) (lf 1116976278524854288) (lf 12282175639) (lf 12282175639)) (node (lf 57729259987013) (lf 1008906380411404342) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 3758407716) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 1319067) (lf 981883685014552600) (lf 1319067) (lf 1319067)) (node (lf 113813078204559) (lf 112158508449868) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986913395) (lf 13288128550) (lf 7986913395) (lf 7986913395)) (lf 3506545)) (node (node (lf 11289920813158002606098) (lf 1116992771199516718) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8120901719) (lf 1564728) (lf 8120901719) (lf 8120901719)) (node (lf 140754200461528) (lf 14496235576) (lf 140754200461528) (lf 140754200461528)) (lf 107212585271320))))) (node (node (node (node (node (lf 286725) (lf 100060054863918) (lf 286725) (lf 286725)) (node (lf 102816485367955) (lf 927843783054671918) (lf 102816485367955) (lf 102816485367955)) (node (lf 66526426882121) (lf 105015977771068) (lf 66526426882121) (lf 66526426882121)) (node (lf 8255135803) (lf 972892974139195448) (lf 8255135803) (lf 8255135803))) (node (node (lf 42332338626565) (lf 102265521045562) (lf 42332338626565) (lf 42332338626565)) (node (lf 173731159212093) (lf 113261777895488) (lf 173731159212093) (lf 173731159212093)) (node (lf 123160135155916) (lf 1062926485121597452) (lf 123160135155916) (lf 123160135155916)) (node (lf 3326221) (lf 1098986069003403332) (lf 3326221) (lf 3326221))) (node (node (lf 14429642887) (lf 4295344144) (lf 14429642887) (lf 14429642887)) (node (lf 119310502125765) (lf 1008908577555349562) (lf 119310502125765) (lf 119310502125765)) (node (lf 6912794663) (lf 846774590507466788) (lf 6912794663) (lf 6912794663)) (lf 3227975)) (node (node (lf 1269911) (lf 7379517368183718068248) (lf 1269911) (lf 1269911)) (node (lf 1071978770998018190) (lf 1117010363654537302) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7718199347) (lf 14496235558) (lf 7718199347) (lf 7718199347)) (lf 3252619))) (node (node (node (lf 1335443) (lf 117660831105070) (lf 1335443) (lf 1335443)) (node (lf 134153036538034) (lf 918844280247222318) (lf 134153036538034) (lf 134153036538034)) (node (lf 136903762043081) (lf 14966931530) (lf 136903762043081) (lf 136903762043081)) (node (lf 114852675792889672658419772) (lf 108864268189756) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5301739535) (lf 1008916280780783688) (lf 5301739535) (lf 5301739535)) (node (lf 11806492703664705601568) (lf 1008918478797406284) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 123709890961569) (lf 120955675049996) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490079) (lf 7969939306820854759498) (lf 3490079) (lf 3490079))) (node (node (lf 14563942553) (lf 123157382692880) (lf 14563942553) (lf 14563942553)) (node (lf 113813212455051) (lf 963882476215304256) (lf 113813212455051) (lf 113813212455051)) (node (lf 7315742795) (lf 1062952873400696868) (lf 7315742795) (lf 7315742795)) (lf 3490127)) (node (node (lf 1843361) (lf 7896107267041817853976) (lf 1843361) (lf 1843361)) (node (lf 6241853523) (lf 9396019212) (lf 6241853523) (lf 6241853523)) (node (lf 136905641205941) (lf 8117477213021594533930) (lf 136905641205941) (lf 136905641205941)) (lf 3383707))) (node (node (node (lf 1105927) (lf 12080119843) (lf 1105927) (lf 1105927)) (node (lf 1107989974220161174) (lf 117656066375726) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 50033349713947) (lf 15838576735) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056439) (lf 9002983988851651575868) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 1008923977362178134) (lf 12013707411) (lf 12013707411)) (node (lf 1026932878649893058) (lf 1117015864970772576) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876163) (lf 945837291111497748) (lf 1876163) (lf 1876163)) (node (lf 3408175) (lf 129757136912476) (lf 3408175) (lf 3408175))) (node (node (lf 12684845205) (lf 109959484866576) (lf 12684845205) (lf 12684845205)) (node (lf 59928551710733) (lf 136347764326464) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722712141) (lf 14764703780) (lf 62129722712141) (lf 62129722712141)) (lf 3342685)) (node (node (lf 10847144907794593103878) (lf 9150548914451132366872) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7852499013) (lf 122608700391460) (lf 7852499013) (lf 7852499013)) (node (lf 16712130791) (lf 115460666966066) (lf 16712130791) (lf 16712130791)) (lf 109964249595920))) (node (node (node (lf 2885787659) (lf 900827140072210486) (lf 2885787659) (lf 2885787659)) (node (lf 94905178124558541550665754) (lf 963870387895713846) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 9395535884) (lf 1810525) (lf 1810525)) (node (lf 8658034753) (lf 118760409858116) (lf 8658034753) (lf 8658034753))) (node (node (lf 12147957909) (lf 98966247243792) (lf 12147957909) (lf 12147957909)) (node (lf 127008023060679) (lf 900819988549009462) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 118757188632596) (lf 7047258149) (lf 7047258149)) (node (lf 3277117) (lf 1099008059235991656) (lf 3277117) (lf 3277117))) (node (node (lf 990895282853200012) (lf 1008889885857529880) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1062970472097464516) (lf 1117002666804641864) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449731119) (lf 891816085010481190) (lf 7449731119) (lf 7449731119)) (lf 3342697)) (node (node (lf 1941693) (lf 136351522422830) (lf 1941693) (lf 1941693)) (node (lf 119311441748119) (lf 14966669354) (lf 119311441748119) (lf 119311441748119)) (node (lf 70926621024345) (lf 945863679390810168) (lf 70926621024345) (lf 70926621024345)) (lf 107212584779800)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102259078152238) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 133603213631667) (lf 102262098051118) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120967257) (lf 13154115652) (lf 8120967257) (lf 8120967257)) (node (lf 16846250171) (lf 1062970465587003448) (lf 16846250171) (lf 16846250171))) (node (node (lf 1207006482449645572) (lf 112163272884288) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1548469) (lf 12080513088) (lf 1548469) (lf 1548469)) (node (lf 778319) (lf 7453367388276404027404) (lf 778319) (lf 778319)) (node (lf 3490065) (lf 118760544075846) (lf 3490065) (lf 3490065))) (node (node (lf 31337759301653) (lf 119852807602192) (lf 31337759301653) (lf 31337759301653)) (node (lf 118760746303684) (lf 900822188377571386) (lf 118760746303684) (lf 118760746303684)) (node (lf 66528037642343) (lf 458788) (lf 66528037642343) (lf 66528037642343)) (lf 3408201)) (node (node (lf 1237135) (lf 819738702581776408) (lf 1237135) (lf 1237135)) (node (lf 7718232147) (lf 105013293342740) (lf 7718232147) (lf 7718232147)) (node (lf 16443662515) (lf 16375513126) (lf 16443662515) (lf 16443662515)) (lf 3506553))) (node (node (node (lf 1409392645) (lf 10939662382) (lf 1409392645) (lf 1409392645)) (node (lf 1499191) (lf 1117002666804314158) (lf 1499191) (lf 1499191)) (node (lf 123709622395033) (lf 14966997074) (lf 123709622395033) (lf 123709622395033)) (node (lf 114852675792886373586534460) (lf 7969903270327254335548) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 113259295359110) (lf 927853686511222860) (lf 113259295359110) (lf 113259295359110)) (node (lf 581699) (lf 963883582035247182) (lf 581699) (lf 581699)) (node (lf 1153045214564941984) (lf 7969939272735994298380) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227941) (lf 9002983996548232970314) (lf 3227941) (lf 3227941))) (node (node (lf 6107127827) (lf 100059853537296) (lf 6107127827) (lf 6107127827)) (node (lf 129206509461643) (lf 1117004865827602496) (lf 129206509461643) (lf 129206509461643)) (node (lf 7181262891) (lf 945863679390810148) (lf 7181262891) (lf 7181262891)) (lf 3424597)) (node (node (lf 352291) (lf 900803496679899160) (lf 352291) (lf 352291)) (node (lf 6241804357) (lf 990896930777956364) (lf 6241804357) (lf 6241804357)) (node (lf 1117027414004498612) (lf 11409358890) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3506559))) (node (node (node (lf 1630343) (lf 113262785364046) (lf 1630343) (lf 1630343)) (node (lf 66524279136281) (lf 119855089664046) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825607806998102042) (lf 16375513183) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2023647) (lf 1098981670956892220) (lf 2023647) (lf 2023647))) (node (node (lf 12013756563) (lf 1008926176385433690) (lf 12013756563) (lf 12013756563)) (node (lf 1026932878448541828) (lf 136351522455672) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892547) (lf 882786895388934164) (lf 1892547) (lf 1892547)) (node (lf 3195187) (lf 134156257230956) (lf 3195187) (lf 3195187))) (node (node (lf 10805747853) (lf 117656066375696) (lf 10805747853) (lf 10805747853)) (node (lf 59929625468941) (lf 918844282663174216) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429734148749317144652) (lf 972892974139195428) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3440993)) (node (node (lf 32438747488267) (lf 1008889887736987672) (lf 32438747488267) (lf 32438747488267)) (node (lf 12544308438262711205956) (lf 1826852) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 16577880247) (lf 129754318340146) (lf 16577880247) (lf 16577880247)) (lf 119859854393360))) (node (node (node (lf 5033517067) (lf 1008913531129298998) (lf 5033517067) (lf 5033517067)) (node (lf 102816351084699) (lf 1116992775226589238) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869901) (lf 909804095509151756) (lf 6241869901) (lf 6241869901)) (node (lf 17249018081) (lf 134153572876356) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237015) (lf 900803493189845008) (lf 1237015) (lf 1237015)) (node (lf 8486466157489772093634) (lf 8265060179407863906358) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852564549) (lf 134150351650836) (lf 7852564549) (lf 7852564549)) (lf 3408193)) (node (node (lf 270359) (lf 819754098428919832) (lf 270359) (lf 270359)) (node (lf 8707854107422429315212) (lf 9150548943038434689100) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946281) (lf 103361072824358) (lf 62129856946281) (lf 62129856946281)) (lf 3342701)) (node (node (lf 61026049810471) (lf 900819985864507438) (lf 61026049810471) (lf 61026049810471)) (node (lf 8191327264458147414166) (lf 882810542271004722) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445145505848) (lf 13288128568) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 927848735823216664)))) (node (node (node (node (lf 1335429) (lf 4496818222) (lf 1335429) (lf 1335429)) (node (lf 8929043885775664726162) (lf 112155286831150) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8120901657) (lf 1062972120760156228) (lf 8120901657) (lf 8120901657)) (node (lf 68727732019261) (lf 1099008059235991608) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 13758472331) (lf 123156241842240) (lf 13758472331) (lf 13758472331)) (node (lf 516151) (lf 927851486481334344) (lf 516151) (lf 516151)) (node (lf 1827023) (lf 8707745985290935238668) (lf 1827023) (lf 1827023)) (node (lf 3326229) (lf 134153707094086) (lf 3326229) (lf 3326229))) (node (node (lf 84628054252200188107210772) (lf 8321875984) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 50033081278475) (lf 102262903799866) (lf 50033081278475) (lf 50033081278475)) (node (lf 13282196226605860044900) (lf 129749620293668) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162443)) (node (node (lf 1318945) (lf 8264979098121896673304) (lf 1318945) (lf 1318945)) (node (lf 120410953375891) (lf 860280996711710732) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 1062968266563715110) (lf 16309182643) (lf 16309182643)) (lf 3375485))) (node (node (node (lf 4630683653) (lf 10939760686) (lf 4630683653) (lf 4630683653)) (node (lf 30239992635415) (lf 112157702848558) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008925627905540248) (lf 14765514844) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007727) (lf 120958896275516) (lf 1007727) (lf 1007727))) (node (node (lf 149535729000462) (lf 112163273179212) (lf 149535729000462) (lf 149535729000462)) (node (lf 1630403) (lf 1008923976355545174) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 8707854071681992327180) (lf 942181) (lf 942181)) (node (lf 3162407) (lf 14093713490) (lf 3162407) (lf 3162407))) (node (node (lf 1532059) (lf 1116992771199516688) (lf 1532059) (lf 1532059)) (node (lf 8634058123378647646346) (lf 1008923970718318656) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726059) (lf 1062957271447273508) (lf 15906726059) (lf 15906726059)) (lf 3490135)) (node (node (lf 160531180961796) (lf 8265060162915189489688) (lf 160531180961796) (lf 160531180961796)) (node (lf 5570600981) (lf 882810540257738772) (lf 5570600981) (lf 5570600981)) (node (lf 8121147507) (lf 846774590507515954) (lf 8121147507) (lf 8121147507)) (lf 13086605328))) (node (node (node (lf 1646727) (lf 123158390014048) (lf 1646727) (lf 1646727)) (node (lf 1405189058262908952) (lf 136347495825454) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 138003542139083) (lf 1062970471157170268) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445859000902036996286) (lf 7969885260326791331908) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1220629) (lf 123158389456992) (lf 1220629) (lf 1220629)) (node (lf 56630687948871) (lf 900819985864589366) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925283) (lf 107762072190996) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 8707854110164899299410) (lf 3424567) (lf 3424567))) (node (node (lf 14832607393) (lf 819738698689396760) (lf 14832607393) (lf 14832607393)) (node (lf 130305886871749) (lf 963880278936961096) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726093) (lf 1098997064119549988) (lf 15906726093) (lf 15906726093)) (lf 3539297)) (node (node (lf 12550758539) (lf 102266661453870) (lf 12550758539) (lf 12550758539)) (node (lf 1761367) (lf 1564710) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 12616958008) (lf 2039929) (lf 2039929)) (lf 136352529055760))) (node (node (node (lf 11476787339) (lf 107214598537270) (lf 11476787339) (lf 11476787339)) (node (lf 9224227824150620029082) (lf 918836590645182522) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389402717) (lf 846753699786588172) (lf 8389402717) (lf 8389402717)) (node (lf 3219847) (lf 9002956971651933814852) (lf 3219847) (lf 3219847))) (node (node (lf 5838921751) (lf 981868287690473488) (lf 5838921751) (lf 5838921751)) (node (lf 8486466157489704943750) (lf 9150512902146787754038) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676933) (lf 8707836061681529323540) (lf 15906676933) (lf 15906676933)) (lf 3522881)) (node (node (lf 516123) (lf 918833290231250968) (lf 516123) (lf 516123)) (node (lf 12322920488879339945998) (lf 9150593979034708475980) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200723048) (lf 972885277557686310) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3441009)) (node (node (lf 1466419) (lf 981884780365135918) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 105015306682418) (lf 1777753) (lf 1777753)) (node (lf 140754200477940) (lf 1062960569982206008) (lf 140754200477940) (lf 140754200477940)) (lf 107212585173016)))) (node (node (node (node (lf 1597575) (lf 112161125400622) (lf 1597575) (lf 1597575)) (node (lf 134702859460787) (lf 123151745286190) (lf 134702859460787) (lf 134702859460787)) (node (lf 66526426767385) (lf 14966898758) (lf 66526426767385) (lf 66526426767385)) (node (lf 68727329366077) (lf 7969876248729490063420) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1171471) (lf 136352529055808) (lf 1171471) (lf 1171471)) (node (lf 35738222010401) (lf 109963243389000) (lf 35738222010401) (lf 35738222010401)) (node (lf 106390194929471084095537184) (lf 8117477196528920117260) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3473689) (lf 120959835799626) (lf 3473689) (lf 3473689))) (node (node (lf 14563877015) (lf 109963242962960) (lf 14563877015) (lf 14563877015)) (node (lf 99740291233316286277107722) (lf 109958679560256) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13282196226605860028488) (lf 12616957988) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3490125)) (node (node (lf 4362346513) (lf 1008889885857677336) (lf 4362346513) (lf 4362346513)) (node (lf 981902380672499858) (lf 1004410478438940684) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389599349) (lf 107763548586026) (lf 8389599349) (lf 8389599349)) (lf 3473789))) (node (node (node (lf 1613957) (lf 107214598996022) (lf 1613957) (lf 1613957)) (node (lf 93696104730989123407757334) (lf 981902372551442478) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1117015867454455960) (lf 852063) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2105591) (lf 8117513251714218213436) (lf 2105591) (lf 2105591))) (node (node (lf 5570207763) (lf 1008919579315667022) (lf 5570207763) (lf 5570207763)) (node (lf 5167980613) (lf 119858847940698) (lf 5167980613) (lf 5167980613)) (node (lf 106994141370981130044981282) (lf 972858889278357524) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162411) (lf 14496366680) (lf 3162411) (lf 3162411))) (node (node (lf 12550627467) (lf 123151745286160) (lf 12550627467) (lf 12550627467)) (node (lf 59928551710789) (lf 1117015860944044096) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846250155) (lf 13556596772) (lf 16846250155) (lf 16846250155)) (lf 3490139)) (node (node (lf 1315106069256880132) (lf 8265069170114444247064) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6241853461) (lf 14966489108) (lf 6241853461) (lf 6241853461)) (node (lf 7986896983) (lf 107764085456946) (lf 7986896983) (lf 7986896983)) (lf 102265520603152))) (node (node (node (lf 109961364422788) (lf 13087703164) (lf 109961364422788) (lf 109961364422788)) (node (lf 33539064422427) (lf 100067638247478) (lf 33539064422427) (lf 33539064422427)) (node (lf 8191345281055680184474) (lf 7969660049559096819724) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067553) (lf 909834883848290372) (lf 8658067553) (lf 8658067553))) (node (node (lf 10268876947) (lf 10939760752) (lf 10268876947) (lf 10268876947)) (node (lf 98531217821732469624815622) (lf 100063074844726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 9002893894868871446548) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 1062968266563846232) (lf 3359035) (lf 3359035))) (node (node (lf 14832607373) (lf 918817891967942680) (lf 14832607373) (lf 14832607373)) (node (lf 130306960629957) (lf 981894678251782216) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211051) (lf 11945787430) (lf 7584211051) (lf 7584211051)) (lf 3309923)) (node (node (lf 1548459) (lf 113261777895470) (lf 1548459) (lf 1548459)) (node (lf 103367511432038939215151126) (lf 882810541734133802) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926621122617) (lf 1062952873400696888) (lf 70926621122617) (lf 70926621122617)) (lf 878301993096364056))) (node (node (node (lf 13624500363) (lf 927848738104918074) (lf 13624500363) (lf 13624500363)) (node (lf 68723839311931) (lf 1116994974249844794) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890977997) (lf 945832893065134092) (lf 123709890977997) (lf 123709890977997)) (node (lf 3318163) (lf 9002983993249698086980) (lf 3318163) (lf 3318163))) (node (node (lf 14429659287) (lf 83571205406736) (lf 14429659287) (lf 14429659287)) (node (lf 57730333745223) (lf 1116992771199991862) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449944167) (lf 103358119854116) (lf 7449944167) (lf 7449944167)) (lf 3293509)) (node (node (lf 1319063) (lf 1008905282778824728) (lf 1319063) (lf 1319063)) (node (lf 131405532717199) (lf 981902374833176662) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679251) (lf 972886377069330470) (lf 7852679251) (lf 7852679251)) (lf 3539313)) (node (node (lf 11289920815357025861650) (lf 100063880069166) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5973401625) (lf 12818645048) (lf 5973401625) (lf 5973401625)) (node (lf 2056315) (lf 14764703800) (lf 2056315) (lf 2056315)) (lf 12080930862))))))
set_option maxRecDepth 524288 in
private def p28348 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12fa3adc75b097d1d663ac84be8d531d8425f46a78ebe12fa0bdc6a702f51a96352817a8d471aa40bd467d8d4605ea007c67d001d19e633c800e8ce719cc0074f87808a1c0a135c29504d509a614a8268889f122c227444b8916112a1efc48d07bd0f8e24683e287bb12341ee43e1891a0f821bcc48f06f10c6e158831a863f0ac418f431985620c6224fc489093d126e244849a893b122424e46d3856a1b4a678c1a319e10b3615a82cc9e430ad47904f7383663dca7b8c2bb1ee13e160d08f569e6f19b479b4f638a5e3d8a7a3c2b91e8d3d2615c8f489e830ae47a04f7789da06fa133c29504cd17f615785fc9e47010c7914389892e0e22775c2b91dd50b2e15a82ca88bb124c22e42c7856a0b1a19cc2b906710cce15c833286630ae41984383892e0e0a1c0c49707010e1e24b8386848b0a741224249853a09221cec2bb073909ee14d827a84eb0a6c13a4273853609ca109c1b50425085e0da8216874b0aec1d2439f85760e7a17ac2b705e90fd624a83f487e712541f943f1892a0fc2121c29d0485091e14e8246843706d410d4215836a085210cc1b5043107760d981dc85ef0adc17b42f3856e0bca177c2b705dd0bc615b82f0866b0ae419a433785720cda1d1c2bb07450fb624a83ec87df12541f744ad892212b2232c49308c91186249846088bf124c22f44638926118a6f5c2b91bd512ae24884aa8953124425444af892212ba7b6c2bb1ed93c7624a8f1c82d706d40b54f27853a3c9a777c0451e0d35ee08b8ccb8e9e1a763c6869c9987330c6658d99078635ea39bc7550e6d1b5e3c686d69aeb04dc0b04cc7998e3dda369c4f70da533c6244866d093d336609f8eee999333241d583c507823362664ccc907720ed466d4cc999e20f3473843a185760e82661ccc31aee0f346644cc3878a0f046614cc79f0a331c1e68d749f0b0ee41da8cc282df19942468f83071a1cec39e87a70f361d2c3998f6102de0f7a7bac1a31ee93e0e0988607071a112a660ccc11a5e32e41d98d328947122425142cd807e0b327c0c417081e0ff44e24f7f853a03f41214f7d8e9e1e2e3c6878a99bf337c73f83ad1ced33ee67d8e83076e3b621d0c59707413dee09a809302c13de624a85d105ce0fca7bbcccb1b260edc6bd43a181a60e827bac4890cda127c79c82a69ee70ae42a084dc9e43010c7904277853609da167c355059d3dc606483a29edf125424884389edb124c24a839c83fb06c40fe4d51857603241d04cc19aa232f41d78cc09aa30f241db8d50996f0aec1d04ca1814a07d213cc29b04f1327e09b8166992f139428d4c95835e019c0ea4c8f883e2d52537c40b080a10245b14983930629bc64a833f196d29be4c18a6f067a325a537c3431307328464f8349191d25be4b7898314be094453749838496093c548496f930625bc12689729ed7191c31e85fa9ed319743144f67868a0d047404f658536162c2c782749ec706bc03781d48dff1d2437f46958e921a5234bc6eb0d2d3d86207849e9ebf06847aec0a51eb71d44346c77b0d1a02da7acc565053202940f947758cba180c2a584730c5615d43cc879b0ee93d5e244866909413d56274861f0aa53d4e2768529035e019c0df81d31ea31afc3554f4f80de074a366c7930d9908f614b823c9e6f0a4c79b4f4d9cce0d2475e421180563be410882469e97399c1a68ca49e9301d41994f47827204d419946c58f4e1b12788cf110e413d0e7a28e6d1e8639627a2cf4506820cfc6554f459d460d3464d4f43868e0cfc6484f4180ea0cda79fcf3f1cda0d2c6554f3f86920d3c6484f3d994e3b1c1a68e689e7712240d18f3709423ce637a87538eaa1d4a79bc1a30551099e303813104cd05ae2cb80d3042d05a60b4817d02d506f627381bc8bfb141c02482de8bf317f431f85f89e6b1dac3574f338e621e9c34c4f318c3a0d3c2a94f2f8cea1bea0dcc1ab037106fe0d58031037d3cb6294854e9e570694094476b8f0e1daa33fc6ff0cfe3ca635981ba9e4f175408482468e2f1c5c3c986fa9e4b048408d81949e4713642628f2186c20b3a78fc4f1037d3c762ea810907e13c6e35886938ee21a4a78cc5ef0aab1a843aa878e8963124425840c5857203122a8c555096a154278bc5270686154a062c54100fe0cd2003c007000a3c5a061c0c501860652786c24d0a351ade78686b685930ad41644ef3836a08847794f178b0207f21c2c49707093c5635e870b8e921c2a789c63b0aee1e94788c7a70ee53c3e3c987168e070ad416746758cea1c0a786c7930ec53c1e15a8f068d7f1e4c35f47658a060b72369c35f059d19de33b87648cf719ec36947058cee1c12785c2b505991ae635c87950d9d1da62a987170f261da2784c7950d713c1e27c82ce9a37079468d4f058f261ada368c6d10d831e1c3604f038a0a146a780c0b91dff1d4477ec77b0d193bee081810700553be6082810100553bde07d80f9005516ce05280b6854f0a4c15345ad8b6613142d64ef58822103c1fc89c69de7031c2c782169bef05fc0c3816696ef26ec5bb840516dd37ae09a8139066d378e6f58df7069a378a6f5c347068237aa778c1810312059a0ddc1ab03753bbe322863d03ae09e2776c8b3071a22c2720c6450c7a04dc13b4e3185760ae415a8e251c623904725833d088622ca775c04306b20b3a774c1a30549) (q (ReplayFast.packedGroup 6 0x1aa2115c1f70b3208aa844c7790c75421e77c802b0406091a773c20704ed323e6478e130bca3b9a647c5e10bd2385a537ca6f139a26a420389c494df29bc6478b80a107103c20689aca103420c20d9080a10b04241fa5083a1062d6420e89a6a107100c20289aca103106420089c6a0ff16ec2f64eb18266058272ec9830f1a39741a68eb0a0fb10745bb4ead81a203340ca4cb39d5a32cc1a08e7ca0f703c40798aeca0f304dc1458160a0ef0a6c09b8194a0eb12042575073826e09e2194c1390652118a838c47708223dd2823c0f7208d41be02280eca0db09a4153906b8dc21bba81dd03b05813e8e0d18fa29f8f181c7e350698b1e16ba833c19f1eb219ac36286ed055140a63ae9028a0cb3bfc05a502ba05602d282fd05f027a084a82fc16b20be0852831c6030c55418632385cf0baa3544230505f8b2a11827a7c4771e9d417601e805ea0b70404121505986ee415e3928750a0ab02741468c9ea0a702740b05051818e084a7b4c10907e53d3e7b48f4f1f09413e07f83f2a09b127c7a786289ec3197c7b0504b85760ae422f5049826e0592823c5c304794116195814108c5410619190409feb3fd43915043827a06527c5cf8b016d410631e864108c606241c2503f8cee1d6a81ec6870e0140ee28d86fd8cee1bf2818c41119e1408e01e80eca02b0b441c14ff38c1e076413c4fd985364052791c03d1e7600aa567c03f05912b2e34e86f105512b1e28582f4955704e424081669523075c8184a7f99da3b3c1e683b91cda3ae40218f230592279e210839c92572b3c5658a910cc229fc04e8aab010624ac0cf903513cd2b0639e874c94ff2b3c5658a9120462b1c53f8aab0a962a44330892b13ce15942ba8fd90ef929fe0d38ff3090a059c64f813914fe2b0413f84711c6d40e63628f59206f07340f550358a964012819c7310e96128a818c20d005540be099813500551c5607881188d231a4438a502d8b1a3542815cefd0d4940a63b98574a04f18fc124502583ba07aa811cacb1256279c810c477203f3d7c7c2501d8cc209fc7e5501b8b9a195a80cc313202f159c1bb50158c1609dc2c8c5910cad404e2b381f2a023146c807c6770d5940362c08758a0171bd43a984a2a01300cc047453f8a7e0772803c60f04f1401605285651dd1400e05280b4a0030afc72c4fff89f23c2a7fec6611ff70a9c3158ff98f061bba7fbc0e501be00aa7fac73507c13fce4958ff3033e2a427f9cacb04fa2a447d486f50d1e1cfc4f34fb382723eca7f8c1a31f413fbe0d1827d1f413e567ca85749fdb09244b74feb86220dda7f4c04305913f9e20d80b91fcb3bfc2514fe38d8a1a227f0c607062611327c9cf9302313f7e77c82489fbb02a41bc4fdb8dea3f66347873e9faf18442324fd585a63f4e2e18fd181ee0f827e7c0fd048d3e762b18f9c9f9b02947e5c2a71f4a02d27e4cf970ae93f1e098844c9f8b03f41244f619ec212827e1c4f7058d3f0607981189f7f069c24284ae9f7b04e42314fbb8ac60dda7dcc3b91cc93ede301844c9f6b1bac3d04fb38646118a7d8c4ed1eee3ebe79a85529f5b05e40894fab864618ce0a1861108c515e632683f28ae715e431985729f5319ac1534fa7816e3e9634786f49f4719b41534fa18cda0a9c7cfcf3909413e7605383769f37079c0f283709f33158c16983789f2f1bdc3bf4f959f1e128a7c9c6a10de93e462508f8f8ea61df27c6ccdf016d3e2e39086889f13159c0fa4f83816e337c2bb444b8c06112a7b3c3411a593d863158f4f8f061d3279fcf5b1f091a9e37f86a69e7b03cc08b4f3b809601340ca4f31801e1a9a780cf011f093c7e0bd87609dd302d42ba8cdf8d221dfa650c2e307e51ec605380b68f5f034c2cb821884230a7410847ad89ea156a0b7c5bb02dd1eae6648cde8f4f19947b0479b89d23cc23ccc2931e751e5679f8f3c8f27122c7c1478d868e3d9a167c2b9059d1e1e14c8ca08ef714bc7a74765855e1d923aac0351e3d1d2627881ba837b06ac0de41f9836207e20dbc1ab036d0aa614982a883e70a640f941d1835e07420eac1af03a9074e0d781d286430ac4190473f833e16ca250c48909410b6615782d885bf0abc16f423f852e08fa0e4c1ad039107160d681c4838f06b40e341cb835a072a0fac29903e90c76158831c83e30a640f841ff836207fa0fdc1b103f51be61498ee8854b0a4c15242a385260a8a160c2ad05810b6e15782da85bb0abc16e42e1855e0b821c9c2b307251136245844c86ef123c1bb444989161122351c6f90d451bde37c86f68d231be4348417b8eaa05ea38fc7550e3d1c9e3aa87268dd71d5439f468f8eaa1a3a350c7550d411ba637586e88d6b1bac35a46878dd61a1a36ac6eb0da9003e3a4800e8e8b1d243a246858e921a123bcc77b0ef11c963bd87248e271dec38946c98ef61b22397c78d0e5d1cd63c687348e231e3438847838f361e6239ec79b0e791cb63cd872c8e3b1e6c38e46e18f361b823aec7a70eb919f63d3867c8e771e9c39d47318f4e1cc2390c7a70e411b7e3d386de8ee31dc43c147438ee21d0a373c7710dcd1b763b886dc8e331e1c38c46e58f0e1b92341c7870d051b6e3ca86da8eb31e4c3ac46738f2619ca394c7930e5118ee3d6863a8f531ec431d47a58f5218ea3b0c7af0c751d7e3d5863a8ebb1e9431d44bf8eba) (ReplayFast.packedGroup 6 0x1a1e2218bbf18124594380868722720cec047806917914596248849322ca0cec243516598124574620917b178d30268ae8c410922124c2738031090e0cec8bc870122f63024034808f217645928bdc2c105fa0c0460f914f186945e60189126a2ef163c11081eca2eb068c33682a91e7233c281ed03d0581110e5df9143185e110c61d83b118a145ce3938376a29f125424b914ea2e3029c0d0916f9fca02da8b6d1431825459e06382188887110c8b3516b9f1e15d2221cc27187645048b58443185d45ae0418185031a059c248849304462af4249916988ee2b0a8b3c083030a06340b1516589ce06fa8b1c58f018e088410c51618bd61e2c3af515f8092141c16e50d1808613dc868515d86be456e27b8f86a2b3124c24b807f0a820ce28abc58f043145561aa91538926125c19983310026130c3815151818e03b2809c0a92025453e1859136a29b19a47c2914b9f1e15da33cc6830cf1452633582a2a28f3fe4314514588162ada8a1c495092644fa8a0c58d1ed944fe064839ea27b124c24b913b8a6a0cc289cc4910926121a89bc04f05e144c6079866704a23e4c1544ffb8c22050c13c47a78cc2180c7fd46fd891211dc2cf87a71efa17b228cc6fd0a31437e18084e52249071e02481c69e531a1479450858a6a0cd2834c541066d2fbe09c848697bf121c5dbc13908c92ed621f85c9086d0c76034852706392eb62f18d0e863b0d1c18e4bab8a5206ec7a88c9497430d341604b9d80fa01fc13c4b9b8baa42123b4c04f05ed1b960348527068e1da418e467b83760a1437286ae896f075c09f827283f303040ff8b930375001600284b703721aac35f86cd03f100160fd80050cf61ac40db4b99844241a25cbc1bb03923c243564b958b1a2e3e2288f7083f307ec0fc84bd001a07520e7c667054a1e442f641c18382073c5c74b938d9a1aaa5c7c1e51739073e0e08bcb18562f5c01c84f303ca2e645ca80bd039e2e5c5cd823103761aac78286cd03fa12ec2bd858703922eac023804917422e3c1e18bac971f0a6c18583e505ea32dc265802103b9210e19f8bb0839f02f42798039076e0f241e183cd17562ebc5d68bb50b1a2e6c5eb823103761aac78286cd1e1e07f40fc84bd097607140e481cf008e01245d0830b07ca0bc41ce8373088211441908ba2852313cc01c81ba8383070460141ed89ea16c20e0c183031605845e58c2b171e2edc1128c2b17de02f401a8b9317ae06b414d8291053a07845ef825d1086275c5398a5d03da08dc0e0909d0d5619cc48d806d22612f761188256971f08945c74b91833e19b47f34b8f97e62f5c14d829d171e2e441188a5d14be09fc5384bc189ea42e25c8c1e117b92e3e279803917ae0a6c148829d04ba06ec4eb8a7314ba1aac0f682370d7e2e445c781e912362f040cf852903aa01b48154b9184ba0a6c14e8a5d17ae275c11b823103da070453982ad035a0a4405e867300da2e44898891a8f231bdc3c8435d86ba437a36ac1ff0d531b5435451358cce17b43c886f7055144ce26184d30b5144c60cf902aa03b02940cf901c8f031e042d1512f9e0a071a896c28f045944ae2c7821f042944a6126825112ad3ba62a58ee89857433414e8c0d22523bcc61583b5189944a65dd8c0d219a0edc61551278d6a06f23cdc5290f35153e79a854e8edf153c875876ea24b17a428d51238a061462890c58d196d43b631190eca23f2b5c1278b20982b134c0ee4bc5982a139c2728bc4982b30542798bd0a23708b488d8226a23b19dc28b50e5a1ca1d9a889c4c12225446e14d829d2233031c10d511781e641fc88ac555022d444e265855aa22313d42d484d30ab5443e27a85a8a21b11441ce510b8c8a19442fb51038072440c0dd51098bc624aa883c033058240f4860510580220074076500fa01e145a881c6ad0cee42c2880c5470eb143fe033808aa1fb43ac354467f8cfe0b0287dc54100fe077287cc7370ec1422e2c3908aa07f40fc28d50f7a01e146283ec5290eb12dde5bb8b6d20fa26ca87ac52f063943ce4dd90f1a1e22bca5bbc3d716ee100c20589b6a1e3092c1278b2ea023139c80881bca1df23a412688eca1db13b40dd8f351e2d43ae35a81baa1d3153c873c76f21cb1ad40dc50e380d243863598685011d0b6628182d8a1bf11447a050dd87ca436e02782f4a1b301bc297831ea1af01a40474f2189f23c8286ac6b10ee2168a869c9ed049e256a868c3630e051a4e34986b12139433e2c685a8a19b0a6c14e90cb81a6165c10d50c98a6a156a863c1e5045943163b5854c96870d8c1654005800600140ea86d103fd2b7e5a1824f15bd430e2c78214a183019c04750bf84ba42f62948c94a1771a0c35750b98b1a16c285bc4f706be0b1a85ac4f9059942ce2fb90ab0bf542c617e8503192d42be1f28d50a15b032407650ab89f242a618682cca14f29844ba824b150542962c68f70a14715942ba508d88164232850c2950c0a1d72829c1810312414a84fca8304fe29d27e5c66b033e3f2a3d4c6f70f510e661cc83f48b2316542c8462b8c0a18aa105c20b01aa1634114509d806a06da84dc5bb080e17aa84cc5650aed405e0549016a0b3068405390590945425e0a1861108c1413632f904ca12b19bc25450939f4a0aa2848c66d211f0684251423f8b8603dc11f508d81e616ec1ef508b8d6a))) (q (q (ReplayFast.packedGroup 6 0x24ac48e825111cd496612689d4a4af2474495824d1231475e14780e704594656324864d051208048ca8276a397472c25850ef851e089a4a0c04923ad24de01d805e925f24dc8778251049e24ba49bc94111fa092c49b5255834e12c2929ca170a962892917c417245d49467338ec1067e3a72927c28f01c6058262fc7e7049a1f7a44fccbf0062317a439c89f049621ca926c289040212da925c07b2479492621f8dfc99b700e401a8cda854b199c1524e2f991a38bc1a08e1ea48f152c77252458a963d8257fca8914e61e4c54549a18cca199c59e498f931e09344d04adf95fe2b7a921cb1f16ce09444d55241a34a421a912c48d244948fe4d383fd1359271e20a841307f6271a91ec53b03b948ee28482ee8adb13042b6508199c633b419f8cd694df42045374211a34a0842907d213241d35fe2828d7ea47309444ba52379cce3acc1d78ebc880710642018a288adb130c2b652358a720cd2919c07300e206528eec5bb05a647741f05231834a039c0b2805900aa04cc09a802b036a0892917c411082a2d8a90ec38d243948b615d909711a946be1898ea290cb167c88a4209851608248d747e78fce093c43247698ed20c3a915c303076e0f72914c2d30946415c7ee5227899a134c2b64fe1891e3f8430387a4a22b03c42de9114a44b16ec850470183621c02911c13724430a2c1008276a43f06d4122521d882e42341e9872d0e651e9639e87a4a08315ac820521b841209da90cc65b0b3e17b2665cccb0229413e8d4904ea42f1ae40ff52158c8219342d285f6820f0fc41f6810705e5484e15d82b707d948460da82bb0b2e1372102c205048d483e77d83f2a40b4814512520d8272058a905c0af032947961f991e507d9482665b8464a3ef067423a83cd23ed481e75f8e6705fa3a3a7fac0a901ee3fd2902c59f14453fd616985c31fe9480e7008def05fa37926f1c65b0b3e378a900c2bf06a547fe0798114a3fb04e424184628cf319e40475115a22a17b28fdc665094547e6010801d015d47de6bd849ca3eb080479351f381ee0f7a8f8cca90bc632b28f7c04f070547b632f8477093d3fd67fa8378a3d70e341ef51e9882e10545b34aff84a2092c57f5183a3063522799cf330231479e2108f68a3cb040c1d14da39b460bf46cf4bff97fe39ba8c1d1831a5946560c382469f3f03c48ca46f98cda3e7c37c51e38b760f828f0c6690945477e334849aa3bb05e41bc51db8a0640428ecc0c30215378e23d862e98f7378c6438c79067e31ea8ebc50705c147560a1813b0745155608c85550bd9474e0848248a3a3108c2fd512fa25e1aaa8e7c01d00bd473620d908e8cff00e433f50c5a18a1aba0e3c507038d472e0bf83f2a39305fc25851c78e7a1bba87fc59d0eb13ca60188f2921fd47160188f290119470e4d28b1904a22d428e0cb1f15ce092c4d551bf86c20b228dec04d07e909ee0a1827a9e3316f478c8714a107104484151bb8cca067420e84a28e171af438585fca3730d1c1bb4fc188163f028d5c0132355413e212904ea36f190432685a70bed46d633a82dea36735ec25151b185a60f82048c0c7042d02360488003011946be09b8276a35b1e2c3bb51ab8036017a8d4c04f05e5146628c82c0a2b304cc06a470185661c02874c4ed21d107e62c381f8a22f102c88b4fe783323f9a108c4d9042144c62349158a207101c89846fd8cb61bf27e6c4e522051c560cc87149f03067c7e6416f880605ba77acf811de945ee0d0917aa067100c81951a7806a06ea86fc50521bd406605490189fc304c47f05003833e400a7d0c1a11f41468e27991a2a34b041412443998b9a0e6283ac1a720e90ca624183289557069c5554fb389063eca3aac1ab0ea91be633686f8a34700e416051a18a0614146be519f88a20cda818c4692061467619380ab0705466e01e812501d9466601e84f906123c2a7b4c5d51ed1465e0d586730d5606da37ec40f0df946562de823ca32704e42305191834e12aa1cac6090729463e02982f0a31b061c0bf8162872b04e41ca848308c1462e24183a2a3131424179518780a206528c2c40d082223ba8c1c2fd1a752ffe74b82fd1d9900165eb8bff17d22fdc12e8231000946062c882188fe7066c08b47f18fe21fcc26e51458806451277acef5139a3bd41ff8b80a2ff029c7d3517d8d1e02da820c56909b905f623f8323208212bc0be818108c619241c2517b814a41947c247998cda1e628bcc0a70ac60de28b2c58f0b51116603e8459066d410e249904298270eb41e283c3182630628acc3f90f262b0424e5155849a092c4e651458cca41fa7a8c30d1ea144e62c081fca06719940ce90332119304e8a08c12a1ef1cc43c44f6d824a10e27a8c49509263db41cf84c5002a3c2a3bdc1ab0eaa3d443bd507da1ee06ea7b7cf6f228a25fa7b7c403083a25ea5a1c4f700862d0a780c0431e1530260d08f00979304947b74bc7835e138483e47018182161c36a4443979e2f1c6248bc908863104380834f069a30ec8aa8c108e0300c43808be78d661a148604bc9888645645f3470180621c025e3c4930886125c29a833900c244f40188c4109ce3ca4343c33b0062023a221c44318921a1c6138069068e43845e78c4118921a1c380c4e103751a1e0188bce8887110c5df915d18823024380868709ca2f1a380c033178d) (ReplayFast.packedGroup 6 0x132426d85a8a60f13e416350dd857213d486e4ca18c8218fc650413d827a00aa982c64d070d3c661278f18a6070e041c1864d2603063c1fa4fd782863f5a97fc6090c1a137297ec0451e150dee326837b07e94bee01f8702a1bb14d426e471780660c6c38b82c08e930c2c86e452f80621d22190c48f091601bc29783208beb17242fa474788fa1d1c97cc6b51eed4bde027830b25eb00f4092805e8637123c245831aa5e701d401552f180e63c9449b52ef803a32da16dc67505b54bb6247848b0a4e0c6216cc48f091a0b6218dc06906354bae064802a9ef30ad41618f78a5d3161c1c9412d8d7e01b40ea812d0ce54b9e2c381fca5cb149c18f454d8c3e13a42a6529b81524a6a37cc1a30df14b8e14e85cb0cad3c6620f8f18a5c31d7430b8574a0d301fc83452df835212aa96ec5c90bed4b6e2e883f2a5b34b5c54f485f90be4b5e2cf892aa5ab173432b859307e94b4e2c585890cad1e460cf86670f220aa27a0cf410c1e150413c52d18c0611c43124f8981523e22805c66d20154b3e335900b8346402a2e2c5c70b8a137284cc66b0e7e337c84c52cd855205e4378869d02314b2e0cf824b15961c52964c5650f0d4b1e2b18574a127067c8494e0d9c0e38341da8de89f07067c053866b0ac63e0a650c2e319424b160c78386a127424c05b52c381e616ec33382a90de21a7439a878b0fe642341dc85eca3c703cc20591e28233066408c52c18cd2423a95fc663211e1d3c3a8878b0ef217ac95ec6390aed3cde1288f36a5770fa402982f4a57317241f952b7851641ca8f2c0eb013605a2083c4c1098a041c8f283a3003a0bca959c535067148ee177923b244b142c32b51dd86da0da48d6c4f71e15422620391dc970b19bc21884ac94f3067c93d4a7589823c2a227c1a7090a12ac21784250862027424281a7095e196431e905514f229d4844827d1f36079c1b6831112564894496844f15262c5e0cf82a6889f1bd437986eb0ef22e142278a13161e46b458b52258272464c0b18d5101ca13147854b85970a2d6c52391ad8a2a4262227cac30c0e04c41c6844ea11310c4495842f159a2a7c55581a7095e1964212851515262a044f48abb15860a4c2b29099091a16ec303908894f30a3c073816894eb12140d39055085e1094218809d067616b49598a75256e069c257865914f22764544859f235929e62cf92251d9209f413f8471155629e295bc485034e415419d8a8f14fa167c13f922494eb12140d39055095e196454e909f14ea276a959c431125548966568e3d03be079c6d98ecf1a9a2a660188be71eed29d69598a751532159491286eca35b14542b291ad21354ad60cf866b22ff45fc15352b39506247c0cf8fa8a107198c841529b8ace405c94d81f4a56311c41c68ed8a3bb158c33185150aee1ddc3be873523b94abe84980b4a52b4a5467552ad806a06ec78dcf1b01b9082e26c820aa3bb1c9c8ee420b89b6082c01552ab89824a7e94f8380a55316341ce52a7890a4642952c58f043546b68d68576a54711c42cf8cfaa5430bbc94fc2f500a20e125cbc24b172d455602282c8a0db14f419846e18cc64552363c66b0aca1b1c0f9817102ea41b2363c6c70d8a1b84376826902da3ea294ed013202e4a6e39386caa53306a421892978cde12c27e4c66b1f920a8a1bbc17506ed4a5666b82fd19c13b9e03f90fb1dce00aa5a2c6690cbe2d12949c571235a17aa0b7c46902dd49f60eb927c9dc713cc77149a18cc62682102c5cf04093e7e1278f9e9fbb159c7ee42098c1608228e9c5d523a50e6608183988653183419451bd806a465a36ac1b10da92d6602791bc96ab2d545b183f916b14a467018c7d069a3792947c19d19954a361a58c7c96ab103c5aa528b91920e344685287a50e394c17f8e6aa513399c1a58ca4a313013c8c4528785f60c047495285994a3a741a08e6699e71eac66483c3075233ca941c4f705994a06284837b235149fe19e8c9aa4fb04fc93151df806e00e465d41cb8092072a8b5c66922d6477a7c8c6691f2215d27cbcf9724ed49ee7cb8fa8a207066c8814f979f2e3e3a87ac06f21e949e612e81f89e6301247984d538752354a277c4ef1ab53b8e27584e51ab13a1627384ed09e63a1276dcd4b067e34fa769c0391cc12d561fe8b549d1310fc21a80ff07e939f65aa83ff1351262e126898a9ceb3b4c73e8e89075639d2769ced307520f0476d4ed39dc60ed4769525d8afe168a72ec59724b9271e4e38e5c95b7093c56d523f8336094493b522f9d5a0e7a8aad1e10a2a452a841c5150aed397691f841707fe2d62439d1551cba09444c647e78fce21ca4e6d083245e26a420989cca4ef19ac154467f89e619fa62fc24d04a226223f3cc5f04a21f9a7c7c66b0ae915ce7c78572a497066c08a500ba0163cda7cac6691f2941360d18fa38cda128c79c8fa29cc314148084e5da2aa2bea439c8730ff12c064e9824b1601194e1a08df08a771954329853b03ba492c03b81949307167c207847720991e364c18e5d0f1a0d3c1a58e60a4eb01240e4527381ae045a938c54b0c553de67bc84dca0ff12047de47918f2241fa937c425025149b62108f1ca4d738042f08e04a4d337f4933cec30bc63afa932c5310ab5498e1448278960b180c5825261826e0a3413b525f8f061892832d0650941497606983a2a4b7)) (q (ReplayFast.packedGroup 6 0xfdc26c84c709aa133c9f387f1082a3c3445253e7a7ce231c02e88a508264a6446553e789b2131c26a84cf082210343f8805d1149232646493311162152c73a53e587f20ffc3fa53df90ae22140d293dea7c7121445c53e18cc218929efc0e71ae94f7604f8382a7b70fdc87e84170fdb00a400f8025003212143f651c9a42618fc15b82bb23920fba9ecc56511814f0e30186610c5143f615b82bb27853c261f7863f239120fe41f8b9b10a53a9e2e582448d9f08c436792e68da33c148d746cf8d9e3c248d741ff818209740ff86d11ec5395e09b82729c5338a417e8e44996732cc72b4e5b817e4ab2659c2b5056e481a64ec1ab09da149c87e4c939966327472d83471925395e72b82b91a8a0a4435986ff23463a9c9be93d902b63af29ecc2bb277f3acc1db8ce69e1b0ad415b830e993b0cfc64e4e57856a34c415b8e570f8a39ec6f48d770a06139c0dc86ab0d5a3c1433b8f0d235d1dbe276876e993b0d3464e535f84020914121864726bd4c0633f8d449d4f0ae415d833d075e3a9a411c565104549d615a82b90576396c1da8ea6a35f141c93a4cf999f20edc76a4cf390ee2e6c46648a3852e0a6440447c58f8a228a44cd3010711223e1fb8cf29033068405a47c5a35e223c44c865f0f8a068425087511dfa16cc40c51af911e2264233846d277d36a60d09064913b36a41db8ccc912b15947c8488f856a0ae44478893890a224604e8368911f223c9de8895056e0ae415d889d2662152c8d788912606224c1c68eb8a7a303fc9e853d7856a0adc15c8e8b1ca60cfc74a53d5886e2ed41fa53d383423e429e8c2b7057610941f753cf856e0aec07880f3279b21bc5cd88c6a7972e6c43453c9a792236433488dca793198c33288d6a78f0cfc74f53c58ac63e529e1c0ff07dd4f062e49212a77f412c44a53bd8902412a370c4190dc110a615b82bb01fe10a41f74b8583522e129ddc48320953b460c3817f02c939e67688e79076a3b729dcc2bb081a105420983fb0fea236482b88c6a76f06a4257504b8272412a9dac47b08de23529d9c1a501ce0592835d06b04cd4ec609980e302c944562cf841722294ebe7f4915502c543de2dd8251211a43dc2f653ad8a963e429d5c1a520ed48360d2920c930709fc4c153a988262cfa9d3c5f30ce14e9607f842b02511be653e8a8f159a09fc37c53a38b4e17e26bac28d1ae94e86124850b0baa436a9cfce671d860f34673539d99de0edc75d539b84fe18aa9ccc47b057e39a2614c34d068230a29cbc50b0b92436a181c2bf06053cce1258f328a6314c42998656a41748cc90553958ab2155c26e5393851e05a29c8c5a709f53f460ad91909e67170c0798f331fa14e3e19f8df0a71b19bc92a538b94da26041258a8e997f34c46a783b7197d3b9e87d82891dcd3a162c683a29a6f193432085fa865f02ac1974cb59d0a3b8c69b84e11a69040e08183f09963379c1d58dec995f32c465783b519694e2628585c905ed4d0e9a18ca8a70f17241f8538599ba0f14743408b80d2022a9c1d16504494df69be8e9ca703163486e537f9aae34841118cbea6fb0d04652432f865e0e129bdc35b2191415e07f85c908560fc27ccc0a708023e6482b92c0a3f706848fd53798b0207f29bbc4511cb944962829124a6eb17c421a53738a7a115c19b5371867645529b7c4f90b614db62c6936b88a20e8a9b4c5cb1f893e967d280b2a6cf092c7cb53658986134c2d8536380ba239a9b0c1651e420582993c09d02cd42fe99390be9fd71bd43938563014e3fac05386f50de61a3c3bc80b5258e020c2a1836ca037125480d52eb8b22086a774c65d1dd14af6262855a93a32b7c4e84171807a4baa05cc309216902ce0598171017117be33186f10de61e2c3bc92bd0bdd4d7e0c382769f97127c1ea872d0e993e2e0538fca9583029c7c59178889b1284560844ca437182c90d52718cba49c29aec4c1099a16c22b9c5731f0940667889018a6b7172c2fd53598836128a8a5c5650cd2452c960535788a60e729a2d34519594d5696b8aaca6a739745cd5351861a2b3a3f6c7ed0fd600aa9a7d1d308754d36495825112ed2b2e0cd8acaa6970cec15a93311e854b9e06092e6972703045c992e6a693139c0dc4f679ece34fa9a3c56d24c94d16737834d1d9d4d0e735834d1d954d0629a833690cb1f9c44788b9117621a43f6819b0cb621928ecd1d903294cfe1a08c228ca731f43298de4a67b0da49598370a6773974852822689df13942775339869a352a658c3a9078232c285dc031037642ec04453379d823a741a38ca4a66b0ff420b89c8a6674ccc5b783ff13754cce1fe841713654cc626a84c70ab54cbe2e58246a65b080c121532ba05e0582994c6610cb60952993c6bf0d563dda992c02f011d153e276854f1eed4c8e061803d01da052479253218336067c47c4ff58ace3fd20fec5050462146c3b18f050d9a072400581fc9e6306b4798531f89ee4322897d12f03753ce69608f3924ed4c76234903115821e4a98dc139034e12040b2531988e21e4a815c0a520554c5e2e483eca62b1cf43995313813a0dc20a0c481232104f60a0813ca5e700ec9795311a616189a7fcc43f08720b8c98842a58c523fe41525311a6020e1a987c1e11ff5162e2c5858d23254c360a1861104ed4c2e3d186f7054d4bee97d830ea613) (ReplayFast.packedGroup 6 0x5643f384d9098e16a43c647e78b3e23823c6c2bb1d751a6615d82b9023205644448fd7093a13642638699251616a4470859f1d751a660ac878d0d3223023c6c15905760ae408c88891fae234420c84d9098e0c4c3c6928b0fce49d42d48eae8fcf0c4c15a82b908424004454478d85760ae474d4699856e0ae415d930282b30cec24e84d9098e16a499881590b3e152c767415989b2131c2d4815902320adc15c82bb11163f5c46a934b02be056c34c88c3070219240f090728d330ae415d83131d4a338c1dc8e9a82b30cec24e84d9098e0ad415c85a926621e347f0815903c2079415b82bb1fc21a6408c888b245a0e344668b9b09b200a415c813720e609cc44c821711864ecc18987e71be91a6615a82b905763aa4739833f1dad05be15b82bb11022e6c43141598b3e491a08cc49d0232056426c84c70b52167c15a8e6f05723a9419d84c709aa0cfc2ad8ece82b3127408c8605052a0adc15d8159277a05bc459848b0d322e6c45893190dd6236445b469982de04640ac93bd1166136426385a9093a106415a82bb10d216f442a88b127a21a6495180d710c91a6620c93bd116621a42de885511624f44245865b0c0a0a543f6824f24321e243ae8823116d05be44981599172412c34c88b902de412c24e811909b2131c2d4825b0052009426a82b505720aec2cf847719f6214c10d81dd1ba636d412e8e4b02b20da20b7d04b0232136426385a904b61274014802509aa0adc15d88b308d2167c0b788b103ba2e6c6da821b1ba60974426828f1c6122e6462849d023222e445a48c58906127408c8699117322e43e247d78fae4f6441248b98c0a068c4c146998232127434c88530c0a0a54467886f0916235c679859f0cb610649ed8fb70ebe229c3c584292432093c3fa469990a6046424e84190d32231c67988cf10de215644893152631214e15b82bb1736231424e81190cb6181414a8853118e33cc46793190dd61d849ed88d690a70adc15d8b9b0d331a6426c84c70b521064659843923ae214a34cc4d9098e16a424e816f0d32475c42a4699883210e46594119893a0adc15d81191736233434c88bb1126236c0b793bb11a9224e15a82b911251a6615b82bb02322e6c466848d24be12743fc829505723f8434c88d50f261bac470866311721d849f688c28d333f8415b82bb02322e6c466848d24be12743fc829508324ef434c88db118619947ae4fe188ce412c9da48b9852a198c45c4119a4be12743fc8295083204649de904b11b6119c24486650d32230c7aec49b0e961d742b3883a8d330ae415d8bb70c920adc1c0411990ee127491488db11aa3d74245925f0ff20a5441d8fe10eba1a64245925f0ff20a5420c87610e6e224446693d10ffa232412781190fb548a646a848b24be12743fc82950cca11a495892290e954ac633284190935497e15c82bb0bfe181c5db88d4a4531d7441d8fe18aca23827aec66311c11e962dd87a50f253c6633185151e3129fe0cd927691bb29fc65148d98cc60adc15d88230ec216ec2de88d3a79622c245cc5631fc122461c691f2906715943db47d78ac6159c418449d8fae224446c88d3117211d4419841903423d7424e48d39122236415a82b911ba4f249dd88d308d2497c3a8877910661f5c8bd92292145497e44888d911ba106496087d6a453150c041836a9dcb0ad415d8e65079a3aea73accef076a335a471c2bb19c9224644888e294ff0ed4656489189b2131c2d482bb1dca4cc415a88b911ba152c73a934b11224ef40ad8a7e9dcb224419d93e291230ad415c88911dc9484e0f483689dcb136426385a91172237415a82bb11c64cc423d854b1dae3a041da8ee491330adc15c82bb0c8e192444c51b3833a46ca3fcc2b7057616ec3fc51c985720aec3ae90a10c064f9a422c2b90576181430188451fae215241fc2b7057616ec2de883ea2c306847ad51458512080411250fd8ace48a27dbccf327d610649ed851522c133ce15b82bb0b7616f49e643778e4e1bac18983771f6d2316246848b1189232e052882c91930adc15d80f301e233ca452c66508320adc15d85ed228a1fe62de8cf28fe302749c944cfa4be1d3220cc3f708320fdc3f884cf0ff2425445283f70ff242541fc83fb00ba229a3f8c4cf0fe2232426c84c7056a0aec2d4888e91931fe482584d9098e0aec07385af07fa234c471885f25611fc626783f709b2131c15a82bb2772231c22788cd0b522322267c7f907ee136426384d5099e4f948e487f1118e42544654e0b8cda198446d4419856e0aec1f7817f242618fc15a84b1061e10641fb90fd27824fa43f448cb882e232a658ccb107820ea470541ff8b0e07fa452c05d11494fbe0d28161030e04a29dcc40f119522969dc88a4a7cb126426c84c709aa133c9f284110fe14fb62ae83809157198484947f991560fdc15a82b70ff20c3c9dc88a6a7d70a6441647f987f21fe29f3c8cf1fae22129edc565105922ae3fc91c900ba1fe48e483fb07fa4a64455534b85724d2a8e4d1c907fe0fec3f451c987ee3c323fcc3f727ce4f0487e91c90ff24f6c9f147f98ff2105c20787f48ff3236420887f8a7d3229c20e88aaa3934f9c19d91c907ee0adc15d83ef030e0ae4909864708ca121a8e4c3f723924f9a20cc3f72782106420d841f11b110661fb90fd27821fd420c87f8a7cf)))) (q (q (q (ReplayFast.packedGroup 6 0x231c24693db0cd60a4c26c8029024a02dc9b486891dfa21bc36286f301ee170c7ac8b1710ae1a943ae81cd04fa089409585ff24c6086a007c00f05f2007c0b740258aca40647c7400f801e00943f487c501ea222421888a70f8e067c20c866d09461d4477e873f1035009602e800f004a1fd400787b50fee068420c82b7057219a49608751088a3bf43f793dd016d009607a82b5056e10b4187400f815203d420c831719661f14216824b08921f140cd8419196603d4216802509aa077417c82b7057204bc75380ef031e07dc1c183dd1c161274007827f11b61f6c22288c2801f382c0cd8419056e0aec15386f10dda1a7436f924b04ce127c007806f076e34f2037c0f50bae46bc782876321623522007c1ad05560ad415b82b9057634a46818d2f1a56346c02491af017e01bc63186bd005e003a24fc2b5056e0ae484e86ab1e0a3c3c8d7849f0cfe367486c8e50893f131c26a833b0ab64f5a24ec4190f822214222887e889302a420c824b0336218c437887704fe3e8a1eec0f5083232cc216842707ba1f043db87cd0fa61f2c7c4931d0d961f3c825875308ce33c21eec419196603d42168449105a22fc2b383dc8893066c20c866d088a20943eb83dc888b029c8b743dd8e7e3f8c3c341598db61ab2054c7c5049602a40ac87bd10121114437866d07ba219c8e684479dfe1cfa1eec2bb05723f5c436825b01ea106481884690e9e1d2c39a86c50e763c34213886b01e60e341ef83dd0c6a18e4224878703e646bc35d86c11ec5111607a8419062e10b46594317803e04340b7c01900bd05660b781590f7505be07a87c502de0c5a1bac66f085a17ea18bc801062e043407a8419003e0064214875106e910a677e873e86eb423c42b8cb3085a017a18bc66b10b505660b780f481531f1412581590152027c15b82b9014a029c4008317104902a60ac809f056e0ae43db87bb01520c5e8ca8388815303d4054884f02df08047534159901202943de412f8b96092208cc65f093d03d607a811911b605644384119825e21f44498118825f04bc24e859f0cb61b9424784d9098e16a40ac82b70576180c96887ed02de312c3cb83750eba16ec2de88d3093a136426385a90b3e11c47648485023304bc24e859f0cb603d4372848f09b2131c2d48119056e0ae415d888527d633cc7eb88cf25a23a5c3cb91c906ea3a92097c2b9056a04bc233854308e20d9c43e416f856e3a5a097c49d0b3e196c07a86e5091e136426385a908320adc15c812f02de4fac679886f062e1fd412792190f123a9474b837523910c5e07a8159116a046404e93de82df04bc42993d1093a167c26c84c70b52056420c82b505763b247378ebb076e1214432412f856e0aec5cd8853056e0aec5cd849d0b3e03d426c84c70b52046415c8885118e3f5c3c688ce81eb03d420c849d088a11dc426874b0cca1264372848f0f8a0a4c097816f108a20042b3875c82df127407a83170f8a0944372849d0cca10640d1822f02320f3c0b788110fc643f402e887a879f0a2c9af43178f8a1064222831588ee45d2097c2b705762e6c08c849d0b6a16ec41f8881111208047e7843881eb106424e844508ee21343a7878b023203d4097886281eb106424e844508ee21343a7878b01ea04be2de8699243103d615d82b91fae21b426c84c70b5203d424e8665088a106423b884d0e9a1e0c968860311121d2c390874f0e5e1d4c3ab84990dca123c15582b70576228c40485670152405c7ee8761062e0c542da85bb0b6e16e4744886b08520fd43ef80ef033a1a8c223812f079e0f4c6c984eb006e3cc2222c0f5093a106415d82b90232222c7eb88d508d221343a7878b114a136426385a9056e1a6443b8b9b0f1a233207ac49d0cca1b94247811908320ad415b82b90576167c2d0859b10be222c3fc8fd711aa11a4426874f0ea61cd4411831501ea21dc14b8891119a1ff41da84451ca60dd43b047fd8576056445d84d9098e16a424e8eb51dca1ff447140f585760ae44458fd711aa106415582b717360804466838d1d1a0f7c6e382d701ea1b5243ec15902320ae415d887d1fae22ca444c419196521a61c6817387be05cc22546e590d2136426385a90232127420c82b505720aec44486e51cde3aec76183af076e3b2473a88990cb622a443f88bf1fae213445e874d02b61e0c1b5854325a122a615b82b905764c0c7b64899856e0ae415d888b11863f5c98188d5071a2332372c8690232127415b82b90576167c2d088231116230c46d8fd70702235441d87db11c21574234917b03421b947c8488989b2131c2d481590232127415c82bb10fa22ec45a8fd70b3e11dc2438ec890d3056415b82b90576214c98188af034e1214434485382b21274429859f10e3224c45d485389b2131c2d48159056a0aec7378ebb075e3b2442984851dd921a60ac8119115e415443f485382b2046415c82bb10a51ff615b82bb173621dc20c848501ce236c3fe92b1033a23241278d7a90a7120c7eb887c909b199424d4823856a0ae415d8e59076a3a6a3f6c2b91d491f9e2de824d0bd91e361c68eba8d3309343e241598232127415c82bb02b222247eb88d10d324f2446b878d251611bc20c82b5056e0ae415d930311820c4c72c849b1efa0adc15d8b9b10e216f420c82bf115210a43fb80f1049e47dc2f6478d893a) (ReplayFast.packedGroup 6 0x309c19e8c11103e125c613834521a22ea224bd13d092d207e24b8c490686309a24bc493092e3d248a9881f182e0d3c5cf481f86920d2c5d9481b890a42521f0c5c3208e20341f08587242e071a40ac09d02d120463d086eb0f3a1cd4434480d8b8647ca404c5a70b4a11ca402c40f082225aa400cb99018e3bcc110936901d91ffe10d8217043e3fea3fec65d0a96428a3fdc6690aed1ee60528f5922fa1b2a304c1a1014a3e9a222c113051e1ee43048849088a044c13e87f88f73044c14787b88ff319ac3fbcfdb162d1826089828f10b10e6e304839b23250da6241809506560da23fac053230d1fbe0a1861124411fb60a18611212e0e8413b47e988f23d5a11dd22304021c5c11d47e5815a00aa3f1c0990fc3024c26e47df83423cfa3eec2bf14691f6e4ec8a83150e297c7fa8a888fb3180c236875d0e9604623ebc64d0c8217da3eac3f920991f4e23c93ac8fa30664385cf8d2105147e02290ac8a3b1c2c8d744b38a3e12cc28e47cf8a1248923e6cf15038d1f2e20b838d21ed127e24f806e801f003c77347c9801e4e520b8c00f02e11f1e00792f28f8b003c97f413d801e04f23e1c00f26551f06007902e8b8b003c2e247bf801e3f7a3dec00f15211eee00792408f6f003c91847b5801e41023d9c00f210d1eae0078ff68f1b003c7914717801e3be22b8c00f1ded13760078efa8057003c0154473801e1372229c51521350dde2398376874b14542b886390bd50dde2b1854b0cba180c1bb87a10c49009e2c984530749005e013801701d91b961a3834d1ae11b5605e85810da908de11b836a8db7197481a46c1833e0aa2263c661098d007e1de801e8d7b19849cd46bb833a4d6234cc3410e2d136e0d18f388423136c10846318b264d5a277c4f309dd17b627391a68b6f068c990456982024cb226bc357263d13563368b44865f15a419742118b9e0842223c40121f90996099924e8477191c123423786e2120c19c417b84a21074805411382262124223823b022611140da81b30cc213543dc885110b2067c58b848d0aca1bd437686c502f604ac2f68273048a0994420417b888a1ee40528299036a08dc2db817a888f044c42e423b822621740da81131e4e135c223823b02da198426a82a70dda17b636281b5036604ac139844505321ee441e885910823d642b2860504c61d743c382351b6d111e0da84d517da2f4c5fc8231107908ee089823b10b908de2228299036a1ee441e8859014a15940bd81f5046e08cc6db423b8226135c26a8661036a3c9c22287b9107a216458b8565088e1bb411d90a11081135e424811389ae044c22388788227135c0da82270226089211dc6ed0d8a1bd414c80a5033e1e1c11d817a8227035c0da844701ce1efc44387e12612067c7538861049603c493b86f10d3a044a26bc4d70fb2237c450866b036a089411385ed162e1bc434e819f01ae039c3fd93091d4e21d4078824b022517b6450819f088a029414c81b501ce1fec9848ea710ea03c4125906724ee097412f86f517d605ea26bc1b5044e089422284c909ae06cc2f687c31136159407387e52612066431881eb0a86156c332889708ee3e42332c1a7090a18ba318c65d088a020c04e9035111917b60da82250cc209fc2f687a30dee2c5c153819b01ce1eca2f6c1b5044a089c2cc827f0cc2181412d81b30c52189c2a181eb0106119c04e814f261218bc33084451f0217b423c87c88c5f19bc25744d5888e1352316c1b51d4d17b62228883203a1f422dcc54303d516de077824284cb16d4850423984ca08dc11c8f1e8b37103c8f64567814e424a26cc19f24ed1356424885d04fe2102263c27f162d127e98a8792893b170c42a44498c0a3ff2222c445036a43bc3ff4445902a20dc222827f088e2032222c82f089220dc2cc88150cd6111c147880d088a181431387a30dee452440a81b5044a039c3ee930904963a9c402444989b613242d84447836a06cc1468e56888b06cc2a1854b03d6027440f44199bfa10641d483ad199d10667038cd30786379a1eec40d259d0e260ce841109450de631786310c590b4e16987210e620de431c91b0822f16f4078869d0dae1e2c08b8f9f0bda035c11540b183323eb405843178be217cc32b42bb8a0a139c28d42b98eaa00d478d42b78b8e143215accc90f56223c67c42678cc2451c151416f83ca059207acebb0b0e374200fc3c1075639ca00cc3bd07760e9c73b400f84ce1f14335816f001e00643e988cb2125006615a8419196603d400f80190862017a15ac2b502df05bc3e242b58f8a106465980f5086610b43fa819b279e099c00782ab9f2649da133c2ab021a007c00c826700bd0aae3e2888901ea1fdc218816f11ad099e20c8cb301ea10b446b800f08321f148ba847711c105be0078419201500a610f85b0801f03d420c87c51966003c218802911ae20c43ea80a9888e4242014c0290fae02a2014c02908321f140d191e10ea23bf415b82b9015215744198389013e02da054c02908321f140d191e10ea21de477e8fa30e96122433580f50576003c82b829326d202a4133873f0f9a05bc3ed4267805210643e281a323c21d443bc874b1f46122433580f50576003c82b8293104e20ec0b7c5c325c102a64048f5f0f7901be2e188908053106465980f5001e10c43e988cb0f8a067c41682bb20ae)) (q (ReplayFast.packedGroup 6 0x1f9a3ffc58f0ffd114e33184529ba7010c8df4db788a20d542618337004236d626283a29b57016c02b8da3888a00aa6cec24f2229215e2b29366835f006c42b412d835e04b26c9c3fd25851ef60da87bc8f67487c3d9418d8a0a06326bdcd731ae3363c1e68cc49a7b2cbc2cf8b3091ab0cec46a4d299e963b0268dd38f1c05340e2a08bf9001d33ee0d28f7b117533e671e8e1b079a3352679cde519a20f34702483b881a20ea678cb4108f62caa669c247243e1c5a667c1130f56260a664ce9f194e0d0473442a58cb60a92659cd5108c9315e1218249036a174a3dfd21f0f7d2ece5b589af04a22c8a4c9ce031bca0d246ff487384a209344c943eb90e60faa572ca8d12fe092c535482d905a26da4d4cae51352092c58e40cf819e06525d8cbb31b192ebe5d7834906962ec25d7cc57069a2eba070c0e102513276103827298bf4a2475e4c5988122db2629c40d081e2c82628c4dd07e1312e23b8b30989306744cd4c4180f60772267c65f099e12825d4cba90802106c4d94ba99752269261dc43f18612cce5998496986b34246a18d3f1a0a07fc68f4c2f81c603ac01542a38cce0a8a074c0e901c200aa613d0c50375307e3e78b4498330ac464e4c1788ae121a609c11302ce05a401e87c09143062c4504c11830e020438b485b8f82216a5fcc13d11052fb680781bc97d70c0461e485190a24b6c2394bd3806e31622e8c5d10a190b9e2e882e6979f3d9c6334bc9a51a37fa5e1c4c1099a16a25dfce951cda0bf47654bb989860b325d9cd73067e360a5d4c4051691030e2b8802b018604a24d6c5811a9926666a58c67068e34fa165c4f905951ade35b91ae930f2ea44d68987049a2662085c5c902152ea688f824b04a22ba2440d0f31102317c4cd4881910243c25cfc04523592e6e7378fb919ad2e661dc8e54970717543dd4b7f8ca206441f94b759bca178c7374b71918e46aa13dc61104f5268e00d89a2864f0c9c1c24b45830a0bd259dc4cd196d182e299860b08e52cce80d85d108e52bde48e88e704962462577c43f25ba10da468c8d1168d0b9e173850c87d72b741f58b3e95c306744764adf88ee3d82563cecf0bc63b2a548c657196d2206440824f15b1174e2e985cf08e514f629e849694cf105c90c4a5fa51e1aea4e8c8090451269e64c8c9105fa32a24d1c02102150fae127899e80a7014c1f5498f80ee02ba46cc8d9131e393c2f28e44931f178c2f48e46930706940b0494593fa092c4b542fb85f6388c17f8e1885f70bec1808e2a91c7000416f48e19c3638e417e8e2691bf368c6d741238b8a17da08ec11d0246065246dd1f118f923666f08ddd0bc2376246bc5e309c64de246ac0c51e85234e2e585f691a32b8412789a2919f06240c08164919b191c31e85f6919705540a581949193081c015451989ca1462463c11f024e0652462c7c10329230e063802a9183012c8f748bf89f242e245ec29b040e213401548bb8ae23caa45cc931128a093449c48b7849a24aa45ac4dd07e922ce09e84609163062c0c18162915f020401548a9a1c206da453cadf131e2742452cb3304962bda451c6230c423b3a450c64b08c5226e84b90fa91332c741268ae4912f2a244bd824b14cd022e018808a912701f403c883e84db09b413781ea9123164410b488f88122e0a19cc53d067122367598dc91b5638d40ff8e9c911736346b486231b1122266ff8dd70c46380a443cd4b1a8e188c68f48858f8a118a195c13d0656020209fc13f027600aa438c40115110fae1f58ac68243046c0908871028a17d2441c07d066d2206125825115e521fe6f2811119ad21f6943920690f7106c80548799ff6397243bcf730a6e0daa43ad0631f6a112a438c445109a1eaa0d4c1a901fe49ba437c4e31e0521b68e983a090d700840764867828a0652432c07b0329218e19a83330a7a1182430c5c9084e17ea3fac4ed037106160c287f48f9f06143e74317830a0c5a42fc185241514c60c2853090bb06149d5485b830a476242cc18525d5215e0c292f090ab06149914853830a48ba428c18525a9213e0c29180909b06149194849830a4b4a422c185247521060c292e2907f06147924591830a16423c6c18520ed195e0c28eac8c9f06143c64643830a3f622fac1851e75030e0c280c2892f061432b4195830a065224ac1a5231a04a2248c66f084617d20c2c491186a12542eb8c41229e307c0c28fcd179d12560c28bc910822efa248c185057a20fc1d48496830b3044248818518a230d44248845185d124660881850c86124424a864f061a17dc21a4849830a0eac6284845a2863d445df83c51869110e2838758830b30448a090ab185e30d40c28c3b1e422ea41d6844290830edc6179141079a314241fcc13107e30645e183a92286314a41fcc1307820eac8b68bb8907b39f441dc3f90822269a41bc34d0cfd1a5e34b871a906708c497346d18da21aaa418cb65135e20be202841b16b5125e8a08c2e831b00d48084185830a0a3c0c64493813a058a0c6c49308e206342488ac8892706340c2849109260a3c55e418d892611dc2348497031a2cea24bc49509262dfa0c6c18504fa1f520c2c49708ce06140c69326905b092c5774825a69a2a1224bc4970922124c411882516e1209e1fc8411136520962388b78904711dc2348b74903f03cc8d94497892e) (ReplayFast.packedGroup 6 0x604258481f924e239c40f8922896f24ac96b8b72841f083c25b453ba1f614ea6c8cd99076a36428a9c6371f21216e075885aa29f198c2ba5055834e121482a4c41834e059c64f8c409c5f060494b4e1d890a1fc260ac4a5182932be7178caf1c3945267ae8a8ea28f2fbc6674e718126026401548859aa244fc2668884896f12dc738513d831206040b0511980f2421288ac5650ec13f764d0865f0cd22e323f2c0ab0fc93f261c380ab26813aae8058ac52286278a754c6410a1930d661a867f1c3619fc88a4b8188260fec5c045d185d2174273bc5651f91355e87b83f0995f32bc1d483c106823aaa6a7cd4f076a355a0a9c153029206525b9ca931576364c4c2486b802621aa5b7ce6f1a9a3aa433f4b15955644ea579cfdd1e221ff224fcb1516de2dcc24f8af29cc7020426e4dc189e243540dd426784fe099a6d0ce6b1d6e0ed476641ff9cee398c6e081ff1b410ace15682b31cc925ee1fe841712f53b660d384ae9d0f446468f45958b2a41ca73fca8d14d6278c4bf8857158939c638b82469c1713bc27884e71d0d007e216842305e1006600f80191c160f1c7384e0b8032382c73f4e8388d245a2552d13d154a11a45534b338c7e2cca73ccf1d1de9272e4b8898504fe25ca4cbcf4b1519164e7fd8e5d0b25007e73c801f1d060ea476c459384ea09cc2c991d4931b26344e58997093e27128a1c5651f2d450675a8ec9076a39a2625c47518953c7e09c845e9c973c9478f8e4a9667191c3268b32a27b11d42378abca23f05a464f9166a23319fc70d502b853240aa774c5631dd13c5678a91ae9e733ce469651159b3e36fc72c81ff1cc943f60198c66a1ef191c32686511665220e29a88829ce30ec4738487990f2432a6bdd2851bc121464288d7b18b619fc7308e6aa1e742141a250f180fe09c40ee50ef925625e41288a8690bf05540a5885ea1c31f14232489991322d8a7eccde5076a37ea1cac329072a11ca7c4c92b151a093453546438c863f647c450c5a196184472e4b5195c62c641268b5090cb174c7e2407780ee219285cc92b14c209345414f898c863e222a8c55121633cd43fa4e3399aa386c1db8e32a13f149c7d8409b813602542b8484f818e213a84dc5c923a1421e2c78ea6a0fb0bc49c491d0a0ef10ec8e98986a0db298c53b8aa3154a127455650639d720edc676504b834e10ec2585041846231d281ac2e505d210da818c1a11eb61aea57acb3115ea092c4de482d905a2caa817cb23135e092c575501d8cc24c4280dd30d090d40668e98436a01f2a0c91c892a8f9b1f348af500788f2133a608c18f1821321e03c81949907320c1a5834d1c1d320e6438349190540068398ffb20d93ff64958a8d04a225fa7fbc7890bd53fd66f28fe18cfe343a464d27d119209d2081c21b2196040a7efc09901261efa706ccb11c193f6e0ec92629fb307642394fcf844e44641164fb79256103c20b897e9a37346c6f2415984b205640dd4fad844616b27d1c4f9219d37a6689867f1bd13e4e2e982489f1b474c177918f0a160922029c24500a6090a7c4d00708e53e061f88ef49efb174c1224f73a3a63bd27b6c86d21953d9e0fb8f269ec30fe44bd4f5d8aca3e5262cc0cb04312d3662c8b4c97932f246f24f518f6a0e0242cc859043613149324f4b94f609fc5644f49981a07041a68c4498b30be462c4f3f8cfe2f2a79dcdc31b7e0bf46e6433986e20dac22b833888db2c8c58e846d163509ee13d81df26193ce61808d489e63427c54f4f0d87b214725bccd43076e32ea589cb13165a09fc5be4b1196562c4413f8b789993139c282907c868b332478683449e5739547308e4e9ad3347c0c68d689e4b39a433f8d469e4700c47304b39964e266c2058b2e966f2b7459c8b37093e2c1a4d6c9ad1a113c7e33f8e259a860ed46a64dad9d6a36b474f81ff1b9534c66988d389c3b38747124d319a620eac6974e1d87820eac70e4827904e2db41ff89b69e3719c42984f0d869649fa6ecc2e5064a11ca0abc1871bb105360ab814d03293c0e6e984ae9df717e445f93169df34adc10d4ef7a6a610e2776c219244e213a067c4dd07e20c2c1fa40cb8196033a773c6510c8a17ea772c66f0b593b86337935a95732b144c0840515713b5e8cf84d326d53b5629c83369d5f1ec466f92c68a7b34b499c8c668a7314e429e4ead86aa3c1a1cfc451073d3aa6752834119593a26356867705750d1664883451cb139f6737867f1a9939567358e551d4139d69b287ac975309444954b4d97522d32428ccbb1a9a0f34696453b87060e040c0818f0a7515e62bc885098b700e462d4e738c6e3ff2457c7c1115d39561a08ca89ca30a4462d81b69c9f35cc63883411b05392e73283b11cdd38c665b82b4982b4dcc24b426f84de305410d47b38b961eca43bc4cb0986134c43b4c59975231644db4e2788a24aa267ace7b19ea0f347704bd380662f4a62dc031006a316a711c13718813866834930d21f5382e1d78ed49c0f139c8e24df5874208926f3c18302c137869808e669a831ed41c34d338ba61efa695c4d3257931ae44f802f18d131966328c6b1a660d146314c6b867a0d046354c6598ca34ac1a58d409bb305fc0b0481f880a207a3e5c6670f95204623888109b3b196c6ce48578336215a0d7c071035d1f0e08987c29b27066c6c947e78cce))) (q (q (ReplayFast.packedGroup 6 0x12ae0da88bc88af36b471b43638abe15843ac401980ba006218fc069063d04ce74e8d45173a329200ccb15003212ac099835706c6078c1168ef101c6115a099c01909560d5c1b18b1502660cec2a191911f6e16546898c81173a37ca255c01902662c5456d822706760be40f481e318be12a4255863f02fe092443c8e4a98bf00642ac8557044e2c54099833b05f219c46fb84451f26378443c8d571de92b6e09980190a864a9c19d82f915b52e76034877a910b22142628d50962b00642428b15044e08b400c81330ce2031c0f185590aae0d941af835b06760be422284831cba36ac040818f1aae3bd46f04b15803204cc9538b1496df30447c94b158a860be400c833b02660d7c56dcfb70b2a37a2099c1e90265174e1288ada8267174c0998019090a08b422281a701d6015c122497180ce1dea4a2c945144522a621c933b07e9220e648867f18cd21be33f8d4890b7061c0c78e628eff3894696477b806222a22e9c133003211142ab85590872474c04e82270ce2174c87b8df7061646cc1fa45d3845a120c99d835b01d6155c2ac809d03c610e433890f700ae0c2c8bd83f5031e0202122c7c102cd04ce1868132841f031c122413383d2083c00c85d3034e12140b381332335174e00c83f706760be42a18ff50b2b24ac7fe925b239246fc0d08f5c848b02442ca8212841f083c0f4805700b6069c3e1420f803211140f181e90ce2016c185877b0ab2155c14e8d330ba6083c1248245004246743e48c111dda14343248b9c8ef725bc679420f853a34cc2e9820f004246747768244848f304412347678782354a305c883190e4d0225bd167012203f442e4019896e475c25b822d003207a4555933b03c6456c17c8445222634ac3b3877b1f9e41cc30584df048222045e781b916de368472786ad0cee1b423bdc1e90ece12dc116801915564cec0f1915b01d6069c2228c110ef61dfa40fd1af1ca51dee277877a8eff409c258477b845e0be418585d58baa09023b3c4b71a56446c116801915564cec8ad80e301d6069c22290c9162a4d043f2801b0ece3f3c42d8cd9084249523b3c4df045e090417c85d5061636848e787670ef632446968f231ae51dee71280391cc20f046c847679a9a39bc7698d8e8da3178c43745d59b4246842ea85e30a361d8c3b38f050d6a06e468091af1a7517566a68d8f1d2e14ce36881b884833f64702401983d209040f18d2b096e446c3bd915b05f200642ad90c91e3614cc8398fcf0baa3bd421c83451bc100660f482411de2078c3bd84b701c6006422bc0811b55006626181e9048237dc77881e31a5612dc3bd8deb00323fec7e79061049100661138d2b22b64cec89d84571f9e3bdc00c44578402498c3238649070e3fe41718ef51bfa317c440424183d2078c69584b722361dec2228149090e3fec7e782411a56444c8648f1b0f8a175465942419a56121c7fd8fcf2236089c33880e301d6111412081530fca4d1c88c8457176e125c2ea83a088af34ac2438ffb1f9e191c12442418482115c38b477b845a12da37cc099117512de02e81e90efe1dec69586f91556207c25b915b10d63dc49a08e0d1962194c210906c896f34ac3bd881f22ce07a437c8aab0efe0be47938ded22ba21ac9a084b70ca625c26f6cdf70485207e0f486f91556069c3bf877b1a56327c8ae8f7123aa383237cc92b0efe1dec06b8d2b0a8626846f69167103e3c9c42b8e7f1cee1e6437c89d923b2247240fcf6f103e3aac2db81a1151937b60f481e30a8604dc7fd848702ce065c7db8eaa92e3346433f8dec8eff1dec0f481e3125634ac2a1896f24b646fc8038663034e2aac8e490a30efa1dfc37586f712e237dc88f914892e3474c8df866308ce21ac8f88aff04a22c5c4c2827f12e147c672b820d1b5547268e4892aa00f24ac41290071ffa39de23c8a9302f626123bdc1e902ae34ac2a1877b034e35d47588219229239da8f7caad23db2a1413f8a769cef24ac8ea8dfd082e25cc4aa8981130a25c413f8e76a3ab108425b8e04a293090c4b7477b83d205a423385430ef613dc8ea4eab9d5627648a48a8c8ef707a40b4846703c6150c2ad90c90a6641cc8038d0f19a231f46eb8e051b3637c44cb84f100ce1dec37c90bb23b315949e951d599e6401e4958ffd24b646fc41281a10ae64f4c2f186370aca401c4f451d18c7e43da77bc43905c63bda8e7d26924d62dd62f285e91d9915b65ba8e6a88af09246088457065a15b424b51cd9822090a8e4c9d904a225528dfca8f04a226028d9c1e310f146c6216938c90af25dc5318a8513ba215c5545195832619541c2518f85ca15ac1c04081826a020255fc48710f22eda534c385070615ac17a49e1957e2a2c534897d10ae2782717c42d1c5e0e12714ce2907960ec46724bf983122fe41c151878f6a0e128c0ccd900553c2678483ec9e373c6c2ad4fcb9f9645f6017803518cd3f2e65d803118b93ad67148eb5077233a2714ccef1d760ecc7644885a27e04e44424e1f88ee3f2a17dc2fb1c52387a705c5c9241d05460a881470be934e61e692949a6b00548e744ef9c1613bc69c84e31a6945ee0b88671087243dc067516f8fca0e1a4bdc97b125515562de80f10aa945b614d8212864f00ac3f28326a2d3075c1038daaa1ab069c0b045098a12436a6ccd0d50371306e17e8c1a96e7) (ReplayFast.packedGroup 6 0xb4e05387b105a61a220bbc5bb0c060e3484687330e6a1cf43af8177089533c6053819904a248fc66ccf970dea1a3c39391b9016932f617186410c9a10848e54cb396c245d458f4c498a520752614c033207a40225e9cc5b17a527ce4b0824b13e5304e6098b2b033626da609c1a318912e8e1478c12908730a44218ba2996313c46cc48b58b9222d2643c24b14c53206788901698ef39b472c83431cd1317e1a493c698970cfc7454c359e9a3b02608ceff016512a624084a8970332dc6a880cd02512d565aa840d17012f3e02f8b59138e10ec618486d90da21e25b7cb6f1afe3a625e0c29705262b5a5cdc3411af12e6615f8b9a971338a475a43e787ce2a425b7c5030a0e365259bc50503912c4e3d5812895fb2a9c0998ae19fe22a12569ca9f153a152c54a4abf879a2e623b3c7671a9e34c2070c0f901c116c62d885f88ecf1d9c6984aa58f9e0bd253acedb1a59220e27688828ca74a4488c865294db0bc4177801114e9297e03492e494bb0e8411449e199a237941db8dfa933f4d4c793499d9316089a4c6cb6b1646093457547b5a42a46dc3da498b89f24bf2232c4650c920b1245bcb65209a2c8a457d1d326d210d21fad1d107e922a645b8a6c914b03fc09448919bbe375463b88371a15220e4388d5909d2356a438c4e709c613846ae476990e22a0a2f7c5150bdd01ee0ca80cb00f516de2db876890af16dc42b8199127d215e2db8769133d21460cc902a8eff312c678476983422b82369d16d112118364c5899c8033079c00c4205831e08122c5c85b257113be1188a5c89af0ea465e44698c7e3aa21cdc65b0c490b9e6738e67076e3aca162c4970a1a1f12123d1cf125504ce0998ac908f62a9a099c47508ee2ab2040d383045900660f481e3088a020409984f70736155c1af8357048e0b1400c85a922ca433c2c4805d05cd11768d084578bd20cb2173c4d711190b1669b85f910120c2415b424782660e6c162835706be155c04081e903c60b9c27b8543088a17e47b585c5212a22fc0f6845d0b1e091c02e846908ad0e6e09984f701020e6618492fa86d308348c04133810207a400c813306d20e6402e84f50b52433c2c4839b09af37dc9538f8087370cec17c8de087330da41ad833b0266006427a81e305f245948678c3486d304cc888801885cf16b400c4133803202040f481e305f211142eb8d371ed6015c02d83690b4a232409987c909fa0b9c26b833b1bc20e646a183a91a590e6633f832d1cd504ce2d2805b00ba015c69b84f52226432409988c31c5e1da2196c4e721ca146a099c4452192444c196844509de3dac77385d705f2119c1cc8abf10b608940a9809f073604cc7fa8e87105a2c4c20887df11e10e6e72a8bcf1c9e3a249a4436980322f041cd81ed0b1e078c1b4833b11490e6e00c844503da13d41b485570b8a0dd419d805b00ba07a417c835b02d203b41cd85191e4913be608812e8733121c5f78bb714be37d21b4ce75003302042fc801881030c34040432d82d23bc407188ae85ef44443d685f30be214c2040c32d09ea0bdc1fb81e903c6150c17c844502d237dc77880570616017402d8c131002065c0d3824309de10e41cc80e31b56020429a91d107ea22a49c083690a1a15742c58bc90bab0fac7ca88a68b1722047fa4399a3360e642d744ef83d20bdc196816909ea016c40080571826069c0c1805d05f2109c2f985f1205a14c427780e31b561eb4030833b1e4a220c3bd8d43075e34b2277c1e91bee090c277854303da162c23445199d062b242388abc88d327842348e7e89df39d419d8f24865b0c34196444980ce01a46d3432d80320bdc2138449085a233411383a1232607a40f182f922820cb4237c47508de11ec5c44449861a07a400c82f907ee0bdc2eb8427085a10cc46681e320e6112419d816909de44fc19644efa32603248cd444982d2150c695915b1aa2464c552844889af0e846a8822485ef11140f48c5f084e10b417b85f30be213bc1af8557067613d49bd84330bae119c1fb81e30a860be424185d5101213f4185805b056e2dbc2ae864920e6183426b8d0f1a3e34b428c8b37131a092c57e827f15a514667e5916b0a32352226bcc5b0cfe135c8088c9100d2397a306d2a905f2088461a45d598be0bdc0f481e3088a109c21685f30be213bc0f6858f05f213d49bd833b06be120c9548c3489df13d49bd87ad090e444c5f78d2b0c1a14c49048a5f03063ac226bc67f0ef6324217bc2f706be0cec62f85d703d20be44288c5f05ee120c1af8427227e0cec0f481e305f20cb6441877f0ef619fc0338d9e85ef317c4668433085a109c2eb83f703d2078c2a182f920e6121c5f78d2b05ee119490483a11aa2005406682270da64cbc42b8fcb1e562f3a17bc4451a56444c2eb84670a860be426b845109de11241168fcf01d608bc2e591a50f760cb417b85d4889313bc6d0877f03721ab433b84b30a3615848b5892712fe06645648a8d14f6265c2244c5f83c6006427a916522224dec867833b06be229617c8c348ba7174c4524b7596ea499a137c0c5200101ee03d826e973b09446c945d18ad6174258ac54121e12b6e24c8fdc918719bc84d460f8c1e3f6a1f0c1b5118503de07b83e084730a5411c4117849e045a52fc7c519651f6624587d8917b198c1d2400f8366003a2cac41b14bd)) (q (ReplayFast.packedGroup 6 0x170c2b290f91fa5223683d92cb15da27c439f868b0d3a1c4439a922b249516ae26082cd06d50386667905d02c102462d5856b070a02ac0c7818107020ba4176918f06e6038426082cd03c6079c26584c109a23e4c26684350122417469a910f1c6102465aa843509a213345c0812901d20242070c4cb098213447c984cd129a24dc01d802b03ca078421a8b55170204a40708091812222324a6c2cd086a2d5475f8e9d1a8a399c6528ec10066253418e49f3965a2dec1268af08b57463c26082cd0b5627cc2428366937f26fc11649f38b5613048c782cd242612142d549bf81d241722d5d113137e463c2d584c1059a3d0c4f9892a8b5726fc2b5838105da0ba4260918f059a142c8ca893702423f1426084cd0b56079498d839d125627cc68d8b99217127ce5548a951242277473b8a84937f15ac1c082ed05d20e14055918f232a26fc49b8121178644b24dfc4c1059a3d0c0c7818109a226fc1fb933301d204a24dfc4cb0982063c2688f93059a3d0c4df8881087637f24dfc4d103020164132802a933b0d1c6a9494da24e1c6a450c33b0591222e21192b8907f0d1c75044af926e012c02688ca88df06246f58a6888c72534478893b220625221f9cbbb079a3132121c1050485033e96b883e812f056c04b80cf181a31341e38c3684b30c3402f40cf812e442c3228183019e12c43228183061a3c0a067c0970c8a033c083830d15dd041e0c8865118623bd44e6830907e5033e32586550326062c328805d024a3c045678c3106b20d845aa8463070a041a04bc097131630345e582910d5a19dc27980cf024a30c44c58c0d17ae2fac61e912517f9033e0ad80971316033c60681e9186e0d2462240cf812e262c6068bcb05221acc37f91a3053a01040f281e900be300c027809d24062bd45df8623186d025e328804104b23c8427c8eef1dd6025c4508445214a0174067846e84b3096406480931b550966222804100ae024c12c802a88df19140c1865121563c848598c31095a3bd212cc2f917ae192c3228183181a2f2c33f82910d5a056c33b919301c612bc23785ad18aa175c15d423b8c6614fc7de41c9861a049469a906f03920a3c092803d061a017c025804d1a6a41bc8d58acf067642a426484c5235a42d411d8259087e222c2eb878d029e322c71d8d1f1c6e38f432cc61d1be5096618690b5215213140928d3520de00f402f804d009646ac26481a71a5d0726092803d061a017c025804d1a6a41bc85484c5216a09f40e4823ba236054a0e4c30d159e00f48d681251a6a42d413e906f00be012c02691ab2152132426284df039232fc11d878d034e2ed421f84370bee2d642eb88cd133a19641d188791f7a3ecc0e683111d323aa44df89c3110e22240dc86b10dba096405489f29d5345c494e89669d3323cc94e88e4997f0c340928d35216a09f483791ab215213242628cbe839309f4092830d1a6a41bc01e805f009601348d590a90992131485a81c91a5f1e3465fcd2f1f9e172c9a7488b976a34ba0e4c27d024a00f41868d3520de017c02391ab1bda42a426484c509be46b485a81a7176a10fc2eb8d2f04b6072414286e70dd21ac43c281b90b4635320e4c27d110e222c44481b90d561ac478286e70502092c0e491af23423a4a141c65d0cd60a0a570c28f152520fe4958a71049a2a4a26bc4d7197d09ce5708aa6846f027411b409b834a09cc04d81290da70694222828d1aea3dec04c857084e7037c09b829b034a09cc13b883f00e20a347784277888a193a139c09b026e05749b48f6b04ee3bcc2fc420f826e083c139409b826e0a6c22284310856026c74c80df01ca04743f286d302ba406c13783a11fae121a369c4451d32037c09b829b023a03943f280e7034a0a3464f93691d521b4c3249227012209da754c63d03c209e2369c28d0da6078472b4e99834a0a346ba813702ca026c218930f090d026e0d28445024a3a643c6809b1ae93a66092828d20a53a2609e83a29d0f08b44954e8388f649c273fc2950f4939de28a90989cc700647e14d5b9ab62c623d2c60709161e923d4c66b052609342de87a909b1397e2108dfc9c9f020c81b4e4b9eee1acc342803121ad38be8d4887c96673f2489d43ed96660fb2714c181031e04a2712c25b21f537d627c8f009be700c46e084bd1f6137b6027830900bd37a627b90a88a9f3ddc2a786ad097244726f3c04f007e0b3426090db0e92415c02f468380ce1a0c047407d80fa2dc2386d0eb0e191b0e36186e7050937867d284d89bbf21ac7bd4c87950a321c4bb4dd598122bda6d6cfdf1bee09226d3c5cb1fbe37dc0974da187e2366608987e302ad365669a90229b270db487d81ea903321c42768eca816b02d440c88569b23037c8ac4d7f8316379a6bcc09d01321c0a6aec9cd2491309e2768c269ab724ec50b8b2f165a2dcc4cd43e787ce06526acd19b024a34d26a9c03121c606fa678c56319e1353e2b18565147934be07587bb1f9d135e69783c309ad34be69783ad197132f60b5909720bd1cf665e873c9a6710b41ba93a30b89210662c91f90431042e420810a9a630afc20983049a270afc7324ca18bde1362189c3131f391a363a881790d19102e0cd840b0b76094489a4b73814a15943e847b18cba152c963473d88420b8c6508b73070d1cce0cc841f0cce0944225d2cd2125) (ReplayFast.packedGroup 6 0x3ebc0dd494da56a2992465cfc500bd09de638834d1b1900160028276918f00145b844af800a12ba449c00511250546002815080fb001403e4077800a01da1f6c00507d921060028840918b00145524465800a119203dc00500f50b1600282c48c17001430548b1800a30520a9c00502a5217e002885e90d700144654859800a316242ac00510b1214e0028ed481970014065414d800a0532427c005152121360028eec8a73001429c4849800a307a422c00516890476002811c908700144634185800a06123e7c0050f9d0c5e00283168a63001429847f3800a2152371c00510a519ee002884c8caf00144244655800a2112328c0052085164600285908c9f001432b464b800a193a2fac0050be9125e0028496832b00140ca4645907a183620a83fb13890f9e00283e68ba700140a28c2f029e0612286c199016d13be0cf8563014e336426c44c981ce4fba25ac431090d08ae7cf822b0fcd12c600281a51189030e002805901850cf600a820d19a50bde4f891f514650ae621885a8853b37648c3429b888a33ea0dbc3c1078633ba0c9c1a50f850646002863f0c8e193413c884e80071b8c37386bf0d6206e40db84b5000607520c5c0350cf5060e12e84ee82df317c751833d1d8d04fe022804106e1041e14c9114812f015402c813e80470bdc002c023020e00140b7898b22aa057497e910b090a131404b911b01be466c123416f800a191432890b30046041c002816f090a2b3a0b7c005020e05bc6bf829b053a025c08690b5059a131414782150571025e083809682df008c0838dd30009008e0c1818b004605bc4584097939a30ea011c0970306062c0b381df000a041c97e84c9098a262c8859155008a025c0c881930ca22534227812518622d5402a83f10f56008c7b84475a5fa1314857444995961fca15ccbcb189a2eec5f980bd0571101e2e9860d1381041e002830d080e1914328805d2166041a203c645000a060c18684b087e70ffc5c341c186aa101a076c05500b200aa002cc3d17fa00140f380ed181a00140ef81c1179600cc08684e517ae06f435986b10d5e1ab434286dd0ed619dc86f8c4517c630c41a688371e5a04941f9851508920a6c14e912a88932f5c5ee90c117b503b6076828f000903b660684e5000a07040ef81e701da07047a48bcb12e22f8a0fdc4e5207503b600281e703be020c14e896f221630343258651007a05748569193175e03b443593651a6a0be41ba8f9b18522b9423a83370891001642181e317fa2f14606850d180e2f4401c81bb0d561b346158be917ae2fdc002823104ba12f40fd450d981a14340e08bd70a0a00cc32a8125186217a41809011179514364218c0d15aa070428686558306062c04181608a1b3b9c286801925e9143688581130caa194402791050a1a169486e933f18363cfa56acaed108630345eb829b053a25bc1128019130e417445382fd009e14546008bf117c208c412e8ad495db210c14d829d0ca24334576896f003234d410d858f045a00f45e74aed85360a74885858f0436006469a4843981a2f140e0829b010607ac87d808310862f2c6a98c22838307045d24ae3817a03724f3c58d215d070604b81c0933b0f94890494d9a6a0a3c837494b8fca0e0a4a4c45120d1208e64583471c59110e157844288eb11d441145798a06146c8088763000246d228dc50305fe146a25bd0a909821d22014c58f0051101e6db87030026005476b433580f21f9419a426f818e03b48b3815d04de1f9425b42dd85ba101c17043438af23a8419f83431cd520fe10f915686870cec1a193511d7d0d0e1a18f211d9a056c1e28cea86873a841a18ec48c5b4c6c4f34579907e32a2195c2890af1008e011832a85e718b417948c989da267225bc0e7096d048604b8120835f025c0d7411988ee0462446c03f1bd9219e07c8d9090af0af45e9413b827632723fdc8570b6f12642db446b88d6407a11fc14f012e219a07bc0f7047d08e613182388fb30af469c46978366340a321c34d20c516ae08986428af3044c464432b80360caa2b5cb7f0af1142e32f87d8848b044c12243ef9e2a457a0a1c1430c22498a18ccc610cfe31e2179c5cb0f750676240828d0fd904660ce841102310bb61f883ef0a160bca12cc03f04b10b1e05b8cdf0ff502d60d08fe5016903860f3822c806f00dc2b58385015606040c4838105da463c070427384e635242728d2c84e7139c2798e6a81c307a40f380e0806f02442b583850156063c0c0818907020bb48c784d106e609cc49b803b021a4a644a4802b025202ec6f38cb5013a07840f28165090e11041638d2d1a0a352c65d8d3f006e14a419f80dd0d2e0c62163c1b9255a1aac6718ced19ae3334787833f21e909ce8c785ab0ad60e041768091231e13041c28181058e3d0c0558189111a252413981629293134426684c101d204942d8427389a2016401584672532451c13e826504e522368c784c10ad60e041c281810b560b1c7a184cb031e13447c9809105d2142c8ca8d35111a2d342b5838105d2133481a8cb71ed62f7c91b488d85a24a5c33783f7092e17fc5348949111a269458c8ae31692066479949499276242c4a4893312960a4c4a64a6994d219ac3308b7c94d32cb432e8b30911b22345968a17164e2b6414c894c911b0a4c44689b91366257c4c4894d891a))))) (q (q (q (ReplayFast.packedGroup 6 0x96422290a50082010c244813d08aa013c1dd8c2089130b6c12c858d1aa2111402087e103290c86190905c87270ea4616407380e201cc463404380860e4c16d8259181e30b424484c309ea311c61f8bcd05fa1e9438386750e321bec30591a3184a0d241ae8c388913010c60787b7091219d43b18259072630b40218c0f187e140c64b85d7219d12263a38bd888b318b4243404380860b6612c84f91e020b6a021c2db0086096427c82f9187e0b648688f071dd61c1c623833b093e30921c9c39318661c2422c8c0e87270e9c1d6839288b30ebc1db8393977a0b6c0ad8c388697092c849431b8022441216dc31b04b211645de834b05b62fd40638221072630fa1a5c34b188e2e9c18d834d0cfe2f321c9c301233630ca16dcba70696311c16d8259072602ec0608c2d26da1f0a1c9cba70696311c16d825908b22ef418d84eb179a06fc35587c30e520e4c5ca8c2c8727122c24692e886970e4c1a58c2c87270b6c2728c3e8697116412c8bbd22ee2fd418d848b091a03042c383930e561ad41488bcc85b730e418d83af185a0eec6198459177a09642c690af183a0af41a587b7179a0c6c5d3848f091a13cc8d18c290df6002416d445986361fcc18d8459078630ca22cc85f188e30fc22c8c1d04b21d0c6168ba706360d34275858d057a1234244899d07ca03448868631184a0dac34c8b6d05f21294253884888b32e9c18d803305fa116242fcc3f0e8630b418d84e50fe70f2461c44e58636139412c84f5174e433c3f98c250d320be418082fd186630742f9804f07ca18c446247f386b614d48cf802126d91d0e1db831b84b20c6c17c90b5181d0d5e2408139034e058a18dc31b06ae303a384d0ab04b10d5e5de8c3f179a0d5c35585ec86af096433a82d90172307218dcba704b20c6c8cc8c0e8637307412c8c0f1dde0cec61f82d90e121c1c3a1871906ae0c6c6238c2506aa30e43f98c050446217c8558c3290bf09641d388bf18591fce24584890c4611f224fc71925d90c86026804b047d09661908c4f174e096424f8c0f079a1fca24fcc4f06422e9c12c83610fe60f1424f47f382b62ef212cc2591871127e9a88c32869f0cec9a84259989e0c845d383c7077a0f2c6078c33177a05160928145029e17d412c43218642313c623849f18720d3c5e64475860e11d21a7c61d069d127e6278321188e217c61687f318662f344598c0f069a0f345de80c9093e30941cf83e5183a1edc33f48b390be30b40e0849f18491fce3f9885f185a07043e1c7c31849217e1da8c0f0f8630941d88c3910b20eac619485986aa4d423e1c48f08de2f323a3c48f091a250233dc5e31be50d3e1a7848b09121d1a22cc4590cf50f9e22a83e686af0cec1ab831b18491ede17e8c3e86972e9c61c834b181d116679782d8864307a45d38c4f03d21edc00c8fc30fe6313c3e180191f862f3429786ab03c6303c78783b517ca30cc6168321184a14d422c919f00f2231a3f9c3c1181d1f0e00c8c4f1f8630e41e38c0e8f6f0cec0f18ba717ca2f340188be70a5d1e9617e82d88c23184483f471b806619ee2758ba08c170cfc976407d80f201f224fc48f08df0c7497c871a889f00c45d543438c0a2c1213bc2771ae50bee24188b283ff1e3442c41a99a1a0d3468b40cf86863b2a048c8cf152100460ff846f0022113c9a8811f03fe10c40d28445021a182c01d867b05f607a40489133066e01540158cb5017629d495690808123182c0ff90c7089e00442188425085e02449a8860b034a047c01d82fb03d219ec0d4839d09a6084419b8d1b2172033c5ff41a9889e00449a88431085e07fc048860b05f607a404181a912562a7448f8a8311762b1c6f041a9821a2ffc901892b0bc606a494a80bf1d6d0bee0088431089e1f0c888844f0022047c0d2860b0cf610c43e19133066e10bc212803b03fe02449a882fb051e29a41fb8445044a01543db802b095615a4233885f0176127c1c0855d0fe627cc5a58b4916122f043d249f3a40614544f947f3821a06a23e1c44f0c160044218842f03fe02449a890c705f5182e008844f26a2024421784310f860bec0d2844f0022047c9a8860b0f8607fc2188a91227a079c2d6929122124d12305d3430c1639523e1c1ff034a015402c828f0f8511be240931b03ca483217dc5ad152a4d545ff42b583be078471181608537178c5f6420f8c924dcc1c24091802210bc2128431089e069408f804f21b644dc265846f032a0df404841ff824a004602e8010835333ac7658d4909da4ab2055c19f255d004696f84810fe6113c0d28445035200440c4818f009602ac094898f01ce03940ad815d0f5644fc44992990b5a0a6c70682fb041e47bc15f82b520a2033c0ff42b5888a232c0c891cc841f41cc15a820e85f73cc485c9073056b191c465429b8b5a44dc65782fb1529004696f8011154a0ad40af803b05350ad696f8011154a06940948187130606a424086e3051e1fcc94c85ad05692b2e1478f7a91772a742a58a9e80231114008801b01f6054c45d4aa5888a039408d84b081570694222818f009602ac5894a91888a016402a84b08fe7113c56745cd830a0bc20d4c481088a069407f81a901ce037c07287f300961f941768f71099a17348274a658dee2c5a519c1790a19271614787b69167267c21b439780560e5c45949c189da) (q (ReplayFast.packedGroup 6 0xf4a348cb551bfa495c7c4889701521f6a2e3c05500ba232c7bf85cf10810c1628686910609110e1ff876085a7102416943e98b8e17ea0d6c1ad0885033606683e88ccf215c35b44978cd6199a19ec0210679091e2fc824682ef11c40bb410b8216125a329c33b0ca50da60898368919b0be471748758cde41f23f5c66b033e3aba3d3c2b708560bc21f4c3e916764aea3d2c7fd0db61dcc04190388e87152c23d86c79ce649ea325c479248914e64af853907f6304c4db89b91eae3d7c4784539937a0fec23b89b687f7266c47889771372257c2b28293034e0fec4d289bd0cba1fac1478539132a181413f84c70d8e1bb40e682db0e8616d4041809901261eec46689890e7a27ca29cc28f0fd604dc29c82650e8605840eb864a8a730a3c04981e1027636aa1fdc99b11e226e44af909911e2257c052899b033e26e428a89bb118626cc1fd80b70d161a2477e87350d8a1bcc7ac8fa90a72073413e87a71ff61e944c447a7937a09fc4bb83cf132905b63d3816d10e927ce2e189b28a73266c4ca84c71379132e265853921c10e664f9830d158e13e41cc89f2958f27cc18685f893e74d4498385f8939f37f41e18cd0903f207c6b949cd88ee3fc246cc1a7090a327a454ca8f1752260244fc8a9151d16e60e685b8912f276492c892a9127077c62046578cae07b241ec66f11a5208e21190948f7f0ee46fd437d86fa00e40188c9086fb43f4696414f912603a208dc11b029d02b6056837d006e0bd23d4c7b522dd1d1e44f803518d51ade62d8c63005e32e2351c50303f519664e68e0b107916be0cf84568a9f172c3df443d94de10f46fe45338882436222bc66126164f0a202d2a70e050fb6276854e827b025400c813c866302042d641c9a3420cb204ac13d06120c3401f805700ba025478387030bf2236426184c51256072446c85f900ba0be40898227018e0fb42028fd11556495499d86411e1245bc9998331104638ea202c2270bf2017402b81131dea39c40f58f6922d23f3a1f6cb6f1c8a0cb46904095812a0e545e184fd05f2236471c832d1a3d0e5669b82b6812b101404a83951a4a37747268d6f1c5636f427682310a650e5671a82f9072a349c6858cff1a3a341c270912504621ada1cace3505f20e546b38d610a06115a1cace3505f214144f9832c812b0b0c17c880107c217e446c8095072a35ac7228d211e4632321cac0950586044c3d4839503d639740ed83ec880b0b0c66a840501020be42eb8d691c7110160e48cd505860be42d685d71a6e3bec2d786a3080a1962351cee50cae4dba2d7d0870b5d19666858ddd031a3582202cae5112e38d42028f60839317e446c8e86827b00fc164813d06aa374c01f82c9067646b4351413d827a335485a8e3d079639246ed8d23027a335401a90b51c7a08b40de83cb07721aac71f8d6d0e8e002c6dd413d807e0b2404e90b5139e2b1c0a7803f00be012c0a990b515a206540d381c905920cec46c813d1c86391c64686591a41072601f805f216a322c0e48e3c95a342d44e791ab026e00fc78584c3235a40924e7c12501ce23644e74ac7807e46b471d41c98096013418683f722aa054c0e484bd061a00fc8d6833b1c6e347c71d861d1f61002e3668f05046244e40058b36952b3f8c0f946f982261be49f749f39bae17a471c49cf8bf224aa4e4c5531e6a4d224dac5030a0245e439383929363178c8ed44ff89fe14042564939891a1b240f944b18226414c258493191de24e41258930928b276454789419ebe4b0240dc423103523364cd89b911e23e2c4d848c7923a2a3c4ec914b151910064e48401139d199e333866117191a4e017869301b922fe01d84aa91774b5c70248b3806a43b2431c7370725217e56d84a290a3187471b4849852e0a4c14a8ad08fe726042a58984858f068416347e1885632da3e2cc5d19ae0d3467647c387fe01ba3dbcec70c3e3b223d4cf87254e3bd23d2c9b500de26ca3b0c0f323d51d7e4a2912921a50b4e079819905a50aae20480f30336092c155475d8a92151481f47478742474c0b54743803207aa283c527056206ec4e090ff0d55072e28381ca88c311849ae87c48e57163c110936e8e53012c0268152805300a443c41cf833e073a384cc1123f51c1e7a388628d6b004c00d889300bd083e0c7820e82073c74081432182420c82352c3491a8d1a8e71d8d1f1916392c716469988764edc21a416f82de31da33ecb59126d16c65c987f48b5f16c42d7463b80ba22ba316c3f71cf1182e8c192ad252902d605280b4802b3c1c00a9120820f3b4404840438086041a0bbc04302ed17de02187a889cb010c4284239808608e2256c043205112960218f12893f010c850448f80861d7a246c0430d49122e021867c8913010c3514455808618ea1c9c0430ec10b6e021875c85b30f846694163834a058c8c68189152109661869154829f013482e413d87ee17e44e640518bee23342e58ef9042d010e0288c3305b600ec09e804304b23074185804f25ea2ef41db8c2d0e920f944ce913701a200dc1be884300bd014602883c3027b010c60e8c0f06120b62028cbbd00a204f4607919904b104f60218c1c80a30e4c0288bbc80e31114064804100560c6c0d3815b095a174c31f920e80a30b6c028814f0279014616d84450192010402180710056014460e413d85b6) (ReplayFast.packedGroup 6 0x6e4359868511be08cc035837d2181025e03d918304e606e4359868511be08cc035837d012e0a2410e821f252a2ffc1dc90c11eda344a04bc07b230609cc0dc86b30d0a08cc46f806700d60df417c887d03d6025c8d58183252a4bd439490c1067643ca0c1c0d7264a08b419d8022812f06e435986850466237c033887d021a049494a93251cb60afc4368e6480f701ac43e8183021a049494a91830cce3944359827304661a54342809700f6237c0338ae31e7605ac9928e5b1a2501ee04b806b10fa060c09292952306394435986950cce0154093811f021a263c03d8ae31e75025e0c1805500b221f40938f7f0b8e1ef443e81832306237c119827300b2049c2228fc50b8e191c12d8097089e09e40f38bbe8307480c0c1892b21de25bc454925b2392422473b91d31511060e17c81c72306480c13981b90d561afc46f91ab1a6a21f42eb812d035a079c470821903b23cec75381828433237c12d8ffb1ec64acc109cea11d160bf472c41d98432084c42685cf1a5619bc17d8dac835b0be403581c72306175c096827303721aac11988df1a6a07ac5df827d02a214a4227929504b6076410c87af107e15ec5ff81ad157d076690191830bae04b413981b90d621b7479d8ea704622bdc9c5894d04a9071e0e381d9039a0be48d5806b03c6235411b89dd12422a145548f591fc61cfa0e3c2f9235601ac0ee90fb0a4214dc43b8f4303be08cc5df918311c247b47d841c5a34e1aac4958f05038e3a4c6be85150a222a3c12681c4838f071c6c582fd1ae508ce03589a683a3158c3349058825b362c6b98fcd1af901ae3b0887d05f201cc01d844500d6043402a802b0176182a035c761252a0be48c1803503d207845df88df0a5201ac3b78c27095e4e62035c2f90f46078446f81e9177e1d8494a9183213a1aac35f8d3503ca0894863858f007621f4039837b05e6086c12d8c4900d6003401a805f008e14a443c82b3025a3d8c0e88445116a012c9c88d410d621b9c78288e124060fdc1418565046613947dd929b0e461c8439387350ee615dc8d08bc7166e17047ea80430c02253a272c93d11e6092c49a42338aca480c3b0808301661a2434786c50efa1e1c2bb8b3704661394305437b8ec21e8c17c90c703ca08942c792952306427435586bf03c2237c01d805f009a34d49018083088a21f43d5892f114e086c3ff80b304b61a247b187211f3a101c72e88c122de0dec21d47ab85f200ec43e8073088a2e0c21d47a385f200ec02f804b009a480c3b0929510fa01cc8c1909d0d621b743d188a912de24ac92d91c9045e2dcc73b82528f47020c1fb854f27162bdc0598efd0ea24b04572866f10d63b623b0c2f906411c269a48291213a3372305c2730c151b263d687d68d6f460c13988df1e52269a348d1d31101194e8908a5c82a3054482e46299c0a473c0fe8d8e8aab14142818d80832b06543278e88842b3f3c10a42ef85de0bc426692ee8997031c03b906e84cf181413344b58e6a110a24dc4831f550a7614e8d408407020c38440f7849e1552060d047101a030407b410780ee06940b240e7851e4c6a06ac01101aa2a3402a849b00ee1114073815f1ce2034c11240e78022271454640d580222a34222849b007601543e08107167e020c49f8077034a024c738857101aa22fc1018b4113422c1c56e86050b7a02cc50f80e71679123e3c5848e820f18a403b81070996126c0d28f7b013a12d437c462980220a3c54644cb80222a3402e828f002201dc09c81a502ca120c595862900222a345a081a500ee4e9409c849b088a09f40b284831ef6026459586f90bea4d443d98433163a0afc8eb82250b4e07849ba85f310f2132c59e87ad0a9639b2314c49b163a3fa415f8e1a893700442238a8c82c701dc0b14447851e0bb603b8157227a2a420c8c5650d921de47ac85b91f1d048644d9068823b28c48338b2281cf1a3c02140e5910a3c7a06fcecf1d4a35344648cac80ef01dc04d8191024210cc21580df01ca039c008844515922a4c54089e9153e2aec33681a3088e44c455a8ac30fca04e408e4121832201dc07380111ed60484564892d13d202943ef8acc8323126c17683f70322039c826891d13b24084547449b80ee026c17683f70322039c23b865f093a126c3a88efd0c5229cc48d873f13ad0bb60c880770136039c2fc8f6b0b320484176849d0c52246c80f89d68c5309fc48e901f13b11276547827f14f90bb6176860514e63e8448d42ed8cbe18a4176891d1e9e2a3a176c7a30dee068c153419180ee026c0738011124e2a3453d89970cc218140c883f70bf23dac2cc81210c5229943d1412181be039c00881a50241064600880e7151a01dc04d899714f6249c06f80e5088a4da4535819108562adc24e8ac5157a4ad409c8ab10fca04720c8c01101ce2a343308077013629ec3028997124e037c0d285f91ed6166458b86ef0f0618a4090c4670a3204cc09c9045000901e68f78afc80ef049402e801101ce015422281210f562a9408d81a500ee037c07287e500f21f0446585c71efe0a340c84079813e01e408d85ad01ae1a44176838b0d6e4b6485c8c891c2a35946fc8dfd1a3223242738f23191e354c5cf86528d6f1adc6fe8761082610345c588ab12a11d8662993a88d6f495c7c48897081a3f74054908f0e9e1cbc54992d708ee))) (q (q (ReplayFast.packedGroup 6 0x7aa24ac58100161e02246c385235108ae0cd80f124e608aa231cdb51e1506567da93c2819b134426680cd0329113e81683a1044d094e9cf82531cde0f1466b44298fe614e20afc15f02b608920d4c1a918c110062b287cc87e3433c2d4858907e10fee2a584790ae5060e14781ea8157029436080ab03061bb2163c565014a0b1a1cfc83b0c890e066f88c7d1c062324687433388a24db4010833286f7120c40a41918106064218ec4371bf90bf60cf86c10de21a747e042fb83421aec346859485e7197c23c906485df0d7492842e19d9a3adc1d88ec484332d0c27b90b704310b161628830832701dc0c942c5880220bc447428380ee147a12fc3e505dd06c60d581b11a11094e0db939e846f14140fd4233809e231210cd2fd02d101b633584290de62c5c079819f05260294246825f0cd61cfc77e868f0de61df458b8293033e02940798219091601b433590a30ffa1b0c62442198cd61a24376877320062c5c85187fd0d8642f2109c71925c9083603b81a51ef61be20bfd1d3041a3f141248437087605fc317420d8c7e172c34c41d98132024c3d941cb80ee12520e3d1c7098d071669a91ab088a017c3dd87e5009e4c120c7c4671fdd030e2228077051e069402a8e291ef6030a0c1c6c51c9e07ca03dc94716d62d944d78b231e6e107437a875325822da2035c2f910fa1114035807b012e00ac117920303020dac1b88325030604b494a818f125e2bdc3da9391056e2744404921103b22ffa0c7d18300560a5c04b833b031e03c40cc82330ef6019403181ac831f060465a809723060cec956800d0ef608ca0c1c181196a04348c1887d024a4a54222807b012e467407680bb255900ae0158181812e0cec11981e30302460a096c72925e9031608d81568057480c43e82f9230632d40dc86b10dba00ac6ac80c504ae043469a806b012e4a548c18cb503721aac782807b06d60c8c40f812d0fb20edc8d78bff1d0a3a32062c2f910fa01ac04b802b1ab24a548c19203196a06e435886dd0d563c1403d836b064a031422285d70306063c0e381c48307175c44f91bf10ca16b427d402b80d6025c8c18cb503721acc34a807b233a111443e802b0305063e28a8e771d26072c6c5418380d6025c1b8920308ce01ec062844510fa0be469a8183031e1d7c45380a50fbe12141f5418f80d6025c8c18cb503721aac782807b06d60c9422287b5272245bc15b8473007a202494a89d117fe165c55f91af198d060e8e9818e818b01ac04b80c500f64674222887d230632d40dc86b30d2a00ac17c806b012e03149018183123201ec1b58325088a34d449787b5272245bc15b8473007a202494a89d117fe165c0ecc3cd1f71060e17c887d012e01ec8ce844523a6060c2b480ed031f10ec09787b52589060e17c887d00d6025c062837123a6460c9018cb503721ac436e846700f60dac191919d088a240448e89251252248c2b2866b030604347bf80ed04ae083473f891a8307474c69a925b025e3a9c0c783870fae455c82a8436818b025c19d806b03c61ada04bc097018906064b888de81bb00441fd40c5818a460c17c887d00f60dcc0358cb503721aac3578f0f04660df45df831d042601f406e818323a607640c088af086d076606e8bbf00d60df48c19203196a06e4357876b0d621b7406281d9043228dc796876f014a1cfc2918a94843301ec17c887d2406460c0628cb503721ac436e80dd03b201ac1be8bbf0d563c14357823303060dcc787831d042601f422282190a72095c0768e770ad2277210cc2f910fa474c40f9183021a1ccc21d812d025e3a9c8d7811b07423a341db929483b32cb450b8255038f2dcc12940dd818a076406e81c71659076617c887d00f60dcc1199183240632d40dc86ab1e1e2efc18e821300fa031403584450d6e24ec49081df0a763864125820701da14e20e3c0c500d6037454281c70332111c29c41c7818a037450b80a50aca460c9018bbf046632d40dc86ab0d7e1c2c05b812d0d1208d43628a6916623d6424f90bc81bb0be443e807b06e608cc8c19203196a06e43558f0f177e0c74109807d00d60df43598695018a11141258539024a03b406e9294835b02dc77e848c83072b644998af113e21cfc34486c50d063d620c0c445124224cc2b491d301da118c2e5866f0f6a4e441628852818b025c17c80c51a6a460c43e8cb503721ab433b86ab0cea01ac9a182770a0a1e547a181ab00f60dcc1198bbf069a394c157804905c20f5c17c843b073e175c6898517071e4402062d18305f221f465a81b90d661a540358f4300fa1114015c10d024a016402a92950cce03740154097a30621f403d806b088a031404b810d024a016402a92950cce39445fc86b310861a543f280dd8176037204bc44500f6031404b81e700d60be48d592031a6a06045559340830303144a5838307021eb401e818f0c9a1b241168fec818b130c26985351ea1025e17c887d20321fec2a1887d24060fdc04b855d0d92175204bc2f91a6a079c03d806b088a0e1c8b78189030200f40b0407ba30601ac03d81e311aa32d40dc86b30d0a0df41198097018a435c109409785f201ac03d81e310fa21dc1b5807d046d01ee43e920300f6460c0358273046606e43558f05012e3cec0c181ad177e09dc1a68231103d06b619d81e70046089a0c1d18304e6) (ReplayFast.packedGroup 6 0xc003800d131645545cf8d4d06763b3c0ef81e51b662a6465640899d6e1b3c6e6400d861a01146c38dfd1d8613e44c58223050620047598dc90d9e0c2474740078006001c10e84ca800f07942cc800304fa035c0d880071a1e35246808d09135a235c2f184e30016141411882f9092a1b643b19155173e4ca412b82550a2e352c0cd85450c3a0a9c6a386f106aa1cbc69f83d105621aa44194007801a00040188c7d18e231d46548231000e1ae459b400d89e206c40dd86ad0cee00346e68d5f1b7231d428286d105f245545cf833b1b9e19ec30e8dcb06aa141c6e2400d89e206ec355800d061a160427881bb0d5e1dac8aa8b9f0112358c63e8e011c06141460c8df106aa37fc3cd81df1b3502265cf915509e206ec35586cd1e0a01fc6c58231106646bc75b84751d2501fe19d858109e206ec35986850d56178c0058dc117aa31c46c6861d0c32184c1f68d890ade0d546c18c1908de26d4045400d9d7e361c0058dfc800700340018d9f03c200a47a190fb04b6077c7368d2d19223ddc35886e71c360a1403f80031b3e077c006833b03c200a47a18e190f2a386c73681b30c3e39bc2c78221007a09ba03fc00d0676000c6cf81e100523d0c3ca89491cca43ec12d81df1cda34b46488f770d5a19dc35886e71c3609cc7358cd71cb6062c140854b1bca094428b85051ae500360148e6d1a5a000c6cf81e119223ddc35886e70d661a140ef8e1b181602241b590fb04b601fc66b9325011a0a04006806300ca067c087869280ff000c6cf81df1c3600a4736814d0c3e39bc0f0808906d643ec12d837100fe0df41398d2d172a39940fc8dbf1de608842d685cb234a00f416c414d8006367c0f0802901120dac87d825b032d022669680031b3e07846488e6b1c0e000c6cf814d1cb243ec12d8089032f00a47368d2d0006367c0f08c911eee1ac437381df050a386a044c0031b3e077c0a68e591c3215040148e6d1a5a07846488f770d661a141be8e1b1816187c737808f0012003403180650112335c15a8693032e043e08781ac811300a47368d2d0006367c0f08c911eee1aac7828e6b1de608bc044414d805239b469680031b3e07844648c90817b0a8c378878b0fcd00a600181e31b3d000e0018e6d0052079c70d4041801608c436c841504ad00a60018e6d005207a464840299a5a00a473784f1000600c4033852f0d561acc35886ad0d7e1a143b88677008232547b184b9097a14ac735856d0b46145c32e86210aea1df438f8351011d010669680291cde000c7368de504ba36fc020856d0032096c29786ad0cee1ac436e87710d661a14033803109e209f485d90c1067634ac10a822f04aa095c13f8b690b46296420a84bb014a145c182404184ba36fc130825b1a5a00a4737852f0d621b743b886ab0d7e019c27880031cda379413e8c0b008234ac10a822f0ada095405e85650abe074a05ec4a5054209fc256857d0b45010669680291cde14bc359868500ce1a1a014c0031cda34b40208c91005239ac9a486ab0d7e3254290837d0d661a1427a855b06764302014c0411922019c6968e6b26921ac436e86b30d0a096c12e8dbf22c6335c992833b19ae000c7368de51cd613d40e680231cce17a443f83ad04ae399411780288083000c0f48e6c800734b402080bd036a386c0a6800302b639a43118284829b010469684ed029906d60208d2d09da07940a6cc9106fa2eaa05ecd2d19ae00d4020852909da37940dd86ab0d7e42f40ea8c9100120034735814d1a5a335c01a81bb0d621b9c3558f05255a0a041258089966e35ca020c25b0112324410f8253008202f473290c70f5d02f673783b919ad01061298e6f1a5a379410f825b0a5213b40d58c0b018e010482890cb04360874159857b1c36098430f87f519621aac357876b017a1532020c21f01123244020825304b614a40da9167012608420dace6f1a5a1fd4357876b008206d42a1821d1c363d540ad8e6902de0ec403a8e651706113a129cde5043e096c8b18cd71cd602246488d2d09da098c1d982531cd1098e10f825b1eda3992129ccd71a5a17b435686770d563c141d68e5b1cce04342578d7305f20c2c15d824f103d087e0448c911b7e09740a6c1e51c3502f61b184a4811334b47bb86b30d0a122404480670062020c2a1808f02ba1e52044c4891a5a14a403380bd1cde3ddc35586bf03a61acc34286950062020c12d854319ae094c860808906763d0c05282631b7e20fc10f90c30f5e00840808e6526e605341d691f91cce16b41bf831684c7302c1318ae3021e06640d64489810616e2129cd2d0062020c3ca808e817b12246df80bd19ae34b401880830a5213b42a18c0b1bca06ec7a986ab0d621abc78787710ed61e6c734815d1c36098430f854d0aca129492e82531cc912962ec85df0bc61292244cd2d217e386c05e8cd7006213b40dd86af0ed61e6c0ae8e6884a74ddc72e8e591e8614ca087c10f1bc902f669681cd0a52019c7a984d1006213b485d80bd184e029470d8ae10cd6067c7d38b16817b34b412d8f530eaa1abc3b5879b1cd2073403384d11c3613b485d80310d661a541dc8e650d0a430419d80830a863d0c22880a50d561b3406b85991816186414787af1b7e02f4131913915c603c40cc825325ae122c24484870dda1d0421182a715fd1346041854304fa)) (q (ReplayFast.packedGroup 6 0x1fc15e87e1002e3ad2010c1131e160b247ff84c1098a1f5c2fc842b023a04f4010929f06460e74433402181f20074010807f170a14640578650827b3c2c2628fff00fe0af43f08017171104767ff82bd002e08a2089c077022642a42629351023e01fc08e81890fe207fa08ec07f09264d42089c5f9007e01747ff407f80ba01fc087d0b50bf101fe215807f21561f5c089407f9ba6043c03f8ca8821f374c087807f18cd043e6e982bd002e3f2c2158a6d0bae01fc64c91db2156043a03fd0ab00fd043e21587d7021e0be4089d35121520d54955410f85f242dc2158dd3057a29b400b935121520d5426f807f18ba32a46558c67193232b464d87550772140c0d582af0a4e1aac65187590742160463a407fa152131426f935106aa0cec15e90b7002e10ac536807f1a9232ec6a58d3b1a9a34fc28183b9055e01a42938d4307420e740d889ad0882084c25f407fa152131409382bd216e005c215807f19da3b3c1dc8eb9196e47e4427407f857a005c6e98fcb216e4d441aa842b11920e046718ea11d4a0ee474d83a100fe371207ac5bd0725037e1d683ab19dd034667a81b7270903268e983a120b632da04acf391a89022e15e806b1cfa19fc6a48d0f1a76178c351408980064a447f04053a2a6133a023cb61082232ca020cf5d278a2862018c3e70745009e32a85cd01a2009a000c01700060c3401880170002000c00c8041027a188c75e8889008e17a476240478c46221c27681b90d5a19dc1848ec50a363a42022c00710a238f2020ce3b000e3bbc27c8041214a40b42c681131af20ca46fb8f7880833b1c76083a71d7100c600b80010006011c020915d1d8201140188ea3059e070427c8eb907563b3a018c05322ba352c2738ec11c76056c65580311d9e3bbc19d8d528063139c0df86ad0cee00c462182f90c3618542f0901109fe12ca020c0030002005c023805322ba0be402080950612187c74b850302b635346568031239e4042020c05309c20be402284f91dde3c8439582cf06760c2404482af0a0606c406480411d36326c6e28d3f0b0e06fc35586ad0eb219dc2a29122808306c40458c7500823422064ceef019216348c5408b8a4e140c15784e10116319c651908b0fe9022e2938503055e13840208d451a860f642c387590eb61a0438288e321ad0106281803100810226777833b008a13e41678f211d1632646a98d3a80a74574765915d00a6025430f8ecc80a73bbc19d804509f20b3c7908ea11952392c6a4404780060c3400b4041a3b630642eb857b0b51005e0008003008a262c00691ad027a005c0968006802f000c000800d025a04f44c5804522aa0cec97e84df235a005c1b68041008e3b3c6a5852f0d621dec3738067050a38946d84047801a005c4c5813d22aa0cec97e84df0226011c6a68d4900a6096c14286e70dd21db43c28553097a2eb42d14053808a46b400b8d9322a9011e4c59155008a46b497e84df00820db419d8f771f621ac429486e7008e36cc7128284808f3ddc35886e70d661d14355867522aa0cec2a88fb10a4a148c29484bd09724bf4262898b1962011c170867b0a2a04744a3404786760fdc02284751aa23dc41eb844108b641141cb804700a63b14748851505bd014e142828708fa0a54252900a80830cec6568c6719561fd4357876b0aa612f446d8cb0802f02748aa400da6e2014c00b800d1316010471b861d173e38ea029c017001a262c71e8041973e001a00bc00d131601148ae915506c20d5478584df012a005c30f80de802f32ac7518d531a9500364c58045002e45748aa836106aa3c2c19d91cf048e137c04a8041001a06e465886ab0d5e12f40298f0f0ed63d5499d8cab1d46110418f4053996215fc0298ca2801b262c00b915d22aa0d841aa833b008235140068d4880a732c401884bd0afe270475c40419d9e32b4752909f1a99005e5cf898b008a005c76191cf0bf23b345b582ff1d2e013c123822707c21ad40d791dd159d005e00b8ec109d2262c02291cf1a8a1fd465886af097a1dac4508552802f005c006c98b0bc217e45c68953168e296c39f8565014a1a2436281f3039a0c840f5400791461eda000c003000e00040068d8f077a05746c4400d80020fdc00681e710e2022410e85f9239e01047678d4d1c0a374411880f50c520be417f8e9700a6022c2d88eba81170be402280c90116118a07ace051ba208c42bd80f5019232dc7b883d723a6022c574851d06123a5a045c3f705f210542068acf13222bec23f92de80830fdc8e7821d10e2022c1fb91cf0a0a0cb417f82f907560ef41668acf0982131408780411b9e371c6e18dcb171e46a41b08dc506e611bc63a410f859a13142608acf1bf6380c6f78dff171e46a41b08df106e611bc63e408b9a1e26b4684804103f9022600083f7048d00360008ecd001a457400bc3bd1d89003676580011d9a35240ef81e51b5e32a47bb86af0ed61e6c0ae8ec48003262c022822309f2200414180011a1e0be46808d091a8608c478683091a750006111828313160be427c80451002003400b91990112139c2f491250ec63c140f28e61000200c48208b3681130224749401793160c2470084e704460a0c6fd898b05f237bc7d683d90bae15e2006cd631b16088c2f4892b00ee3bbc1118665050613e40a3815d002e118428c8d88800f) (ReplayFast.packedGroup 6 0x398c01481e703c639d404b8ffb20e604dc243863d020e2bba04bc079068238b415f8f3080f7025c2fc81e91cc600641be8097048e0384153864900f50a9e04b801903ce078c12380e1007a046c3388227018e0a9c3269347049221540a1927d0656214c46042a7803207a404b824701c2398c1be807b80f6111c82e407ba39e00a4025804f00aa01ac04583870ff6011c03d8b631a9e1f4a04bd11100323f0c27a8d37003243242ad911303d2079c0f18e750992025c17582a7073e35ea153c2a7257203ac6cc42eba54246a41c2832f05d60ca204bc097119a0e14197804f06530b6489e4211a436183c1084327823a000a18fce97079a338218ec8b303ca38f2172c2e508d10c1e1bf9234831b3b7c6aa8cf7031a365a182d0d5090d02ae2b280aa85ff373c75c8d4b1b6249e471d42f5888a1ea2076c44501d9039622280e4829f11140a742f3888a1962170c4450f690b7e2228e70853b111414e42d9888a30ba167c4450ba50b262228334856b11144df40e9888a03a2159c44507e90aa62228d32854f11142c542a3888a22d2150c44508c90a6e222885a853311145c14287888a3df2142c445064d0a0622287e484df11146ab4263888a3502130c4450ad509762228c50824711140914257888a202212ac4450fc5094e22287c882e311140b84223888a1f1a10fc44521b9087622287c0843311142e24215888a1c5a109c4450ae10846222847283ff0e7c18e41fda66a0fcc4e941f9a4a628820eac58d27a9074e1f2811c837f01dc8a841bd8462012459b41bb855a1a9c38d41b7962a38620b1c28f034e04e4240816320c205920b1c28f1b5902f61ff8f3c808f2a740de8047017a19bc7df8b69163e19840b189ab033602f42228b4f08f606ec2cc85a7036e0aa413386f116161cd409b860f0b8a02f4023866f079e2b9c2fd88c307ee2d5c0ce806f16b906de0dd859902c626ac0238b1f16d2066c05e91c10b960f3c8d28b0b03b209fc0db41bb82c626ac0238b1f16d2198405e866f09222d5c1ff80f30376234c8e041bb8892035c1164163817a4a64023cb1f008e058c05e404783762d844d5804708ee2da20ddcb6103762da423b89ab08222c7c8e08f75153a09fc1e78b0a837702f40b18b1e817b2d9c05e801116c2103c0df81bb16c106fe0a680bd0022069403b80fd115e04a205ed24316ce26ac8f48b690b3e37f421d8b1f033644d405e85bd04fe2b9c58591f5153902f62cf80bd23a62b9a0dec28f153906ee8058b1e836f2aac5ae8b6908e2115a0dac27f19a90336005833b0432000c1399107019906ce97e80808363160c2c282da835f37d400141ad982e0c5a0c7c4f90661062e8738f54815b0f94056864e823b4e741da83cd19c9033633f8d04801704f40668cad0782329463e8c671952236c00540cd831e329c0c5813d18ce13cc15e837d037619fc35982f90dfe03340968ca5060232a2066c2f918ce04f415e8c5d07860edc6528ca300d6013c08e874907ca016409380cd032f02b489b418f8316319c09e82bd0cfe0eec1e483af194a317465189e700d5062e09e82bd031e1e547a28cab1952319c279837d032e0be40dd86ab0d5a19dc0d68c99061632941e183a9031631720d6c675067604f463384f303560ab428191230a8e1d64638915f0bfa0dcc1c783331945065e63e813d057a063c3ca8f45067632a463384f306fa06ec356867718e2437c652812d18ba0edc651858d26d644342288d35084a121a0c7c33b195204f463384f3057a0df463e81bb0d5a19dc0118ca521be31c208ec30b195204f462e811d07920edc2f98ca719461d241f286310f9d002e09e8cad007206f47e686ab1932063c1f28c7100160e8463a418f91ba04f20c5cb95194504f60c48c5d027a32940c583c51959062e6338189031e31720c4c13d194a324400b800100320be465581891dde0cec63384ed03721abc3b58553097232a40c5832c831332b463e813d194a1794000801705f2319c65884bb065a32a209ecc912156319c6548cad032e324409e81ad18ba140c0c48016835b32b4654819711b60cb20cbc2f9002e31743aa86ab192213c41dc8ca303560f2c65381c1216e326c65582b10a4e06b41a78196835b0f9463883a10a0a403463a419785f2005c62e8c910796329c85b8cab22fa13c41dc8ca30382326c0d58c990a06141a09ed17d027a32b41e28ca519220ee425b8ca2831f45f464890ab017242d46528c9905f232a48ed818b8bd231f20c4c3071931058e5b0809b00ee06945858b69274a09fc3ea8b5682bb0a6449c414d931a05744c3814d130e0154222816303122a420b1c9870022226404f8162831303e4738415d82ba28520b1c8b90342020c179809d16a1057658f89870aca0354008815d163622e40d08b2115ae16f45e0898d08da142c2f4914c82bb261c45c81a100ee159485c898d0fa62d4424187f0829b00441768163031e22620a3c44514de46ac26e856a827b31f464c8ca918ce26c4656411da3460c046528c5d08760edc1f28ca28227139c5f640af966a2be412589c280ff0064941402183ce42dc5a18168803b017401f811300fe0af42eb80211e1646b47ff84c109be13142fc842b015e007417a81b11d8a37fc7648d471d22005c6e58ce91d8e1d5415785030b0200d4355829b0eb215146e040af8bf2)))) (q (q (q (ReplayFast.packedGroup 6 0xdd20e9c187118624ec0c380dd03322cc456c8b2f0cb6107c69e80f6837f105408a4187942e2cac0c3853912762cb42088940830f2cb4595893b00ba2c6450b82c7014a145403d8b2f06020e6400140a786c2002a020c041151a06fc4b98411030d01060208a89037e25cc0ea8373151e247405381d3090a206c495821115062dcc4ec40a780822a242408823090206fc4b98a8f03aa158c48e80a7125608443e88a82842306fc4b9892b082e2a4c96b85ad00822a2421092a71dba11ec542404180822a4c1088a8b07ae06745398605052a2a3c32e81bf12e60ffc07981d50ac608641c5821710c60f7a10bc2111516010424081bf12e6075448e85bb1256085c84a4219951e2a4c32e8481027206fc4b981d50ac6247422f9193062218f47ce84a90e4a11542dd892b042f10b41698a828083084454581bf12e60ffc48e8a8f03aa158c546866903a20e24188874f0e961cd43908a9322f20b5c020838b07b63f5c24f8a7280830754547891d151a3e644b980f303320dcc423884b20660f7c2df80410eba231a108c1bf12e624745478211151a19a41c48f5f13b10846108892b03aa0dcc220866503a508460df8973151e07542b1811d1525075610881d52362075410b805d12e5085e54789d9123a0294546841100f507560df82170cde00845498a83151e069c7df8a8503aa152c15f847b090204e49d78e80842f25cc48e8a83151a106c4a2421184222a0c4958a8f123a27645b981bf12e50846108892b150e247417c805d12e606641278219151a1cf454489d9014a02dc34586890e6a1b1410b42199256084402e8973049e25bc17c91bb0e9e1d2c39a86c523a62a2410bd1e307de2a3c48e92c913b1084654981ed8b5a22ea0dfc011037d07565428a8f151624740ea846b13b107565428a8f1526247406a897313b202943fe877d0d1e14320e9ca85123a2a3c5458a8706261c843b987b1152507160538ee8837f06fc02e8a82837f2a340c382f900ee06941fb88a50ed1061e5478a8d123a01ec05289d8815719ac0554181851208420bfc543110505de03b86d282d701dc4c140b5893202d20a7c4330f4d051e0f08892828701dc258413d89ce1c32091c02911a9047632d817681eb312c74a4097827a3fa40014079852e03d2033c0190043008403c85ad012e004403c8067201d025e03c804d07ee38144958097153e2b344968ca11525025e96b8079804201e433780970aae1564091409780f234ac0268e630862108c69a919b196e0c9a03cc04d0be617c429887ad0cca0082015c0110041009e495892d1246247447392d70815007e5ce8aae8027079c0f48019009a004c6f4802700d646a49ae804d003237a4013806b003e3e340b58326804f150c023891f152e1fac541401380320134096801f009a132c00c81bf0026009c03c933d02fe32f2013c01f099606fc00981a7223e2aac99e8d2a803f00a4008804d003201fc015812d003201fc00f8143004e00a2015c01f02860064001802b1c0a0f1c6ff402b92de403c1178f8d0055009e026843b012e33ca00fc0290cde3b640268019216e00a42538143092219bc21880270636007c83a913f107a06048538240804f42dc0a38003023a009c0354147a16e000c08e81e703c6164c7988cf8828700a402685ad0cca008a04bcf27084a25ba033c92b2392496c4548e7716e625ca026c2470b5a00a469b866f0cad00a600c8021804201340f3820c804300a403c855903ce019c198807903ce019c2ac855703d20864010807d82ae0922010c029009a00840338f6b03ce08942c78d3503c63be2033c021005201e42ab804d20ba013c033839504ad019e82e804f00f215642ab811b18ae00f43fd8029009a150c33890cf04de01f2010cd35204634d401480790ab2155c0f481e703c601341988f6b1a6e019c04b9157050e00848538815227a0d6c9ae848d10f9025e2ac855704323d9413a8279042e061c124406780f2079c014804d1a6a205424190b71d0a1062014c0790ab2155c0f3804d0052019c2fc8671012e205408d803d20ba315c027896f028e37f204bc06700f201342fc86710ff646ac2ac855703ce150c11682b5023600f40278c5704c201f60a3843d114e1d7c7ae83ea80cf01e402681e703d200a402a8059048e08b40a791dc8053079c026820d00f201341af81e903ce0cec8d5802906fa091c045804f0569013603c833b1bd201f469a804d06ca04b47e580670052022c0e9843680cf078c04b899d00f20d6c1b2833b001600a41398b791aa61dec0338da4812f079c0f1807906ca0a9a026c1e7009a025c0e292f4812f205403c404d80fa01e40f3804d20ba2052026c09700fa013402781d503d9025e0a1807d235634d46f48079043e16940f1843703ce07a404b91d30ffe089497a804f054f01ac066421f80fa46ac0e281e7056907166f480790676013c014806b1e4a19fc1e38d4c828701f421f409780f207a412985d1267901f602c811f024a015403c81e7096101ee8b092c080f301e403d81e90032008c0708e6306fa00a403e812d25ea0d14027808a80fb01ec03c801903ce078c6959113043e01f40709341210a049401e8143038a3f3a03cc1e70032025c03d8e630052078c0f483f70a8601f41769341086e1fec7fd91d31d5601e415f90a6812f00640f4800b00f6) (ReplayFast.packedGroup 6 0xfdc21c91d3125e0fac3af8adb0169013616c822d030e0b840d6400f836e003a015c42d0b59008e00c807f0006008c02681e7005200ac95381a700224954240938d03d234ac889863f0c7a1904888837d04ca078c8398227045a0e8c0a48103108a271c0458b3326f900ae01191910051008e0f3802100a202b402f81e903c602040148aab0056033421d802301c234ac4cf8f71029a0902056c4f70365014602f8051010301fc035405183ce078c0f4802100fe00a42eb800306fa01442d2802304a60cec27e81fb10dd01463378227045a1f5c063859100a1017e03f81e703d2078c010805f01024bdc116408183ce13d4011855704ae4bdc040405f8042079c01484c1099a444c19d92f7009e08b415c8d35133a017c1ad803710ea443a02fc00b000633044b8889c805b00c402f830b1a7603cc6a480fb04e6000c17c802d1a1e340403981e91a9629d40c886a5197605142eb913306ba2de2039cd4905821bec33a8f050bfa06f48d783d71a1208bc7798cbb076e350c069912080bf351402f82391975017e01880f3013a3bbc001815d061d00c61908d49035e32ec1e18d4500be00c40a2405f809e24dc0d7803b00e6049c6d18b79015a097a018c5d7197601cc0d782bd01e600ec03580c900be34d402583c916f210fc6a3858d094e00c2064c1af01e603b40f28cbb1a02343c1db8d430b1a034c0648d09044a08c453041af835e03ca016c0571a0234ec8ef802d0126343c0b883e11a861b3c684415da5ee35141dd815c828b03cc0a2800301ae477c0358d3b0a0607a46a581fb14ea1a945bc937706ba057c9b24239828a070e1e18002828b03cc07d8f211a8a0efc6a340f381e605120c8c15b0d49062e2fa82de81e703cc6a683c702b903ce6a6800301e635141de815d82b6351a0a2cd4d1976051400180f3078a35120a2cd4d079a32ea084cecd079a33aa07dd0ab01e74d441ac810901e633bc8688ecf26a20d8476483591d4a0c746a640f3828a4d441b080f319760f2c6a340f3a6a20d6419d836121a2206407d815d1d3e149c0c580f282bb18741e58ce321623c5a07dcced07963b1a079c1e51c6d02f61288538816303ec5b280b1002226ba058c0bd0162043481783cf153d02f658780fb16ca02c40868bb311862d6c0798b23153e40bc4a38199008e058c5188b5f0aca0294098815d00da19945a940b1928e011c59184d90dea1bcc34780b11462064480140b1851e00844a380471646136405e83f703863cc405c8063057a043437a868f0de21a7466880b102a2020c44841c3821a03ec5b281c319a241740d381370be9070e05e83f7017102f659180bd16d6011c5188565128e136437686c50f0e1bc43c586d720ce19ac0528199115a2e745ad91d315d61f9c0788f9f038617dc2d08449047214b436a40bd953e251c02384d90de21a745189067033203ec5b28dfd08462d6c03680bd16a6035c70e40fb81f609d481780fb008e251c24c91d3058a01ec0528a3081f709bc07d842b16b6251c02381a101362c3c8988b5f02720fdc24c88b704fa041c0b584670106302207dc947008e03ec80f8a3081f7119c13784990052069409481cb013a007407c80fb044605bc5a9426f96d6103c13742759462011c3348947014a424c591426f928e2dac8fd87511dfa06842d98a3084c3066c2254247883e17ba094c1a500ee04a210fc563080108660d39048842f2b242a58ac4840f00d42f4901083a71b945cd8d84838331bc639833f18d906ae05180b6830f4ec416f40d581aa256a0bfc20701d9039668a8e13106e321205cc0d7014f273c031c0030013061c0538e011a1e00246f8852700c6005c00082f9061237bc281832d1a1e380427091cf1dde0cec4e440639bfa334403185d7239e3e8c1d68dfa80c7343c6688dfd006a380401f83c51c0a3ffc05c82f923b637ba004ce0109c2343c0538dfd007e03947028ead1bfe002466891a700c6175c7d183b31bf5018e35686771c02146c05c8dee8013029c0728e050622343c5fd8e011bfa262c8cc8eef00020be46f7833b06b2140c0c49349065a3ec435585db0bce148c292877b0cea0e4c004806322e60b72072cdfd01ca0ef46ff40e583820eac6fd40a7814e039442c830d002e33441e58dfe814f029c072d0ab1c09029e0848cd1215605fc0e984b726a238046878df11bde06ac3aa82b10a4e140c35587591e1e16046dc8e5d08823db407280a70c65074e08487bf19a1061e03f8e0282130c3401f812d04b202748ee40e5868e297a03ac109030e126406a8d5b03a6061c06e810901ee126406a8b39165a2cbc5988b27008204745948481051e4c6c55580e500ea015c16c411d8cb616ec221811d10224b44398856f1fed084624087ec83a734f4084c109163246c40c3412b8c1e095a084c187253224ec59880f7164e14e40cc80f308122cb4534810915b20a5c2e18a17014a1594286868b0d121a74362848b05b6127c38a8f59025617fc5818c87039a498a084ca170b96469449d82f90a7229a459680a50a1a1a2434786c50efa3d6485181cd0a8624dc0f5828f008103de07b8109030e074c3378423270e12a472e932e83a724ec0c3849901aa14e40cc80f7165a356c39e91e7164a0b4456040f7830e2b6406e8a6903a624ec59781991a7a105c07b41d3830e074c58c81d58b92)) (q (ReplayFast.packedGroup 6 0x403c569914313b5008601380430e66004413e802700fa010c010819f1396415406e87a512a901f6023807d125603144c08733004d0316008804280fb010c94c802700862b3433081a700fa4e2c2e589e5234a1cfc77e86f3162e09f424e8ddf014f0cf416f8da3007a35d203ec047130210540138acd0cc20982013c929008624b405389210a96009c020807d0336069c23d874304fa09fc46189011236248c2b291b1026e08441ff8f8f123e24943bb877d057e0e34397871f06a60f4404180d7060a327a053c0430cca009a03ec02700864a6447340278086004492d88e7008224ac494892d14fe091c48f8019004e16b496b84211d9e4a9c2a58920808703140218103014e01040d18f570eae1bdc03e892b081e24047d084d904fa472410182ec80fb01f4021890080fb031405381030082068c7ab87570dee010c0148fa109b209f44f4827f13ae026c4aa824b13aa172c19e91a505be07ac13e85cb067a469416f81d71b4600f403e40c5818a029c23b80a7020601040148133125a146404e904d04fa03d4188832303a22ad2021c0a7008611dc081892d12820316053841107ee11dc2338133013a072c4c2404382061594053804103461e647f88f911eae1d4c80f80a70082068c0818565008624ac5d486e126c6247a021c27d014e01040d181030aca19a4014892d0fa609fc30b89211236010c04e809b0b6a07ac57b81d7067a04bc6d580c4820701040818981014e19b44948acd139a069403b827d093a05dc09b8d7510ba041c041809f08ce36a2081c0a70cda24a40d0810d02062ae425187511dfa24a439f89e48207043408191d32715040e0538411201503a61c680e881eb120c09c816908be0a0c1b740f381fe04a2053c0a712fe03cc07a40a782060424053863b1f11042605381031f1203f40944103924e2b1408180410cd61fdc4f141038136265a053c12100e6029c66880771b29029e06b80a70212040c55b412180e62a6c562892b0a2a3802084c073085603d44bf410380c601cc1fb83d703fe10d40928cd1076e040c406936914d5040e56289270e721bdc26c804081eb249c0208ac50cd6040c53580f50695040e4f1892715362b14020873312560664086873f0d123bf436286f323a63d647d481cd04fa3d2c83984371ed503ce0208ac5124e066408680731ffa2b940818efd0de63ea413e85cb234a016c01585fb159203cc53d83691c81040e02089270e7e278a07ac0a513c503ce49384c7008103a6398873b02e5019e4bd89750e7a25e200ec0410cd6019c94c8041033e19ac2b280e9003a29e4802827d01060bb2074caa7155a1824263809b14ed00760528217034a0074001834d069236a2033c0a50aca019c03680e915a640c410b8aa681d303a4020406d80ce02942b2804100da03a62868cdf1f1d01b6020866b00ce0294569850d06961a2477e86c50de6230c7ac8b17039a09f40368aa314c647bc0d382d31b4e04bc8398ddf041e2a82036c54b00da2aea033c5390aca01040cf8067130a10a453c827d0f4900de94c91ab272e142486d9137116200da072c05501d1038672e8f270dc608141ce40df80323b1a069c8d110e62c02068c8a70ebe24bc0a69055034e22040688565014a1b2c362868f0ee6143484187fd13a5034609b896f0512229c3af8565125e02940f981cd0276395c0c58161044246ac2fa82b4819b2b0420340cba3be031c0658e610191032e65d83c31a89032666283c31b0d031e67583c31d7d02b6016853c81170d9c1118370811301cc0158b7500560be404480ad01a2336c04540b596de0cb2056c309011201cc01585f9125608b417c81e50e8e3b0c75f89b11d1d0226044802b0bf224ac114822d0512037c7b68ce4811301cc01582f9006a0224068808b9cc2330a044c3c505f20c247668207078a1552040c0e500c501ce031802b1bfa006417c80a707820eec0398e171a323844031815b106e3222039c063005637f41d483bb014e0af400c82f900ae01cc68b8e0f1c1219fc0ad8b9518f501ce039815b1bfd01ce03184eb057a01cc33f883718f6320c5ca8c7e80e7018c15e8d11035231840b880611851017e69485e9268500ce33f8002805700cc17c802b0676017c33f802c80bf0c34001402b805600ce00c830d0006002c019830b05f23b8c044805f26860d041a680510a7a09dc8d08e951992012410f914f027a44bc640876480bf19fc0458d3b00e63402028d3430a7a398413b402b861a000c01682f90cfe00640f2805f02b600ac6798d1b13c2163422884588057017c0ad802d061a000c185801905f219fc02b82df01760a443558f05007232d401580cf1762420473092ad049e46bc07a402b80ba00ec0f0805f02aa056c233830d003200b40f2805705be08740498cb501064dcc13c802b225a057c0658307062e01448998481066d00ae186800300720c2c020802b19f235c418f8109139614140248b96805716b4015854f0101017e186830b0032017401682f9000619fc0f2809300ae00e465a803b02de264c02f83e102e20b64383812105fe01041b983490fe6092c74883ef1b11017e1868019005a0be4001867f132605bc185805d03ca015c01d821d0126020c0b281a700a2109c2a7805f026602069c58dd515c9017e4678ed1043a44b4112820b0b4e0e84131870680a3) (ReplayFast.packedGroup 6 0x8200ec01d14ae01e4009809f80ee030c09d811f152101e6402801d12d6288c52b84db209a2ea43af827f079e284200ec09f003a25a40bd8a20803b004c04f807912b646ec3a586df0e9e1cbc20e88130342197c147811713da481423b92bf00a61454289850f0a9615140fc856f013a04f406b8e1f07a619fc0a28a010e0200741008d06828b0af414a849f036217740dd8318827b0a3c24c8029013a07ac0e68021228a0dec0fb8a01068601f4135409f80ee027c09d80131522047c06140fd81fa2a4204fca21034204f40a289fb01fa2a4404f8f5b212105160d085bd049a1bf209ec3f700ba03cc201413b813e38a41fb807a80f30a4c0d0865f081e167c2cd84772016413402992bf0e96177430b856f05b500767c2874b0e761d3c39a8a230ea6068432f9205081e014c95f86170ade01e44f691f50fde286c00e8a1c826b152c05840ab9a6a041c0108029216a169c055806b009e24dc136818105d218341d082e6826700a45da8437062e4314138867d03d502ae0148943008e26a458e80ab145904c650d9205243a288a094c9a1092e2b6c59f41279f8a4062092c02b025904860d381530c5d041e083801e81d303a43c4411d851e002c32180032156007a034cc2900150196614806500d21132082c02b1d810406080810505be055a037c3f900dd04261448012820f4a9401041038b3e047207ac3ff0229037e2408019013a3efc1b88aab06ae18f41478283232503161478012814f2fbc0b54099814219e203ec17500f501b60cc8a33037d010e33784a908460672020c23300d5009e1138012804b167481f4021844a004a00fc22d002500762dd83fd10d1006e00988ff004a0a3c00d809d11da069c24288d9155623fc0b391e511d623dc00e813508e2206c47e859f04ce0a64497401b91fe14e400d88f908f223ec2a588ed00421d343c186bd008623aa00dc28f0a7223ec47f854b003e19bc00e847b0036010c2e4842311d612a43028e8311ee1e843cb802702621bac36f838b04d23f1c9c38da1039a0c4412a80eb0535007e47e828f11f614e42a5801b0b3e378c3ce879f0f161de400f88ef003238ea00ec04311d6181400d88ed052623ec32e88f50082152c29c809d00da23f42cf85bb00ce23dc555817d051e23cc92d8563091e0072036c04111f6152c332853880cf11c40ca8792808323d402188eb003601043378013034e23ec7df853908f63a0c3d086eb263223dc240813901be23bc9d782bf051e3882020c04311d6181400d88ed052623ec32e88fd0b3e16ec313879700820b6a021c01b11f623942b2802520aa14e4021877511ed010e09b828d1fe612040a38ffa804b006c47689cd11f1006e47d865d04fa006c01488f90ff611dc021802511e612843a586c503d6073480988e4804b010c00d88f908ee00943fd802911da09fc475827d0026082414988fb00ce152c29c849b11ee23942b2806d11de46148f083dd0a161d2c36283cf030623a40e6823503e101b647c8029053a0b0c9c888fd0056103c6fe935f125d019e00d88f908ee1fec47d889511c9010e00d88f90ff623ec04e85390fa601062b288e4804b027c3fd88f911da09fc475801304fa0a4c47d865d11ca15942508f910f321d2c30b86c505b607d411a935f11d1006e476827f11d6004c13e88fb034e415429c854b11ca006c02090791556099407588f7050200944794041a0aa14e409b8ff311f602640208281059223cc012861111ed010600981e10275006e47d827d04fe23ac472856520aa14e42a581a7026e0a4c32e878d01de006c04c809304aa085447a821111d2170c47b8f410c0600941c6839311e61cdc80a83e28037069c13f88eb11f6415429c854b026e09f47f98013155623dc01288f30082006c0c28337070501060d390790f1a0b6492689a30e7a4172013c8fb0cba05b4476402191f623e43fd87e8803f104c45e40138026010200ec5bb07fa4862009c01d05f2010c008801306e646c42d6892b003e00842cf806700563b0a010c043003a46c45d481ed003f010c00e8013236224ac39e8011130a2e7455d401380860044013819f0026007c5668985156a19ac58b807d155a12147f5401f8026009c0cf806d1566007c3a18aa0803f01b4021801112f20084495801d254e108400f406d8cc2004c013819f22fd008602191b10039004e0098043002200740368ab3156a0084550854b2362009c559819f21de3e5c2b289de80db010c0088027033e01b456689850cd601f45568665090a24ac7f5923e80fb010c566801d004e33c4277892b049610b47708a7080db004c010827d008600748d88661004e01b42b380271256010c008819f175220942cf81c506ee020c555897c80db010c008892b237e07b2010c0430cca12142d68006803b0084495801d0cca010a00ec043004224ac03e801d253201b44f4401d80fa0084495804300220074036c02700da010a00ec043004224ac0d38011003a01f43358027033e25544ee84150e864b2c13e827f13aa377c4eb85cb234a029a00ec0211256009c03e801d00860084332892a803b00744ed4021804e010c01080b10e6600444c2402180fa19ac0138021162e1bc4379878b0ef2031428a90830c72175c96b84130bd5031603e802700421fe44ed40218bae009c03e819f00860084798801120aa))) (q (q (ReplayFast.packedGroup 6 0x840ab85a704ae397413882b30f9e17cc6d0402f8086005420680370cd60bec7f39031259600bc06c80a10146200c403867880db011400a80070136010c01b866b121e259417d841b2596035c009914513ed011600a8499000e026c036808f008a026600a81a3006e010c0478f570ea23bf4003809b0cd602e4485881d104214e404c82fa808b00a424190971d8e0a3413d837b008a04fc11090ac811f005423b806d802a001c04d8043006e19ac48b896d10f60bec12580d7002645144ff404380ca0054058847700ca0054003809b12ba1e641258013079e27ba00ac04300ca00545168665144d005601b80c10086027c3358015105620a4047896700da009408a89f901670f3c009406d898e1bd434786f10d3a067c04c806c811f010c08f8a34802b010c33780151f7e037200ac0370182010c04f866b022a004c0478025098e1bd43478014811f0f3c82a89f0802b00dc060866b002604540cf8043013e019428680b303560284041801500da1a7437884c7162e009413e83cf11b227c200ac0db01b2023c00a8681103a208433940c180862444332890a8087027c0218911006e0194484854b0022006c23d819b0d8e09fc0098905079e240c46182ab1219010e0328043145a02e619d8065057e000c00b9307225a004a021c037013e067c2a58065017200444ae874304fe004c01283cf008627bc515824b118613647cb8a290de218e425a40b9813e00dc0cf854b00221d0c13f8013004a0f3c021820911860e7406089650172258a060c0370cd6105496589f713ea02e61c680231d71027e52a809f0cca28ea04fc0650162245c94c896d006e19ac0d38415057e4b2c4ff80130b96058c8d28ee101c207640118017023901960158065000e004c7b5926122d24ada032c05d00ca46c44b340658026019404f802b0cde0fa44618ee10bf203144ff89f507fe38d413f8025026e04aa032c02b018a019406b80b9049627e403ec101025d01960628a55005617e42cc803700ca067c17c85d70cd60a4c03e8a4107fe37f412589f926be0094302827f098e407471c937f0dda15bc196850105b501f60628a55005617e4039824b13f24d7c7938025044206d2032c91700ca2444003825b00fa0fdc21984270036243408c874f0e6a1b5c00983cf1206092c060407d80ca2444003805d0036019e2088013079e37f4125890280cb004c216866f018a245c9d185f911860fa469b8599121a019448281370b55019613f80670952243a01bca59018a019403e89690cc2244c0cf803714ae094420b859f0026030c012860504fe0a940e784710b7a292c0b189fa8187295c2cf9055146e030c06b8d9d222e27ec8fa8a42818704dc7f99055034e2b2c896931b22224d8419b8d1a806f004c03281a7018627ec1e785cb004a0dd48d2827f008e076409d8acf17463b84461803711c1030e03e89690cc2244c0618047022b105496540c380fa25a404fc24b00e5019603e896914a2001c23b806480fb01f407e801114a101f604d8011000e2942032c41122ea004c12583cf13f500560118485013a4c4c15e80172726004a003c0fd093200a426a8025000e245c52c8839106a28940d08013013e25b4208838909b61d2c3a8824b0dbe3bf44ff85cb234a07640c190fb002a28c417d850d172206ac04c802f01b202848cb8998802b126401480fd0b9646940ec8183039a245c52c809f12da10440d0801500fa01947b591fd149e181c898826b1ece291a032c9170342126401480fd084e0db452384832262293a00ac0fd093200a42e591a503b2245c0d08a3b00ca291c8988a4f005617e47b58c93002a2eda032c029084e4cda003c0250c0a001c4898907018609fc325890b013a41c400d84470025001e0128007144209fc4e6400783420094302849901fa11dc08a801300ca07e456f84cf0b3244b400381250bf1001e0148006822b09fc7d04065813a0cec23b8f850e961b7c3a7872f03420094302849900521354009828f088e060c4ad81cd21f6104403e826b03ee089c010859901ae014c17d83d50a920af433f836f0906049450e806518d103f603c80fc816f1e7c3bc879d0f160e92012c025142201e4506801112b2283c3318905140209443998a03016e28146788a070e7a0bf450440b7804a28445078079141a00444ac890514021ccc5018a13254e037c1fb84211416040c5044025942602dc5028a0f027a283433489050342175c407880b08f2152c00987d307f6014c2af85610b32138c04f912d12b2035c17d8024816f04f45068a13002602dc4ac8a0f013e241205bc13d0676283448281a1101e202c20881190e9e1d4434e8efd013202dc0bc81148133036406d80b7016606ac04c413d8cde3efc509801112b22414500819f141e28142a5874308f609f409e89eb049603c453f8f970de21bbc31c86370dae1e0c11e93e103ee1664013413d9426281400981a70b96058c8d280e106ea076450182bf1dc2008c000811c8277069c24291e5048903f600e8a5a80f301e400e8a2514b205ec4b6840f09b609344ff8077027603f203cc917003b007448a890700f2006c128841d062901e600e80c300f2242c08fc013013a111a061c1a3120d01e600e89150026244c3f487570dee1d343c1854b08f20a3c48386bd120a3cdc00d81a500ee111c0bb8055117e) (ReplayFast.packedGroup 6 0x10ac0cb8842803b080489981dc802b005485a912c802b001419d8029002a34d48d580030cfe01ac027912d126e022c1b5936d2502009421f8317003a0ce2012c0c706024efa00ec5d700520cec001867f00d6013c49b836b001600e438486b30d0a0c94147815704ae02349d084fd05d240d4052839f018e02ac03d8112802b0cec001867f00d644b400e805500b22f0c86d80ff0029007602a833b000619fc035801d23520bc48c4814f01e5007602a805905c20a1407c8015851e050a003c41504c100160028a21144a005400e8075004a288c902847b0086105c0038a150a2a0afc69883d50e5a1c3a003c005004a288c00a8043000e289448381991b3a27b400e807508f648140fc80191d9e16b40d3816301c228749368130804b009434d8005000e00bc94c895b085a3b844f680f1120e0664337801510c203d450d4025800e00bc2168005003a4a644ad80190cde01d40fc80151442289432e8783002617e49d188610b32286c23d862525a20ffc02d8605143a33dc400827b004900be0028a15005e00dc021c005000e126406a40378e1e1a6c0028907003a01d400a8007033210540df8303008a03bc168888b143500be0178467000a2854510801d00ea001c0fc8015144a197424c872d0f060afc24080d5143a105496883d10b320e342488a1a805f001450a8007120e00545c2895b005e286c20480450d361a7c38e872d0e26001450a8907003a01d40fc8015144a205c23d82bf24020c0c1e883510106021c04282d507222b3c188919718c900be4118006803b001c0028043005e286c1fe83ff003900be002802f142a001c021803712b6105c0ea8a228087001c002802f142a0cec00a8a250086108467393010001010e002802f142a001c5128a210932286c06a866501be288c0818a1c806f0014017805d142900be00a8005000e28844838499005e00dc51192050086286c229878f0d420354022c19923fd010e0028a21006e288c00389070932035478c91d313d900de3328006805f001c0028413082a0076511929912b5005600e8007000a005451180d703f200bc50a8019085a4a644ad807302220632017c005144a01d423d81f901ae288432e8037005e1664009822d04fa0a243158024806f001403a82bf000e289423d81f9002a288c06b84990f3a1e8438886eb0e3e0d4c0418357034e035450e8d75082a0094009830326320a3c1688a1b02ae222a017c00500ea001c512847b144207e406b865d25a20de450e827d263500560028a21144a19742cf8015142a1454209801d03f201d405b847b073618d431b9292803b035c0038e1d002500560038015254e00540028007144a28841fb842f0842256c50d810301be287200ac0050032001c512859f0bae035c51081f9002a0fdc21784211d9e256c50d85ad0206039c50e4015800a07e400c805d12b6105c7604007802a00740848006803b00dc0418015005e001c00e8005013602743bf895b03f201d408c84110e9a1c749008a150052041201bc015006e00540038013002a00bc02285b7000a010c06b895b13da03c408c84111995010e00a802f003a01142db8029000a28844ad89ed045a07ac2cc84770232014c3a781f90e6a0dec50e804300de286a022c0150052001c00981eb03ae03940bf8020806f02cc003402f800a289200aca1f000b00bc0098015008a001403c844700ba020c04e8a2d0fba025a002c02f000a005407e8966805f00bc0028015002225aa017c06500ba00bc1fe83f7000a00dc00d896300ce4a9c39e80dd09de2582017c02f0b3e001402e801b00ce1e4472f896280cf001400d802f0b3e004c00a875f02c6259423885af04fe0262032c005006e019403680671942004400d4067800a019a036c0050826019e008895c80cb0054032841307fa05348e98a2880cb005403280110ebd0196017859f000a004c01b8011003625740b1896508e201b44b185bb01d2114a017c005002225b2002c005005e245c00a8a5b0e6628c41288417173a397c523402f800a00540174005802a03f40028065146a244401b8045247e1bc43c586d70d3a004c1288029051e02740c18417173a08ac52089f900da47d452490fb09060db2032c015000a00dc022923f0de61de4378878b04a2152c8a7863914cd0016032819b0026019c00282510e66105c2cf8b9d226a16d42de80711bfa058c5158421147d01c600989f713ea27bc147931b15561084075809300e20972002c013002a29340d3828f0272120498d8aab2762024c0024067806e019408680150cd6019c047875f13fa136408a86f10de628bc39a87790f862914210873d254e28f43d88a38811f0054009806d148a023c04cc3cf0049023e0e3931880db004c8fa8f27004a07dc13f906b098d019e23880370336004c3358251247e105c2cf8b9d04ce1bbc89a80250f0616f4968854b20aa0bda032c19b0026005401b866b122a094420b859f051e019448786030f9611c4152890d04fe241482a91f51216240c2a581170f3a4b42032c28f2636035c6ce81631205011607e8a52805f03f452a401580260054032800705160f3c0368045034600dc0478f570e9e1cd404d84990052026419d809d03d6027c21b80a1005e019a050c95700de258a04fc1d70412010c01e8f7105b2013c15140438b9204dc307828b045a)) (q (ReplayFast.packedGroup 6 0xe01980c5003200ac69a800300024d3c0688106800700140118002800b00ac00c8937009e01aa001c01900560004008802b000219bc00c8d352356000c0f580051186041c0108271008100162e58065025e469491e853f0215000e00c80010056054400a40018006000400c802b000a00bc00340058006031400c8083001a006485a801e800700ac01b8001803200ac00085f9235642d40018005007a046c82e804f0096054c95c82f3205a48da002c003003200ac00085f9216a0314002802100fa00740f0886d00dd007602385d700523f2c0128031135205a4233901f1261000e00c80010bf242d40414001818a006401480390162000409680268003175c014801f21560074001802d000201341be82368073031400c802b235634d40148005007210dc5da803b007a046c97a812d25ee012c5ac823f00be07ac11d81cd06224a740448033004e02ba01dc0191a6a008400f8107026642ac03d918900d500be8e98a6f005d00e62e58126806f006421f403180c6020411b80448057015402c80c5003200c40c9401b831e007a00cc019003600ac69b85f9006e0be402b803900a601e416f806103d6076c03b8067056e0fa41728309024632d403480028073006401b801b00563dac01080391eda00bc02483ad007500e602d805700e601c200dc02d003600cc00c802b000a017401b802f03d607347b987fb0071006e01680190056495431e92a70066016c02b805d006e07ac036808d23a600bc00d9332811b006c44040138276004a00ac0150025000600080ac80630004018408b81c2004a016c0010059022617a8012810f060c009408582c6004a041c001012901ee170801280f30b6400940778552004a03ac0010ecd01ce8b4801280e30cac009406f8002135a036c6970025019e12b801280cb4d7c009405fa676004a029c0e3002501460008d0c809b00046804049800232ea022c00119f9010e0008d18807f00046aa403b8002350a01cc8a70f7224ba01bc01303be07940c14035800235140e18cba80670004687402f80023512013c001110d0096000853c803b00046a4401b8002266200bc0011a3d003e09a8046801703ec95340098442004a003c14d1ab90006009800700ee002c003801704b23bbc2fc82bd00122234007915505f20a3c0a0933b1e1200045ba81fd0049005e00b802b003232d40dc86ad0cee01cc02b82f9000e006c01780328037006c00580170056006465a81b90d5a19dc03982f90039006e00b91b1001d005e003905d0096046c0a9800b000e4174027806b001e0044190801700c62f2433f4017a386008c3ca4011a0ba012c08d8120801f00a40058007007a004415e8eef111a096400485f9002e015c381802f098a0b64071828f043a060c013800f03ae086c7b691d30c5a4cdc5bb803a802300a40058007007a32d40dc86ad0cee004417c802b00ae01cc017801b003a0a3c10e8183001e033c649912503a60702019c05f26860aec13b401d8d22007200dc007002200ac2eb801a805f024c16c401b85f200a41878003007219fc0288093059d0046014800720ba0c8408d804b009e01ac00b867f02a61e52005c00b06760be433f8057000e0b6404e80610ef60622005c00720ba013c19d8017057a002a003c0070022006c04484f9007e00ac2024011800e017401a8011000a006c003807300560c3c168802f0e7a1a448e98407114e2bcc069402f806a001c044913300221c2435686770056006403982f9003a000c06480c70a0a325c86f802f186a0bbc173401d8cfe00dc999801c8037001c02e801a805f017c019401b800e022400d805b1e0e00ba01dc2f9006e0092017c00700560c3c1688035003601cc3fd802f23a60b8c49780cd114d00be015801900e6022417c8ef5005e00dc02f81e103ca008443682e6806f02f403a402f9dea1c243568677005e0b9c61a8e2724a100d6003802b0bae0be40658002805f19fc413801c8037001c02e800700220c2403982f9000a006c017892f07d6229c05282c708ba01ea017c01b000e0044184802b1ed215a477a8dab0ca601846c38ce71d1e3acc02482af017e46f200dc00700220c2419d802b003201cc04482f90bae0e5412b8521004a07247658ceb1d26362c27687f521d200d408886ab02b2006c33a8f8322bd009605a8ebe80230044003401d9cf60aec6bb401185f20cec0194007800e00441478007002a34d40d38025003a041a012d1d30202092431f904a802b34d41478015034e007610c84af1ae9005603e8106801701ac33f4007802a001c01f82cb2259001e003800b0076079404982130122001c00581e5218e078410683f70076024c10981a50042043400a8003055a1c243558029196a21ac0a5886d00aa03b48fc8487115e38cc2558005017621249568cd119d633146668ce519da14140f78bc7003a04a421a814d03620afc07b874b16220a7c42f401d80aa08349d38093034a00a49c885f1009a0094150400b800e005414780a702d1001e00187fb000a001c0418937009e01ac023867f0162159436d87d31285001e00a80030052002c147822d004207ac017843f000e1f141e18d28800f00148d58015000600a465a801d000d00be014800b000a000c01c8cb50bae055c0978007057e0142003c0750a7229a433f91c5082a02a44168006804b) (ReplayFast.packedGroup 3 0xc8001000602c40038005021e031400b801b1316473c590827f161a41548aa40078032000c058802b000a0314003800b001201446fe83c1008637f44e3811b20ba0fc4025815309ea2222004c00b000e03140028003000200ac00c814d034e014c042808b00ea3c7400489c704860b7c00991112386003c01f400b800e000401580190021001e01a8005800a0064015800320ee00ca002c0190056000400880010056006400a40038006031400c8001000a043c03f801b22aa002c242808717723102002c00301f6000400c90ab00fe031400f81eb059a04b42618c408007020c00192f700d5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28348 : (runProg 6 (evenMask 217) (s28348,get4 s28348 0) p28348).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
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
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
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
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h42 h68 h78 h82 h84 h86 h88 h92 h104 h106 h126
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4316 u26 26) u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1262,(R (R Z5443 u87 87) u96 96),Z1262,Z1262⟩,⟨Z2247,Z6498,Z2247,Z2247⟩,⟨(R u63 Z3125 63),(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z244,Z4492,Z244,Z244⟩,⟨(R (R (R Z1521 u14 14) u22 22) u26 26),(R (R Z5531 u26 26) u126 126),(R (R (R Z1521 u14 14) u22 22) u26 26),(R (R (R Z1521 u14 14) u22 22) u26 26)⟩,⟨(R u78 Z2378 78),(R Z6977 u92 92),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3372,Z7764,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4799 u26 26) u72 72) u87 87),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1832,(R Z5652 u126 126),Z1832,Z1832⟩,⟨(R u49 Z2596 49),(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3641⟩,⟨⟨(R u79 Z744 79),(R (R Z4976 u26 26) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2024 u104 104),Z5858,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2921 49),(R Z7369 u83 83),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4335 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1324,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1324,Z1324⟩,⟨Z2273,Z6587,Z2273,Z2273⟩,⟨Z3196,Z7693,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4550 u96 96) u126 126),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1619,(R Z5551 u26 26),Z1619,Z1619⟩,⟨(R Z2478 u40 40),Z7014,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3437,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u68 Z602 68),(R (R Z4817 u26 26) u72 72),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1897,(R Z5715 u96 96),Z1897,Z1897⟩,⟨Z2700,(R Z7243 u82 82),Z2700,Z2700⟩,Z3680⟩,⟨⟨(R u15 Z767 15),(R (R Z5009 u96 96) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2133 u106 106),Z6066,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u42 Z2979 42),Z7452,(R u42 Z2979 42),(R u42 Z2979 42)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4374 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1383,(R Z5495 u87 87),Z1383,Z1383⟩,⟨Z2295,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2295,Z2295⟩,⟨(R u127 Z3250 127),Z7722,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4640 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1735,(R Z5579 u26 26),Z1735,Z1735⟩,⟨(R u113 Z2525 113),(R Z7049 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3521,(R (R Z7825 u40 40) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4857 u72 72) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1931,(R (R Z5749 u96 96) u126 126),Z1931,Z1931⟩,⟨(R u113 Z2745 113),(R Z7268 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3741⟩,⟨⟨Z934,Z5034,Z934,Z934⟩,⟨(R u42 Z2150 42),Z6162,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u63 Z3031 63),Z7596,(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4004 u72 72)⟩⟩,⟨⟨⟨Z194,Z4422,Z194,Z194⟩,⟨Z1456,(R Z5511 u26 26),Z1456,Z1456⟩,⟨Z2344,(R (R Z6905 u82 82) u92 92),Z2344,Z2344⟩,⟨(R u63 Z3268 63),Z7746,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z488,(R (R Z4728 u120 120) u126 126),Z488,Z488⟩,⟨Z1791,(R (R Z5607 u96 96) u126 126),Z1791,Z1791⟩,⟨(R u49 Z2542 49),(R (R Z7138 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3591,(R Z7847 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u78 Z718 78),(R Z4958 u87 87),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1968,(R Z5783 u120 120),Z1968,Z1968⟩,⟨(R u63 Z2811 63),(R (R Z7332 u83 83) u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3774⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5426 u26 26) u87 87),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2214,Z6314,Z2214,Z2214⟩,⟨Z3085,(R Z7642 u92 92),Z3085,Z3085⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4320 u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1268,(R Z5448 u87 87),Z1268,Z1268⟩,⟨Z2251,Z6540,Z2251,Z2251⟩,⟨(R u127 Z3162 127),(R Z7676 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4504 u120 120),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u86 Z1531 86),(R (R Z5536 u26 26) u96 96),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6981 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3392,Z7768,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4803 u72 72) u87 87),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u68 Z1848 68),Z5663,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2632 113),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3647⟩,⟨⟨(R u79 Z748 79),Z4982,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2029,(R Z5865 u126 126),Z2029,Z2029⟩,⟨(R u113 Z2940 113),(R (R (R Z7379 u40 40) u83 83) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4353 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5467 u87 87),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2277,Z6622,Z2277,Z2277⟩,⟨Z3200,Z7700,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z320 15),(R Z4580 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1631 u24 24),(R (R Z5556 u26 26) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2501 u104 104),(R (R (R Z7019 u40 40) u104 104) u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3467,Z7804,Z3467,Z3467⟩⟩,⟨⟨(R Z614 u92 92),(R (R (R Z4823 u26 26) u72 72) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1905,(R Z5720 u96 96),Z1905,Z1905⟩,⟨(R u49 Z2707 49),(R Z7248 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3697⟩,⟨⟨(R u79 Z791 79),Z5017,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u42 Z2138 42),(R (R Z6076 u40 40) u104 104),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R (R Z3012 u106 106) u126 126),(R (R Z7468 u40 40) u104 104),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4378 u26 26) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5499 u87 87),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2316,(R (R Z6648 u40 40) u104 104),Z2316,Z2316⟩,⟨(R u127 Z3254 127),(R Z7727 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4684 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1760 u106 106),(R (R Z5583 u26 26) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2529 113),(R Z7063 u83 83),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3540,(R (R Z7829 u40 40) u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u78 Z704 78),(R Z4870 u72 72),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1941,Z5755,Z1941,Z1941⟩,⟨Z2764,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z2764,Z2764⟩,Z3756⟩,⟨⟨(R Z941 u20 20),(R Z5046 u126 126),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u42 Z2154 42),(R Z6204 u82 82),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3050 127),(R (R Z7613 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4014 u72 72)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4436,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1471,(R Z5516 u26 26),Z1471,Z1471⟩,⟨(R u42 Z2349 42),(R Z6912 u82 82),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3272 63),(R (R Z7750 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z499,(R Z4738 u72 72),Z499,Z499⟩,⟨Z1808,Z5615,Z1808,Z1808⟩,⟨(R u49 Z2546 49),(R (R Z7154 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3604⟩,⟨⟨(R u78 Z722 78),(R (R Z4963 u87 87) u120 120),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R Z1972 u104 104),(R (R Z5787 u120 120) u126 126),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2846 127),(R (R (R Z7346 u40 40) u83 83) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3810⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R (R (R Z5430 u26 26) u87 87) u126 126),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2230,(R Z6338 u116 116),Z2230,Z2230⟩,⟨Z3091,(R Z7647 u92 92),Z3091,Z3091⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4324 u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1277,(R Z5452 u87 87),Z1277,Z1277⟩,⟨(R u42 Z2255 42),(R (R Z6544 u40 40) u104 104),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3166 127),(R Z7684 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R Z4524 u96 96),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1553,(R (R Z5540 u26 26) u96 96),Z1553,Z1553⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6994 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3399,(R (R Z7778 u40 40) u104 104),Z3399,Z3399⟩⟩,⟨⟨Z581,(R (R Z4809 u72 72) u87 87),Z581,Z581⟩,⟨Z1871,Z5676,Z1871,Z1871⟩,⟨Z2655,(R (R Z7232 u82 82) u92 92),Z2655,Z2655⟩,Z3654⟩,⟨⟨(R u79 Z752 79),Z4989,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u42 Z2087 42),(R Z5907 u92 92),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u113 Z2953 113),(R Z7383 u83 83),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4360 u87 87) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1343,(R (R Z5472 u87 87) u126 126),Z1343,Z1343⟩,⟨Z2287,(R (R Z6634 u40 40) u104 104),Z2287,Z2287⟩,⟨(R u63 Z3232 63),Z7711,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4600,(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5562 u26 26),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2505 u104 104),Z7026,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3493,Z7813,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z634 15),(R Z4828 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1918,(R (R Z5724 u96 96) u126 126),Z1918,Z1918⟩,⟨(R u113 Z2727 113),(R Z7252 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3716⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5021,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u42 Z2142 42),Z6094,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R (R Z3016 u106 106) u126 126),(R (R Z7472 u40 40) u104 104),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4398 u26 26),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1413,(R (R Z5503 u87 87) u120 120),Z1413,Z1413⟩,⟨Z2326,(R (R Z6652 u40 40) u104 104),Z2326,Z2326⟩,⟨(R u127 Z3259 127),Z7733,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4700 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1765,(R Z5587 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2533 113),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3557,Z7833,Z3557,Z3557⟩⟩,⟨⟨(R u78 Z709 78),(R Z4899 u72 72),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R Z1945 u40 40),Z5759,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2777 u22 22),(R Z7279 u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3761⟩,⟨⟨(R Z1045 u22 22),(R Z5054 u120 120),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u42 Z2158 42),(R (R Z6222 u82 82) u116 116),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u127 Z3061 127),(R (R Z7617 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4034 u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4460 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1491,(R (R Z5520 u26 26) u126 126),Z1491,Z1491⟩,⟨(R u42 Z2354 42),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u126 126),Z7754,(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4742 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1813,(R Z5622 u120 120),Z1813,Z1813⟩,⟨(R u49 Z2550 49),Z7158,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3616⟩,⟨⟨(R u15 Z728 15),(R Z4967 u26 26),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1976 u104 104),Z5807,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2880 u40 40),(R Z7354 u83 83),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3823⟩,⟨⟨(R Z1151 u24 24),(R Z5434 u87 87),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2238,Z6414,Z2238,Z2238⟩,⟨Z3100,(R (R (R Z7660 u40 40) u92 92) u104 104),Z3100,Z3100⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4328 u87 87) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1286,(R (R Z5456 u87 87) u96 96),Z1286,Z1286⟩,⟨Z2259,Z6568,Z2259,Z2259⟩,⟨Z3188,Z7688,Z3188,Z3188⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),(R Z4540 u96 96),(R u86 (R u78 Z290 78) 86),(R u86 (R u78 Z290 78) 86)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5545 u26 26),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2454,(R (R Z7002 u40 40) u104 104),Z2454,Z2454⟩,⟨Z3432,(R Z7788 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R Z590 u4 4),(R (R Z4813 u26 26) u72 72),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1892,(R Z5708 u96 96),Z1892,Z1892⟩,⟨(R Z2670 u20 20),(R (R Z7237 u82 82) u92 92),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3665⟩,⟨⟨(R u15 Z763 15),(R Z5002 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2125,Z6050,Z2125,Z2125⟩,⟨Z2965,(R Z7391 u83 83),Z2965,Z2965⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4367 u87 87) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1356,(R Z5479 u87 87),Z1356,Z1356⟩,⟨(R Z2291 u106 106),(R (R Z6639 u40 40) u104 104),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u63 Z3241 63),(R (R (R Z7715 u40 40) u104 104) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z4616,(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5574 u26 26) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2514 49),(R Z7043 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3500,(R (R Z7821 u40 40) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R (R Z4849 u72 72) u96 96),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1923,(R Z5743 u96 96),Z1923,Z1923⟩,⟨(R u113 Z2738 113),(R Z7256 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3724⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5026 u120 120),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u42 Z2146 42),Z6132,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 Z3023 63),(R (R (R Z7571 u40 40) u92 92) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R (R Z3994 u26 26) u72 72)⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),(R (R Z4410 u26 26) u120 120),(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R (R Z5507 u87 87) u120 120) u126 126),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2330,(R Z6884 u82 82),Z2330,Z2330⟩,⟨Z3264,(R (R Z7741 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u42 Z463 42),Z4716,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1786,(R Z5599 u96 96),Z1786,Z1786⟩,⟨(R u113 Z2537 113),Z7131,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3581,Z7839,Z3581,Z3581⟩⟩,⟨⟨(R u78 Z714 78),(R Z4954 u87 87),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1957,Z5777,Z1957,Z1957⟩,⟨(R u86 Z2798 86),(R (R Z7290 u82 82) u116 116),(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3765⟩,⟨⟨(R u86 Z1058 86),(R (R (R Z5420 u26 26) u87 87) u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2191,(R (R (R Z6267 u40 40) u83 83) u104 104),Z2191,Z2191⟩,⟨Z3075,(R Z7638 u92 92),Z3075,Z3075⟩,(R (R Z4046 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4470 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1497,(R Z5527 u26 26),Z1497,Z1497⟩,⟨Z2362,(R Z6972 u92 92),Z2362,Z2362⟩,⟨Z3321,Z7759,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z539 79),(R Z4747 u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1818,(R Z5631 u126 126),Z1818,Z1818⟩,⟨(R u113 Z2575 113),Z7166,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3620⟩,⟨⟨(R u15 Z735 15),(R Z4971 u26 26),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2002 u40 40),(R Z5813 u126 126),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7360 u83 83),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3829⟩,⟨⟨(R Z1256 u26 26),(R Z5439 u87 87),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u42 Z2243 42),(R Z6451 u92 92),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7666 u92 92),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4317 u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1264,(R Z5444 u87 87),Z1264,Z1264⟩,⟨Z2248,(R (R Z6506 u40 40) u104 104),Z2248,Z2248⟩,⟨(R u63 Z3127 63),(R (R (R Z7671 u40 40) u92 92) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z247,Z4498,Z247,Z247⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5532 u26 26) u96 96),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u78 Z2383 78),(R Z6978 u92 92),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3375,Z7765,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4800 u72 72) u87 87),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1840 u4 4) u40 40),(R Z5654 u96 96),(R (R Z1840 u4 4) u40 40),(R (R Z1840 u4 4) u40 40)⟩,⟨(R u49 Z2597 49),(R Z7192 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3642⟩,⟨⟨(R u79 Z745 79),(R Z4977 u26 26),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2025 u104 104),(R Z5859 u126 126),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2926 49),(R (R (R Z7370 u40 40) u83 83) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4336 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1333,(R (R Z5462 u87 87) u96 96),Z1333,Z1333⟩,⟨Z2274,(R (R Z6602 u40 40) u104 104),Z2274,Z2274⟩,⟨Z3197,(R Z7694 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4552 u96 96) u126 126),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1628 u24 24),(R Z5553 u26 26),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2479 u40 40),(R (R Z7016 u40 40) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3460,(R (R Z7801 u40 40) u104 104),Z3460,Z3460⟩⟩,⟨⟨Z604,(R (R Z4820 u26 26) u72 72),Z604,Z604⟩,⟨Z1899,(R (R Z5716 u96 96) u126 126),Z1899,Z1899⟩,⟨(R u49 Z2701 49),(R Z7244 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3683⟩,⟨⟨(R u15 Z768 15),(R (R Z5011 u96 96) u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2134 u106 106),Z6070,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2987 u26 26),(R (R Z7454 u40 40) u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4375 u26 26),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5496 u87 87) u120 120),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2300,(R (R Z6645 u40 40) u104 104),Z2300,Z2300⟩,⟨(R u127 Z3251 127),Z7723,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4648 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1750,(R (R Z5580 u26 26) u126 126),Z1750,Z1750⟩,⟨(R u113 Z2526 113),(R Z7058 u83 83),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3522,(R (R Z7826 u40 40) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z660 79),(R Z4864 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1932,(R (R Z5750 u96 96) u120 120),Z1932,Z1932⟩,⟨Z2753,(R (R (R Z7272 u40 40) u82 82) u104 104),Z2753,Z2753⟩,Z3746⟩,⟨⟨Z935,(R Z5035 u126 126),Z935,Z935⟩,⟨(R u42 Z2151 42),Z6168,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u63 Z3037 63),(R (R Z7598 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4006 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4424,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1464,(R Z5512 u26 26),Z1464,Z1464⟩,⟨Z2345,(R Z6907 u82 82),Z2345,Z2345⟩,⟨(R u63 Z3269 63),Z7747,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u78 Z491 78),(R Z4732 u126 126),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1796,Z5608,Z1796,Z1796⟩,⟨(R u49 Z2543 49),(R (R Z7145 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3598,Z7848,Z3598,Z3598⟩⟩,⟨⟨(R u78 Z719 78),(R Z4960 u87 87),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1969,Z5784,Z1969,Z1969⟩,⟨(R u63 Z2814 63),(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3793⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5427 u26 26) u87 87),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2215,(R (R Z6322 u40 40) u104 104),Z2215,Z2215⟩,⟨Z3086,(R Z7644 u92 92),Z3086,Z3086⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4321 u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1271,(R Z5449 u87 87),Z1271,Z1271⟩,⟨Z2252,(R (R Z6541 u40 40) u104 104),Z2252,Z2252⟩,⟨(R u127 Z3163 127),(R Z7677 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4512 u126 126),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u78 Z1532 78),(R (R Z5537 u26 26) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6985 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3394,(R (R Z7769 u40 40) u104 104),Z3394,Z3394⟩⟩,⟨⟨Z562,(R (R Z4804 u72 72) u87 87),Z562,Z562⟩,⟨(R u68 Z1853 68),(R Z5669 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u113 Z2634 113),(R (R Z7227 u82 82) u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3649⟩,⟨⟨(R u79 Z749 79),Z4983,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2083,(R Z5871 u126 126),Z2083,Z2083⟩,⟨(R u113 Z2943 113),(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4355 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1339 u82 82),(R Z5468 u87 87),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2278,(R (R Z6630 u40 40) u104 104),Z2278,Z2278⟩,⟨Z3201,(R Z7702 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z341 79),Z4584,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1659,(R Z5557 u26 26),Z1659,Z1659⟩,⟨(R Z2502 u104 104),(R (R Z7020 u40 40) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3488,Z7807,Z3488,Z3488⟩⟩,⟨⟨Z618,(R (R Z4824 u26 26) u72 72),Z618,Z618⟩,⟨Z1906,(R Z5721 u96 96),Z1906,Z1906⟩,⟨(R u49 Z2713 49),(R Z7249 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3706⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5018 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u42 Z2139 42),Z6078,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R Z3013 u126 126),(R (R Z7469 u40 40) u104 104),(R Z3013 u126 126),(R Z3013 u126 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4379 u26 26) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1400,(R (R Z5500 u87 87) u120 120),Z1400,Z1400⟩,⟨Z2318,(R (R Z6649 u40 40) u104 104),Z2318,Z2318⟩,⟨(R u127 Z3256 127),Z7729,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4688,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1761,(R (R Z5584 u26 26) u120 120),Z1761,Z1761⟩,⟨(R u113 Z2530 113),(R Z7067 u83 83),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3542,(R (R (R Z7830 u40 40) u104 104) u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u78 Z706 78),(R (R Z4873 u72 72) u120 120),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1942,Z5756,Z1942,Z1942⟩,⟨Z2767,(R (R (R Z7276 u40 40) u82 82) u104 104),Z2767,Z2767⟩,Z3758⟩,⟨⟨Z943,Z5047,Z943,Z943⟩,⟨(R u42 Z2155 42),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3051 127),(R (R Z7614 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4020 u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4448,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1473,(R Z5517 u26 26),Z1473,Z1473⟩,⟨Z2350,(R Z6913 u82 82),Z2350,Z2350⟩,⟨(R u63 Z3273 63),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u78 Z502 78),(R Z4739 u72 72),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1809,(R Z5616 u126 126),Z1809,Z1809⟩,⟨(R u49 Z2547 49),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3613⟩,⟨⟨(R u78 Z723 78),(R Z4964 u87 87),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R Z1973 u104 104),(R Z5788 u126 126),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2849 127),(R Z7348 u83 83),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3813⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),(R Z5431 u87 87),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2235,(R Z6403 u92 92),Z2235,Z2235⟩,⟨Z3092,(R Z7650 u92 92),Z3092,Z3092⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4325 u87 87) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1282,(R (R Z5453 u87 87) u126 126),Z1282,Z1282⟩,⟨(R u42 Z2256 42),Z6548,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3182,(R (R Z7685 u92 92) u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u86 (R u78 Z281 78) 86),(R Z4532 u96 96),(R u86 (R u78 Z281 78) 86),(R u86 (R u78 Z281 78) 86)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5541 u26 26) u96 96) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6996,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3417,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R Z586 u4 4),(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1873,(R Z5677 u120 120),Z1873,Z1873⟩,⟨Z2658,(R (R Z7233 u82 82) u92 92),Z2658,Z2658⟩,Z3656⟩,⟨⟨(R u79 Z754 79),(R Z4990 u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2109,Z5915,Z2109,Z2109⟩,⟨(R u113 Z2955 113),(R Z7387 u83 83),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4364 u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1349,(R Z5475 u87 87),Z1349,Z1349⟩,⟨Z2288,(R (R Z6635 u40 40) u104 104),Z2288,Z2288⟩,⟨(R u63 Z3234 63),(R (R Z7712 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z4604,(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5563 u26 26) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2509 49),Z7029,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3495,(R (R Z7818 u40 40) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z4829 u72 72),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1919,(R Z5730 u96 96),Z1919,Z1919⟩,⟨(R u113 Z2731 113),(R Z7253 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3718⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5023,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u42 Z2143 42),Z6096,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R (R Z3017 u106 106) u126 126),(R (R Z7473 u40 40) u104 104),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩,(R Z3974 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4400 u26 26),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5504 u87 87),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2327,Z6672,Z2327,Z2327⟩,⟨(R u127 Z3260 127),(R (R Z7734 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4704,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1770,Z5594,Z1770,Z1770⟩,⟨(R u113 Z2534 113),(R Z7112 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3559,Z7835,Z3559,Z3559⟩⟩,⟨⟨(R u78 Z710 78),(R (R Z4903 u72 72) u126 126),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R Z1950 u40 40),(R Z5760 u126 126),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2778 u22 22),(R Z7282 u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3762⟩,⟨⟨(R Z1046 u22 22),(R Z5056 u126 126),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2159 42),(R Z6251 u83 83),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u127 Z3062 127),Z7629,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4464,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1494,(R (R Z5521 u26 26) u96 96),Z1494,Z1494⟩,⟨Z2356,(R Z6930 u83 83),Z2356,Z2356⟩,⟨Z3317,Z7755,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z519 15),(R Z4743 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1814,Z5623,Z1814,Z1814⟩,⟨(R u49 Z2551 49),Z7162,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3617⟩,⟨⟨(R u15 Z731 15),(R (R Z4968 u26 26) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1977,Z5809,Z1977,Z1977⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7355 u40 40) u83 83) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3826⟩,⟨⟨(R Z1153 u24 24),(R Z5435 u87 87),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2240,(R (R Z6422 u40 40) u104 104),Z2240,Z2240⟩,⟨Z3109,(R Z7662 u92 92),Z3109,Z3109⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4332 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1287,(R (R Z5458 u87 87) u96 96),Z1287,Z1287⟩,⟨Z2260,(R (R Z6574 u40 40) u104 104),Z2260,Z2260⟩,⟨Z3190,(R (R Z7690 u40 40) u104 104),Z3190,Z3190⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4542 u96 96) u120 120),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5547 u26 26),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2475 u40 40),(R (R Z7009 u40 40) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3433,(R (R Z7797 u40 40) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u68 Z593 68),(R (R Z4814 u26 26) u72 72),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1893,(R Z5712 u96 96),Z1893,Z1893⟩,⟨(R Z2671 u20 20),(R Z7238 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3670⟩,⟨⟨(R u15 Z764 15),(R Z5003 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2128,(R Z6054 u92 92),Z2128,Z2128⟩,⟨(R u42 Z2968 42),(R (R (R Z7427 u40 40) u92 92) u104 104),(R u42 Z2968 42),(R u42 Z2968 42)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4368 u87 87) u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1361,(R (R Z5480 u87 87) u126 126),Z1361,Z1361⟩,⟨(R Z2292 u106 106),(R (R Z6640 u40 40) u104 104),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u63 Z3247 63),(R (R Z7716 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z406,(R Z4620 u126 126),Z406,Z406⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5576 u26 26) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2515 49),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3501,(R (R Z7822 u40 40) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4850 u72 72) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1924,(R (R Z5746 u96 96) u126 126),Z1924,Z1924⟩,⟨(R u113 Z2739 113),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3733⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5027,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u42 Z2147 42),(R (R Z6142 u40 40) u104 104),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u63 Z3024 63),Z7584,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z3996 u26 26) u72 72)⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),(R (R Z4412 u26 26) u120 120),(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1447,(R (R Z5508 u87 87) u126 126),Z1447,Z1447⟩,⟨Z2338,Z6891,Z2338,Z2338⟩,⟨(R u63 Z3265 63),Z7743,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u42 Z474 42),(R Z4720 u126 126),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1787,(R Z5600 u96 96),Z1787,Z1787⟩,⟨(R u113 Z2538 113),Z7132,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3582,Z7842,Z3582,Z3582⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z4955 u87 87) u96 96),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1958,(R Z5778 u126 126),Z1958,Z1958⟩,⟨(R (R Z2800 u120 120) u126 126),(R (R Z7291 u82 82) u116 116),(R (R Z2800 u120 120) u126 126),(R (R Z2800 u120 120) u126 126)⟩,Z3767⟩,⟨⟨(R u86 Z1059 86),(R (R Z5421 u26 26) u87 87),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2203,Z6298,Z2203,Z2203⟩,⟨Z3079,(R Z7639 u92 92),Z3079,Z3079⟩,(R (R Z4048 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4476,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1499,(R Z5528 u26 26),Z1499,Z1499⟩,⟨(R u42 Z2365 42),(R Z6974 u92 92),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3324,(R Z7760 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4748 u72 72) u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1820,Z5648,Z1820,Z1820⟩,⟨(R (R Z2593 u82 82) u116 116),Z7169,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3632⟩,⟨⟨(R u15 Z741 15),(R Z4973 u26 26),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2015,(R Z5814 u120 120),Z2015,Z2015⟩,⟨Z2912,(R Z7361 u83 83),Z2912,Z2912⟩,Z3830⟩,⟨⟨(R Z1257 u26 26),(R (R Z5440 u87 87) u120 120),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u42 Z2244 42),(R (R (R Z6465 u40 40) u92 92) u104 104),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R (R Z3122 u92 92) u116 116),(R (R (R Z7667 u40 40) u92 92) u104 104),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩,(R Z4118 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4318 u87 87),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1265,(R Z5445 u87 87),Z1265,Z1265⟩,⟨Z2249,(R (R Z6507 u40 40) u104 104),Z2249,Z2249⟩,⟨(R u63 Z3128 63),(R (R (R Z7672 u40 40) u92 92) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z251,Z4500,Z251,Z251⟩,⟨(R (R (R Z1525 u14 14) u22 22) u26 26),(R (R Z5533 u26 26) u96 96),(R (R (R Z1525 u14 14) u22 22) u26 26),(R (R (R Z1525 u14 14) u22 22) u26 26)⟩,⟨(R u78 Z2389 78),(R (R Z6979 u92 92) u116 116),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3378,(R Z7766 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4801 u72 72) u87 87),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1844 u4 4) u40 40),(R Z5658 u96 96),(R (R Z1844 u4 4) u40 40),(R (R Z1844 u4 4) u40 40)⟩,⟨(R u49 Z2598 49),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3644⟩,⟨⟨(R u79 Z746 79),(R (R Z4978 u26 26) u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2027 u104 104),(R (R Z5861 u120 120) u126 126),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2929 49),(R Z7375 u83 83),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4340 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R (R Z5463 u87 87) u96 96) u126 126),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2275,(R (R Z6603 u40 40) u104 104),Z2275,Z2275⟩,⟨Z3198,Z7696,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z308 15),Z4568,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1629,(R Z5554 u26 26),Z1629,Z1629⟩,⟨Z2492,(R (R Z7017 u40 40) u104 104),Z2492,Z2492⟩,⟨Z3464,(R (R Z7802 u40 40) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u68 Z606 68),(R (R Z4821 u26 26) u72 72),(R u68 Z606 68),(R u68 Z606 68)⟩,⟨Z1900,(R Z5717 u96 96),Z1900,Z1900⟩,⟨(R u49 Z2705 49),(R (R Z7245 u82 82) u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3684⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z5012,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z2135,(R (R Z6074 u40 40) u104 104),Z2135,Z2135⟩,⟨Z2995,(R (R Z7461 u40 40) u104 104),Z2995,Z2995⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4376 u26 26),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5497 u87 87),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2312,(R (R Z6646 u40 40) u104 104),Z2312,Z2312⟩,⟨(R u127 Z3252 127),(R Z7724 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4676,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1751,(R (R Z5581 u26 26) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2527 113),(R (R (R Z7061 u40 40) u83 83) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3536,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u78 Z702 78),(R Z4866 u72 72),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1933,(R (R (R Z5751 u96 96) u120 120) u126 126),Z1933,Z1933⟩,⟨Z2755,(R (R (R Z7273 u40 40) u82 82) u104 104),Z2755,Z2755⟩,Z3747⟩,⟨⟨(R Z939 u20 20),Z5043,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u42 Z2152 42),(R Z6194 u82 82),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3045 127),(R (R Z7605 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4008 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4428 u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1465,(R Z5513 u26 26),Z1465,Z1465⟩,⟨Z2347,(R Z6909 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3270 63),(R (R Z7748 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4736 u72 72) u87 87),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1797,Z5613,Z1797,Z1797⟩,⟨(R u49 Z2544 49),(R (R Z7152 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3601,Z7851,Z3601,Z3601⟩⟩,⟨⟨(R u78 Z720 78),(R Z4961 u87 87),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1970,(R Z5785 u126 126),Z1970,Z1970⟩,⟨(R u63 Z2815 63),(R (R Z7342 u83 83) u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3794⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R (R (R Z5428 u26 26) u87 87) u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2217,(R (R Z6323 u40 40) u104 104),Z2217,Z2217⟩,⟨Z3087,(R (R (R Z7645 u40 40) u92 92) u104 104),Z3087,Z3087⟩,(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4322 u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1273,(R Z5450 u87 87),Z1273,Z1273⟩,⟨(R u42 Z2253 42),(R (R Z6542 u40 40) u104 104),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u127 Z3164 127),(R Z7681 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R Z4518 u96 96),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R Z5538 u26 26) u96 96),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6987,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3395,(R (R Z7776 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨Z565,(R (R Z4807 u72 72) u87 87),Z565,Z565⟩,⟨(R u68 Z1859 68),Z5670,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R Z7228 u82 82) u92 92),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3651⟩,⟨⟨(R u79 Z750 79),Z4987,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u42 Z2084 42),(R (R Z5872 u120 120) u126 126),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u113 Z2946 113),(R (R (R Z7381 u40 40) u83 83) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3861⟩⟩,⟨⟨⟨Z35,(R Z4356 u87 87),Z35,Z35⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5469 u87 87),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2285,(R (R Z6631 u40 40) u104 104),Z2285,Z2285⟩,⟨Z3202,(R (R Z7705 u40 40) u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z344 79),(R Z4587 u126 126),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5558 u26 26) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2503,(R (R Z7021 u40 40) u104 104),Z2503,Z2503⟩,⟨Z3489,Z7810,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4825 u26 26) u72 72) u126 126),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1912,(R (R Z5722 u96 96) u120 120),Z1912,Z1912⟩,⟨(R u49 Z2718 49),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3708⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5019,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u42 Z2140 42),Z6082,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R (R Z3014 u106 106) u126 126),(R (R Z7470 u40 40) u104 104),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4388 u26 26),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1401,(R Z5501 u87 87),Z1401,Z1401⟩,⟨Z2319,(R (R Z6650 u40 40) u104 104),Z2319,Z2319⟩,⟨(R u127 Z3257 127),(R Z7730 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4692 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1762 u106 106),(R (R (R Z5585 u26 26) u120 120) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2531 113),(R (R Z7075 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3553,(R (R (R Z7831 u40 40) u104 104) u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u78 Z707 78),(R Z4874 u72 72),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1943,Z5757,Z1943,Z1943⟩,⟨(R Z2775 u22 22),(R (R (R Z7277 u40 40) u82 82) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3759⟩,⟨⟨Z1023,Z5052,Z1023,Z1023⟩,⟨(R u42 Z2156 42),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3056 127),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4452,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1479,(R (R Z5518 u26 26) u120 120),Z1479,Z1479⟩,⟨Z2351,(R Z6922 u83 83),Z2351,Z2351⟩,⟨(R u63 Z3274 63),(R (R Z7752 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4740 u72 72) u96 96),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1810,Z5619,Z1810,Z1810⟩,⟨(R u49 Z2548 49),(R (R Z7156 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3614⟩,⟨⟨(R u15 Z726 15),(R (R Z4965 u87 87) u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1974 u104 104),Z5803,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z7349 u83 83),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3814⟩,⟨⟨Z1141,(R (R Z5432 u87 87) u96 96),Z1141,Z1141⟩,⟨Z2236,Z6407,Z2236,Z2236⟩,⟨Z3094,(R Z7651 u92 92),Z3094,Z3094⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4326 u87 87) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1283,(R (R Z5454 u87 87) u96 96),Z1283,Z1283⟩,⟨(R u42 Z2257 42),(R Z6558 u116 116),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3184,(R (R Z7686 u92 92) u116 116),Z3184,Z3184⟩⟩,⟨⟨(R u78 Z282 78),(R Z4536 u96 96),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5542 u26 26),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6997,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3418,(R (R Z7780 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R Z587 u4 4),(R (R Z4811 u72 72) u87 87),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨Z1885,Z5678,Z1885,Z1885⟩,⟨Z2664,(R (R (R Z7235 u82 82) u92 92) u116 116),Z2664,Z2664⟩,Z3660⟩,⟨⟨(R u79 Z757 79),Z4993,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2121,Z6030,Z2121,Z2121⟩,⟨(R u113 Z2956 113),(R (R Z7389 u83 83) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4365 u87 87) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1350,(R Z5477 u87 87),Z1350,Z1350⟩,⟨(R Z2289 u106 106),(R (R Z6636 u40 40) u104 104),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3237 63),(R (R Z7713 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4608,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5565 u26 26) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2510 49),Z7030,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3496,(R (R Z7819 u40 40) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z4830 u72 72),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1920,(R (R Z5731 u96 96) u126 126),Z1920,Z1920⟩,⟨(R u113 Z2732 113),(R (R Z7254 u82 82) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5024,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2144 42),Z6098,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3018,Z7485,Z3018,Z3018⟩,(R Z3976 u72 72)⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),(R Z4404 u26 26),(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5505 u87 87) u126 126),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2328,(R Z6690 u116 116),Z2328,Z2328⟩,⟨(R u127 Z3261 127),Z7735,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z455,(R Z4708 u126 126),Z455,Z455⟩,⟨Z1774,Z5596,Z1774,Z1774⟩,⟨(R u113 Z2535 113),(R (R Z7121 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3561,Z7836,Z3561,Z3561⟩⟩,⟨⟨(R u78 Z712 78),(R (R Z4952 u26 26) u87 87),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1955,Z5775,Z1955,Z1955⟩,⟨(R Z2779 u22 22),(R Z7285 u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3763⟩,⟨⟨(R Z1048 u22 22),(R (R Z5418 u26 26) u87 87),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2162 42),(R (R (R Z6265 u40 40) u83 83) u104 104),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u127 Z3063 127),(R Z7633 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4040 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4466 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1495,(R Z5522 u26 26),Z1495,Z1495⟩,⟨(R u42 Z2359 42),(R (R Z6964 u40 40) u104 104),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3318,Z7757,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z525 15),(R Z4745 u72 72),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1815,(R Z5624 u126 126),Z1815,Z1815⟩,⟨(R u113 Z2572 113),(R Z7164 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3618⟩,⟨⟨(R u15 Z732 15),(R Z4969 u26 26),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1989,(R Z5810 u126 126),Z1989,Z1989⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7356 u83 83),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3827⟩,⟨⟨(R Z1154 u24 24),(R Z5437 u87 87),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2241,(R (R Z6423 u40 40) u104 104),Z2241,Z2241⟩,⟨(R Z3118 u116 116),(R Z7663 u92 92),(R Z3118 u116 116),(R Z3118 u116 116)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4333 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1320,(R (R Z5459 u87 87) u96 96),Z1320,Z1320⟩,⟨Z2261,(R (R Z6575 u40 40) u104 104),Z2261,Z2261⟩,⟨Z3194,Z7691,Z3194,Z3194⟩⟩,⟨⟨(R u86 (R u78 Z293 78) 86),(R (R Z4544 u96 96) u120 120),(R u86 (R u78 Z293 78) 86),(R u86 (R u78 Z293 78) 86)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5548 u26 26) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2476 u40 40),Z7011,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3434,(R (R Z7798 u40 40) u104 104),Z3434,Z3434⟩⟩,⟨⟨Z595,(R (R (R Z4815 u26 26) u72 72) u96 96),Z595,Z595⟩,⟨Z1894,(R Z5713 u96 96),Z1894,Z1894⟩,⟨(R Z2672 u20 20),(R Z7239 u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3672⟩,⟨⟨(R u15 Z765 15),(R Z5004 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2130 u106 106),Z6062,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u42 Z2971 42),Z7444,(R u42 Z2971 42),(R u42 Z2971 42)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4370 u26 26),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1364,(R Z5486 u87 87),Z1364,Z1364⟩,⟨Z2293,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2293,Z2293⟩,⟨(R u127 Z3248 127),(R (R Z7717 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4632,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1712,(R Z5577 u26 26),Z1712,Z1712⟩,⟨(R u49 Z2518 49),(R Z7047 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3505,(R (R Z7823 u40 40) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4851 u72 72) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1929,(R (R Z5747 u96 96) u120 120),Z1929,Z1929⟩,⟨(R u113 Z2743 113),(R Z7259 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3735⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5028 u126 126),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u42 Z2148 42),(R (R Z6143 u40 40) u104 104),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u63 Z3025 63),(R Z7585 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4000 u72 72)⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),(R (R Z4418 u26 26) u126 126),(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1452,(R Z5509 u26 26),Z1452,Z1452⟩,⟨Z2342,(R (R Z6894 u40 40) u104 104),Z2342,Z2342⟩,⟨(R u63 Z3266 63),Z7744,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4724 u120 120),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1788,(R Z5604 u96 96),Z1788,Z1788⟩,⟨(R u113 Z2540 113),(R Z7134 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3585,Z7845,Z3585,Z3585⟩⟩,⟨⟨(R u78 Z716 78),(R Z4956 u87 87),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1959,(R Z5780 u120 120),Z1959,Z1959⟩,⟨Z2806,(R Z7292 u82 82),Z2806,Z2806⟩,Z3769⟩,⟨⟨(R Z1075 u87 87),(R (R Z5422 u26 26) u87 87),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2211,(R Z6302 u92 92),Z2211,Z2211⟩,⟨Z3080,(R (R Z7640 u92 92) u116 116),Z3080,Z3080⟩,(R Z4062 u87 87)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4480,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1500,(R (R Z5529 u26 26) u120 120),Z1500,Z1500⟩,⟨(R Z2372 u14 14),(R (R (R Z6975 u40 40) u92 92) u104 104),(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨Z3325,Z7761,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z544 79),(R Z4749 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1821,(R Z5649 u126 126),Z1821,Z1821⟩,⟨Z2594,(R (R (R Z7176 u82 82) u83 83) u92 92),Z2594,Z2594⟩,Z3633⟩,⟨⟨(R u79 Z742 79),(R Z4974 u26 26),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2016,(R (R Z5815 u120 120) u126 126),Z2016,Z2016⟩,⟨(R u49 Z2914 49),(R (R (R Z7363 u40 40) u83 83) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3831⟩,⟨⟨(R Z1259 u26 26),(R Z5441 u87 87),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u42 Z2245 42),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R (R Z7668 u40 40) u92 92) u104 104),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩,(R Z4120 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4319 u87 87),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1267,(R Z5446 u87 87),Z1267,Z1267⟩,⟨Z2250,(R Z6522 u116 116),Z2250,Z2250⟩,⟨(R u63 Z3140 63),(R Z7673 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z260,(R Z4502 u120 120),Z260,Z260⟩,⟨(R (R (R Z1526 u14 14) u22 22) u26 26),(R (R Z5534 u26 26) u96 96),(R (R (R Z1526 u14 14) u22 22) u26 26),(R (R (R Z1526 u14 14) u22 22) u26 26)⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z6980 u92 92),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3380,(R Z7767 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1846,(R Z5659 u96 96),Z1846,Z1846⟩,⟨(R u49 Z2610 49),(R Z7216 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3645⟩,⟨⟨(R u79 Z747 79),Z4981,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2028 u104 104),(R Z5862 u126 126),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2932 49),(R (R (R Z7378 u40 40) u83 83) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4348 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5464 u87 87),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2276,(R (R Z6604 u40 40) u104 104),Z2276,Z2276⟩,⟨Z3199,(R (R Z7698 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z309 15),Z4576,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1630 u24 24),(R Z5555 u26 26),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2493,(R (R Z7018 u40 40) u104 104),Z2493,Z2493⟩,⟨Z3465,Z7803,Z3465,Z3465⟩⟩,⟨⟨(R u68 Z609 68),(R (R Z4822 u26 26) u72 72),(R u68 Z609 68),(R u68 Z609 68)⟩,⟨Z1901,(R Z5719 u96 96),Z1901,Z1901⟩,⟨(R u49 Z2706 49),(R Z7246 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3686⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z5015,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u42 Z2137 42),(R (R Z6075 u40 40) u104 104),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3006,Z7464,Z3006,Z3006⟩,Z3881⟩⟩,⟨⟨⟨Z88,(R (R Z4377 u26 26) u96 96),Z88,Z88⟩,⟨(R Z1390 u92 92),(R (R Z5498 u87 87) u126 126),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2313,(R (R Z6647 u40 40) u104 104),Z2313,Z2313⟩,⟨(R u127 Z3253 127),Z7726,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4680,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1759 u106 106),(R Z5582 u26 26),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2528 113),(R Z7062 u83 83),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3538,(R (R Z7828 u40 40) u104 104),Z3538,Z3538⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4867 u72 72) u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1934,(R (R Z5752 u96 96) u126 126),Z1934,Z1934⟩,⟨Z2756,(R (R (R Z7274 u40 40) u82 82) u104 104),Z2756,Z2756⟩,Z3749⟩,⟨⟨(R Z940 u20 20),Z5045,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u42 Z2153 42),(R Z6196 u82 82),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3049 127),(R (R Z7612 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4012 u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4432,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1470,(R Z5515 u26 26),Z1470,Z1470⟩,⟨Z2348,(R (R (R Z6910 u40 40) u82 82) u104 104),Z2348,Z2348⟩,⟨(R u63 Z3271 63),(R (R Z7749 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u78 Z497 78),(R (R Z4737 u26 26) u72 72),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1799,(R Z5614 u120 120),Z1799,Z1799⟩,⟨(R u49 Z2545 49),(R (R Z7153 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3602,(R Z7852 u116 116),Z3602,Z3602⟩⟩,⟨⟨(R u78 Z721 78),(R Z4962 u87 87),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R Z1971 u104 104),(R Z5786 u120 120),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2826 63),(R Z7344 u83 83),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3800⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),(R (R Z5429 u26 26) u87 87),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2219,(R (R Z6324 u40 40) u104 104),Z2219,Z2219⟩,⟨Z3088,(R Z7646 u92 92),Z3088,Z3088⟩,(R Z4080 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4323 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1274,(R (R Z5451 u87 87) u120 120),Z1274,Z1274⟩,⟨(R u42 Z2254 42),(R (R Z6543 u40 40) u104 104),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3165 127),(R Z7683 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4520 u96 96),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R (R (R Z5539 u26 26) u96 96) u120 120),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6993,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3397,(R (R Z7777 u40 40) u104 104),Z3397,Z3397⟩⟩,⟨⟨Z568,(R (R Z4808 u72 72) u87 87),Z568,Z568⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5671 u126 126),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2652,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),Z2652,Z2652⟩,Z3653⟩,⟨⟨(R u79 Z751 79),(R Z4988 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u42 Z2086 42),Z5883,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u113 Z2947 113),(R (R (R Z7382 u40 40) u83 83) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4358 u87 87) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1341,(R Z5471 u87 87),Z1341,Z1341⟩,⟨Z2286,(R (R Z6632 u40 40) u104 104),Z2286,Z2286⟩,⟨Z3203,Z7707,Z3203,Z3203⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4592,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5560 u26 26),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2504 u104 104),Z7022,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3491,Z7811,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4827 u72 72) u96 96),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1913,(R Z5723 u96 96),Z1913,Z1913⟩,⟨(R u49 Z2719 49),(R Z7251 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3710⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5020 u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u42 Z2141 42),Z6086,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R Z3015 u106 106),(R (R (R Z7471 u40 40) u104 104) u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4392 u26 26),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1404,(R (R Z5502 u87 87) u126 126),Z1404,Z1404⟩,⟨Z2321,(R (R Z6651 u40 40) u104 104),Z2321,Z2321⟩,⟨(R u127 Z3258 127),(R Z7731 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4696,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1763 u106 106),(R (R Z5586 u26 26) u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2532 113),(R Z7108 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3555,(R (R Z7832 u40 40) u104 104),Z3555,Z3555⟩⟩,⟨⟨(R u78 Z708 78),(R (R Z4893 u72 72) u126 126),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1944,(R Z5758 u120 120),Z1944,Z1944⟩,⟨(R Z2776 u22 22),(R Z7278 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3760⟩,⟨⟨Z1037,(R Z5053 u126 126),Z1037,Z1037⟩,⟨(R u42 Z2157 42),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u127 Z3057 127),(R (R Z7616 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4456,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1490,(R Z5519 u26 26),Z1490,Z1490⟩,⟨(R u42 Z2353 42),(R Z6924 u83 83),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3296 127),(R (R Z7753 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z512,(R Z4741 u72 72),Z512,Z512⟩,⟨Z1812,Z5621,Z1812,Z1812⟩,⟨(R u49 Z2549 49),(R (R Z7157 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3615⟩,⟨⟨(R u15 Z727 15),(R Z4966 u26 26),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1975,Z5805,Z1975,Z1975⟩,⟨Z2860,(R (R Z7350 u83 83) u116 116),Z2860,Z2860⟩,Z3817⟩,⟨⟨Z1142,(R Z5433 u87 87),Z1142,Z1142⟩,⟨Z2237,Z6410,Z2237,Z2237⟩,⟨Z3096,(R (R (R Z7653 u40 40) u92 92) u104 104),Z3096,Z3096⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4327 u87 87) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1285,(R (R Z5455 u87 87) u96 96),Z1285,Z1285⟩,⟨(R u42 Z2258 42),Z6564,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3186,(R Z7687 u92 92),Z3186,Z3186⟩⟩,⟨⟨(R u86 Z283 86),(R Z4538 u96 96),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5543 u26 26),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6999,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3420,(R (R Z7781 u40 40) u104 104),Z3420,Z3420⟩⟩,⟨⟨Z588,(R (R (R Z4812 u72 72) u87 87) u126 126),Z588,Z588⟩,⟨Z1886,(R (R Z5706 u120 120) u126 126),Z1886,Z1886⟩,⟨(R Z2669 u20 20),(R (R Z7236 u82 82) u92 92),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3661⟩,⟨⟨Z758,Z4998,Z758,Z758⟩,⟨Z2122,Z6042,Z2122,Z2122⟩,⟨(R u113 Z2958 113),(R Z7390 u83 83),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4366 u87 87) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1355,(R (R Z5478 u87 87) u120 120),Z1355,Z1355⟩,⟨(R Z2290 u106 106),(R (R Z6638 u40 40) u104 104),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u63 Z3238 63),(R (R Z7714 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),(R Z4612 u120 120),(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5573 u26 26),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2511 49),Z7032,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3498,(R (R (R Z7820 u40 40) u104 104) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4836 u72 72),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1922,(R Z5739 u96 96),Z1922,Z1922⟩,⟨(R u113 Z2733 113),(R Z7255 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3722⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z5025,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u42 Z2145 42),Z6130,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3019 63),(R Z7567 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R (R Z3992 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R Z4408 u26 26),(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5506 u87 87) u120 120),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2329,Z6694,Z2329,Z2329⟩,⟨(R u127 Z3263 127),Z7736,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z459,(R Z4712 u120 120),Z459,Z459⟩,⟨Z1782,(R Z5598 u96 96),Z1782,Z1782⟩,⟨(R u113 Z2536 113),(R (R Z7130 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3575,Z7838,Z3575,Z3575⟩⟩,⟨⟨(R u78 Z713 78),(R Z4953 u87 87),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1956,(R Z5776 u120 120),Z1956,Z1956⟩,⟨(R u86 Z2789 86),(R Z7286 u82 82),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3764⟩,⟨⟨(R u86 Z1057 86),(R (R Z5419 u26 26) u87 87),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2189,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2189,Z2189⟩,⟨Z3071,(R (R (R Z7636 u40 40) u92 92) u104 104),Z3071,Z3071⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4468 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1496,(R Z5523 u26 26),Z1496,Z1496⟩,⟨(R u42 Z2360 42),(R Z6971 u92 92),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3320,Z7758,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z531 15),(R Z4746 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1817,Z5630,Z1817,Z1817⟩,⟨(R u113 Z2573 113),Z7165,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3619⟩,⟨⟨(R u15 Z733 15),(R Z4970 u26 26),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z2001 u40 40),Z5812,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7357 u83 83),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3828⟩,⟨⟨Z1235,(R Z5438 u87 87),Z1235,Z1235⟩,⟨Z2242,(R Z6438 u116 116),Z2242,Z2242⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7665 u92 92),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,(R Z4112 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4334 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1321,(R (R Z5460 u87 87) u96 96),Z1321,Z1321⟩,⟨Z2262,(R (R Z6576 u40 40) u104 104),Z2262,Z2262⟩,⟨Z3195,Z7692,Z3195,Z3195⟩⟩,⟨⟨Z300,(R Z4548 u96 96),Z300,Z300⟩,⟨Z1618,(R (R Z5550 u26 26) u126 126),Z1618,Z1618⟩,⟨Z2477,Z7012,Z2477,Z2477⟩,⟨Z3436,(R (R Z7799 u40 40) u104 104),Z3436,Z3436⟩⟩,⟨⟨(R u68 Z600 68),(R (R Z4816 u26 26) u72 72),(R u68 Z600 68),(R u68 Z600 68)⟩,⟨Z1896,(R (R Z5714 u96 96) u120 120),Z1896,Z1896⟩,⟨(R Z2673 u20 20),(R (R (R Z7241 u40 40) u82 82) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3677⟩,⟨⟨(R u15 Z766 15),(R Z5008 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2131 u106 106),Z6064,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u42 Z2977 42),(R (R Z7446 u40 40) u104 104),(R u42 Z2977 42),(R u42 Z2977 42)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4372 u26 26),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1366,(R Z5494 u87 87),Z1366,Z1366⟩,⟨(R Z2294 u106 106),(R (R (R Z6643 u40 40) u104 104) u116 116),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u127 Z3249 127),Z7719,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4636,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u42 Z1723 42),(R (R Z5578 u26 26) u120 120),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2524 49),(R Z7048 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3517,(R (R (R Z7824 u40 40) u104 104) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4855 u72 72) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1930,(R Z5748 u96 96),Z1930,Z1930⟩,⟨(R u113 Z2744 113),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3739⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5032,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u42 Z2149 42),(R (R Z6144 u40 40) u104 104),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u63 Z3030 63),(R (R Z7590 u40 40) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),(R (R Z4420 u26 26) u126 126),(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1455,(R (R Z5510 u26 26) u96 96),Z1455,Z1455⟩,⟨Z2343,Z6896,Z2343,Z2343⟩,⟨(R u63 Z3267 63),(R Z7745 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4726 u120 120) u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1789,(R (R Z5605 u96 96) u120 120),Z1789,Z1789⟩,⟨Z2541,Z7136,Z2541,Z2541⟩,⟨Z3589,(R Z7846 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u78 Z717 78),(R Z4957 u87 87),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1967,(R Z5782 u126 126),Z1967,Z1967⟩,⟨(R u63 Z2808 63),(R (R (R Z7325 u40 40) u83 83) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3773⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R (R Z5423 u26 26) u87 87),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2212,Z6310,Z2212,Z2212⟩,⟨Z3084,(R Z7641 u92 92),Z3084,Z3084⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4484,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1504,(R Z5530 u26 26),Z1504,Z1504⟩,⟨Z2376,(R Z6976 u92 92),Z2376,Z2376⟩,⟨Z3326,Z7762,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4750 u72 72) u126 126),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1826,(R Z5650 u120 120),Z1826,Z1826⟩,⟨(R u49 Z2595 49),(R (R Z7177 u82 82) u83 83),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3639⟩,⟨⟨(R u79 Z743 79),(R Z4975 u26 26),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2019,(R Z5856 u126 126),Z2019,Z2019⟩,⟨(R u49 Z2920 49),(R Z7365 u83 83),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3832⟩,⟨⟨(R Z1260 u26 26),(R (R Z5442 u87 87) u126 126),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u42 Z2246 42),(R (R Z6482 u92 92) u116 116),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3124,(R (R (R Z7669 u40 40) u92 92) u104 104),Z3124,Z3124⟩,(R (R Z4314 u26 26) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28348 ok28348)
