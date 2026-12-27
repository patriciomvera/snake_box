import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s11521 : Store4 := (node (node (node (node (node (lf 90117) (lf 48933972369429) (lf 3178861) (lf 111057050353672)) (node (lf 14161240211) (lf 15101313244) (lf 123158724673552) (lf 990900776048754758)) (node (lf 11437512784544503578646) (lf 16175194343) (lf 8053686312) (lf 81371108376584)) (node (lf 7315497035) (lf 137455464202462) (lf 1080980466318344246) (lf 9003056034351061729318))) (node (node (lf 73733) (lf 120960574963860) (lf 3375485) (lf 122609640030220)) (node (lf 6107144219) (lf 1876069) (lf 131949717749776) (lf 1098989367538212938)) (node (lf 12027736546106405347334) (lf 16175136976) (lf 900815587817979950) (lf 1098987168514752520)) (node (lf 114912858300559) (lf 3457297) (lf 7896161336625625464904) (lf 114912858300559))) (node (node (lf 2885787659) (lf 51133398278219) (lf 3489988624) (lf 1004418175557320724)) (node (lf 2214830097) (lf 15638257831) (lf 123159664312348) (lf 127550328922200)) (node (lf 48933703852103) (lf 68727597867093) (lf 1080959576134516782) (lf 91266713174028)) (node (lf 44535388905489) (lf 3178821) (lf 981901273039798348) (lf 44535388905489))) (node (node (lf 13892706439) (lf 68725718556701) (lf 119852807651344) (lf 122609103093802)) (node (lf 1433647) (lf 131957033582792) (lf 109955995058216) (lf 134155384815724)) (node (lf 15570903238) (lf 13872528070710259515496) (lf 123159530078260) (lf 8560036929110215540756)) (node (lf 12470512453668972429395) (lf 3227987) (lf 123159127752782) (lf 12470512453668972429395)))) (node (node (node (lf 9518673074317735018500) (lf 6241853525) (lf 3285391) (lf 14965997576)) (node (lf 46732801187861) (lf 876647) (lf 8053686288) (lf 108858899685446)) (node (lf 516151) (lf 16040911055) (lf 116556286296104) (lf 1044926379994693640)) (node (lf 59928551710733) (lf 3162371) (lf 1080973869248479290) (lf 1098976173398786098))) (node (node (lf 1105927) (lf 48934106587207) (lf 3359103) (lf 127558314950668)) (node (lf 10478164982626875817996) (lf 893029) (lf 8053391388) (lf 114356457824336)) (node (lf 113812943986823) (lf 7718199347) (lf 1080959575597154350) (lf 7248478216)) (node (lf 131405532717199) (lf 3522845) (lf 954873080487510088) (lf 131405532717199))) (node (node (lf 13624369291) (lf 138003542139083) (lf 8321826832) (lf 1044916484390510612)) (node (lf 1867908) (lf 15503777959) (lf 95661404307496) (lf 134148203995224)) (node (lf 57729259986953) (lf 112434676557187077582389332) (lf 131948912001076) (lf 111056580591628)) (node (lf 12396576851988690042896) (lf 3293509) (lf 123159664312396) (lf 12396576851988690042896))) (node (node (lf 1140957193) (lf 123160135155924) (lf 8321925136) (lf 127558314950698)) (node (lf 15973343374) (lf 7315742763) (lf 131948911968296) (lf 97859890413576)) (node (lf 12175328519692063703115) (lf 16846315739) (lf 123159932780596) (lf 8560181044298291658772)) (node (lf 120410953392339) (lf 3277145) (lf 981901275053113428) (lf 120410953392339)))) (node (node (node (lf 1597573) (lf 7852499029) (lf 3178869) (lf 7248535560)) (node (lf 116558232961156) (lf 1892581) (lf 116556286296080) (lf 1004418179181199434)) (node (lf 1459221260487196744) (lf 62129722695761) (lf 119854821228584) (lf 108856349114376)) (node (lf 7315628109) (lf 3285391) (lf 123159664312378) (lf 990902975944425546))) (node (node (lf 11208351879) (lf 1108007568553951382) (lf 3539327) (lf 134155384815628)) (node (lf 86441664369572614215221262) (lf 2007269) (lf 109955995058204) (lf 1004423677276291154)) (node (lf 8486466157489772093634) (lf 16443662515) (lf 1080959575597170734) (lf 134148204101640)) (node (lf 8781650092566125265038) (lf 3326251) (lf 1080973869785677896) (lf 8781650092566125265038))) (node (node (lf 42333143965709) (lf 8191345281055680184474) (lf 95665565057040) (lf 1099000914557960212)) (node (lf 126455515504774) (lf 66528037642281) (lf 3892740136) (lf 120953527591004)) (node (lf 7047159881) (lf 134706416615636) (lf 109959216431156) (lf 1098989367538040844)) (node (lf 132506252353737) (lf 3162443) (lf 15033368652) (lf 132506252353737))) (node (node (lf 3422724115) (lf 1826911) (lf 15032827920) (lf 1044957721042681906)) (node (lf 7583686673) (lf 137454927306954) (lf 116553870164008) (lf 7247855624)) (node (lf 120410416439435) (lf 14020102025499227553884) (lf 15033401396) (lf 9003001981259928535060)) (node (lf 8929206034056162730178) (lf 3318163) (lf 1008926177660452950) (lf 8929206034056162730178)))) (node (node (node (lf 873778601320824964) (lf 121510330785941) (lf 3424633) (lf 122605478772748)) (node (lf 1761431) (lf 1925351) (lf 131956428636176) (lf 1044946171204460618)) (node (lf 1630279) (lf 132507124957392) (lf 131949717749800) (lf 1098976173398310920)) (node (lf 44535523139655) (lf 3178765) (lf 109959484899400) (lf 120953527566424))) (node (node (lf 40134926016521) (lf 66526426882121) (lf 123159128334414) (lf 891794096455729172)) (node (lf 1237135) (lf 6912794663) (lf 109959216431132) (lf 122609640243282)) (node (lf 1646665) (lf 16846315699) (lf 954858784151928878) (lf 91262283989004)) (node (lf 62127843434573) (lf 3359035) (lf 963883575726948428) (lf 62127843434573))) (node (node (lf 5301985295) (lf 1810525) (lf 109955995041808) (lf 91266713640998)) (node (lf 7046766631) (lf 132506789404873) (lf 15032811560) (lf 127558314983528)) (node (lf 57730333745161) (lf 8121147447) (lf 131948912148532) (lf 120953527566348)) (node (lf 131956429430984) (lf 3211601) (lf 1008922878588649550) (lf 131956429430984))) (node (node (lf 10403094675) (lf 1843423) (lf 116553870163984) (lf 1004413780866187334)) (node (lf 16241811602) (lf 1957999) (lf 109956263641128) (lf 801722100888010760)) (node (lf 1053962173196812426) (lf 2056431) (lf 954873077803057206) (lf 9002812839971183280166)) (node (lf 8929206034056095482002) (lf 3309923) (lf 131956428734576) (lf 8929206034056095482002))))) (node (node (node (node (lf 155653) (lf 6241820755) (lf 3244397) (lf 114355585286152)) (node (lf 14161436819) (lf 15101313232) (lf 109959216431120) (lf 1004423676470984774)) (node (lf 11585104751532957909018) (lf 16175194319) (lf 8322121768) (lf 1098959680723648520)) (node (lf 5167996941) (lf 8658067577) (lf 123159932780598) (lf 1098976173398310954))) (node (node (lf 106501) (lf 134154714497172) (lf 3391869) (lf 6376062988)) (node (lf 14698111115) (lf 7315726437) (lf 3489988636) (lf 1099000918181838922)) (node (lf 12027736550504451858438) (lf 1990771) (lf 95662612316206) (lf 111057922768904)) (node (lf 131405666967751) (lf 3326229) (lf 8043735289215570313288) (lf 131405666967751))) (node (node (lf 5033271307) (lf 104576584825608357357895706) (lf 3624206352) (lf 81370236518420)) (node (lf 319523) (lf 16040911047) (lf 123159932780572) (lf 127558314950744)) (node (lf 44535120453641) (lf 68727597867061) (lf 1080959576402952238) (lf 1098969576328445964)) (node (lf 62127843418129) (lf 3195205) (lf 123159530078284) (lf 62127843418129))) (node (node (lf 13892968591) (lf 68725718491165) (lf 15032811536) (lf 122609640030250)) (node (lf 3154468903) (lf 131957033566408) (lf 5100716072) (lf 81365202731016)) (node (lf 15570960585) (lf 13872528070710125199448) (lf 1080980466318344244) (lf 747678909252026388)) (node (lf 12470404365078758055954) (lf 3277139) (lf 1008923978502946900) (lf 12470404365078758055954)))) (node (node (node (lf 1106053) (lf 7852466261) (lf 3408241) (lf 120952655151112)) (node (lf 10182981046450943836164) (lf 942183) (lf 8322121744) (lf 122608834936902)) (node (lf 1630403) (lf 16040911023) (lf 116556554731560) (lf 91266713174024)) (node (lf 6241787981) (lf 3187075) (lf 131948912148538) (lf 1044943972181147718))) (node (node (lf 2617319431) (lf 135804116164807) (lf 3383707) (lf 7248535564)) (node (lf 778273) (lf 958565) (lf 8321826844) (lf 1098992666073096272)) (node (lf 127008023060679) (lf 16577896691) (lf 95665565106222) (lf 134148203937800)) (node (lf 8781650092566125297862) (lf 3408159) (lf 1008923977697640520) (lf 8781650092566125297862))) (node (node (lf 111061010333835) (lf 121510733373595) (lf 95661001654288) (lf 1044957719029415956)) (node (lf 30239724216359) (lf 1908841) (lf 95665565057064) (lf 134155384815704)) (node (lf 5973352521) (lf 134706416615636) (lf 109956263641140) (lf 990902974870536204)) (node (lf 123709085573321) (lf 3342661) (lf 123159932780620) (lf 123709085573321))) (node (node (lf 44531361882121) (lf 123160135155924) (lf 109955995058192) (lf 14966161450)) (node (lf 130853629116558) (lf 7181262891) (lf 109955995090984) (lf 111055640559624)) (node (lf 12175256455500821782538) (lf 16846250203) (lf 1080983764853276724) (lf 8117513229723985657876)) (node (lf 133605092925651) (lf 3490139) (lf 123159530373204) (lf 133605092925651)))) (node (node (node (lf 1138823) (lf 6241820693) (lf 3277173) (lf 14966161416)) (node (lf 3691175943) (lf 1925349) (lf 116556554731536) (lf 111057050468426)) (node (lf 1459221259950292996) (lf 7584194665) (lf 15033368616) (lf 127550328487944)) (node (lf 6241755149) (lf 3293443) (lf 981894675969966152) (lf 1044946171472969802))) (node (node (lf 13355835527) (lf 1108007568553853078) (lf 15032672284) (lf 1004393986301149204)) (node (lf 1269911) (lf 1892455) (lf 109955995090972) (lf 1044950569250971730)) (node (lf 7896134315035445444742) (lf 16577880275) (lf 123156979728430) (lf 909808493555515404)) (node (lf 8781650092016033906830) (lf 3375413) (lf 1080973870054113352) (lf 8781650092016033906830))) (node (node (lf 9887797105876965343236) (lf 9224371956933029675162) (lf 95665833492496) (lf 122606687289382)) (node (lf 15436406918) (lf 66527500509225) (lf 109955995041832) (lf 122610311331932)) (node (lf 5973286921) (lf 134706416615636) (lf 109959484866612) (lf 120952453791756)) (node (lf 123159329751240) (lf 3244363) (lf 131949449314380) (lf 123159329751240))) (node (node (lf 5570207763) (lf 778331) (lf 131948911968272) (lf 122607492759602)) (node (lf 7583637521) (lf 68727060930637) (lf 15032860712) (lf 134148203315208)) (node (lf 1053962173398212802) (lf 14020102025498824900700) (lf 131949449314356) (lf 1098959680724369428)) (node (lf 8043744303020015894674) (lf 3514795) (lf 1080987070233444438) (lf 8043744303020015894674)))) (node (node (node (lf 1089541) (lf 134704470319253) (lf 3449251) (lf 122606686879756)) (node (lf 1237141) (lf 1990887) (lf 15033368592) (lf 1044957722653294666)) (node (lf 47834057990151) (lf 16175186152) (lf 8322482216) (lf 108857557303304)) (node (lf 100949364644900102929465358) (lf 3244301) (lf 7822347338732888768584) (lf 127550597431384))) (node (node (lf 9740205138888510980100) (lf 66526426865737) (lf 123159665205334) (lf 1004411578487455764)) (node (lf 1826967) (lf 16040927463) (lf 109959484866588) (lf 1099000918718709842)) (node (lf 5973286983) (lf 16309182643) (lf 1008926174976098350) (lf 801731996492808204)) (node (lf 44535523123217) (lf 3506491) (lf 981897974504865868) (lf 44535523123217))) (node (node (lf 11745222795) (lf 68725718605901) (lf 5100699664) (lf 122606687453222)) (node (lf 57727112241161) (lf 132506789388489) (lf 131948911951912) (lf 1099005860212703327)) (node (lf 128107132035271) (lf 16577880279) (lf 8322121780) (lf 127550597431308)) (node (lf 1728595) (lf 3244369) (lf 1008923978100293710) (lf 1728595))) (node (node (lf 12013707411) (lf 1827035) (lf 15032860688) (lf 945864779774967878)) (node (lf 64324987412501) (lf 7584211023) (lf 109959216431144) (lf 891794094777597960)) (node (lf 8634058124478159274122) (lf 2056415) (lf 1080973869248479286) (lf 9002956955159259398182)) (node (lf 1744981) (lf 3342691) (lf 6375440392) (lf 1744981))))) (node (node (node (node (lf 155655) (lf 7852433491) (lf 3309933) (lf 115455096930312)) (node (lf 1220629) (lf 843877) (lf 109959484866576) (lf 1044943972181205062)) (node (lf 11585104751532957843482) (lf 16175194287) (lf 954876376337989672) (lf 91262283989000)) (node (lf 59929625469003) (lf 8658067569) (lf 109956263641146) (lf 1044943972181000234))) (node (node (lf 172037) (lf 1098999269653364884) (lf 3416479) (lf 14965997580)) (node (lf 51129237020685) (lf 860261) (lf 3624206364) (lf 114355585351760)) (node (lf 118211393167559) (lf 7852679251) (lf 927837185984856110) (lf 1098993765584617480)) (node (lf 131405532717255) (lf 3473693) (lf 1008922878185996360) (lf 131405532717255))) (node (node (lf 5033517067) (lf 121510733439179) (lf 3892641808) (lf 122605479329812)) (node (lf 352291) (lf 16040911015) (lf 95661001654312) (lf 7248535640)) (node (lf 57730333745223) (lf 66528305913909) (lf 117653515976756) (lf 1098976173398310924)) (node (lf 62127843385361) (lf 3227973) (lf 116556286296140) (lf 62127843385361))) (node (node (lf 927837190347636870) (lf 12839492372788973043788) (lf 131948911951888) (lf 14965997610)) (node (lf 11745411214) (lf 1925227) (lf 116553870131240) (lf 91262015340552)) (node (lf 50033081294923) (lf 8389615707) (lf 123159664312372) (lf 9002758786880050085908)) (node (lf 12470512451469814947858) (lf 3178841) (lf 963886876543598676) (lf 12470512451469814947858)))) (node (node (node (lf 1138821) (lf 5973385237) (lf 3482023) (lf 127550328922120)) (node (lf 14295408787) (lf 942187) (lf 123159127375888) (lf 1098987168514957382)) (node (lf 1663171) (lf 16040714415) (lf 123159664312360) (lf 1098969576328445960)) (node (lf 7315529805) (lf 3219847) (lf 123159127375930) (lf 108858899628102))) (node (node (lf 4764803079) (lf 1108007568553951430) (lf 3441023) (lf 14966161420)) (node (lf 221207) (lf 16443580645) (lf 95661001654300) (lf 115455096979538)) (node (lf 118210990497927) (lf 16846332147) (lf 95665833541678) (lf 127550597431304)) (node (lf 8191291231262545068174) (lf 3162411) (lf 1008926176720928840) (lf 8191291231262545068174))) (node (node (lf 42332338626571) (lf 138003407855819) (lf 95661135872016) (lf 81371108990996)) (node (lf 11678310534) (lf 66528037642343) (lf 95665833492520) (lf 1044956066809110620)) (node (lf 7047094345) (lf 16443654372) (lf 954873077803057204) (lf 1044946171204288524)) (node (lf 132505178595529) (lf 3162439) (lf 119854821228620) (lf 132505178595529))) (node (node (lf 5435957257) (lf 15034196186) (lf 5100716048) (lf 134155384815658)) (node (lf 3154452497) (lf 16040943819) (lf 5100748840) (lf 5905678344)) (node (lf 12175328519691929477130) (lf 68727329366109) (lf 131956428636212) (lf 9002956945263654748180)) (node (lf 133605361361107) (lf 3539291) (lf 1080980466855444564) (lf 133605361361107)))) (node (node (node (lf 1204359) (lf 7852433429) (lf 3252619) (lf 134148203995144)) (node (lf 1237139) (lf 1990885) (lf 123159664312336) (lf 122609103208522)) (node (lf 1459221260487163908) (lf 111225898279995991999184976) (lf 15033401384) (lf 134148203560968)) (node (lf 7315496973) (lf 3326211) (lf 123158724706376) (lf 1098989367538319434))) (node (node (lf 13355901063) (lf 9076798001593970114710) (lf 131948911951907) (lf 122605478952980)) (node (lf 1269903) (lf 7047274567) (lf 981894675969933340) (lf 1044957723190165586)) (node (lf 8486430125394151096454) (lf 16577880243) (lf 1080959575597203502) (lf 81371108376588)) (node (lf 1712209) (lf 3506485) (lf 109959485259848) (lf 1712209))) (node (node (lf 9887797112474035109892) (lf 9224371956933029609626) (lf 3624304656) (lf 1004423674323501094)) (node (lf 126455515504774) (lf 108807751488355205487820872) (lf 5100699688) (lf 1099000919389798492)) (node (lf 7047028745) (lf 16443539668) (lf 116553870311476) (lf 127550328864780)) (node (lf 131955422773448) (lf 3457359) (lf 131949717749836) (lf 131955422773448))) (node (node (lf 5570453523) (lf 778327) (lf 109955995090960) (lf 1099000916571226162)) (node (lf 1466419) (lf 13429734148749317144652) (lf 131948912001064) (lf 747678904554258440)) (node (lf 981897982089117834) (lf 115457138689183988937637950) (lf 131949717749812) (lf 1044926379994726438)) (node (lf 8929188018558074372242) (lf 3162467) (lf 123159664623702) (lf 8929188018558074372242)))) (node (node (node (lf 872488965) (lf 134705007206549) (lf 3187075) (lf 14965620748)) (node (lf 1228948) (lf 1990891) (lf 15033401360) (lf 111057922941002)) (node (lf 12027736550504854519879) (lf 16175186128) (lf 95661135921198) (lf 1044943972181000200)) (node (lf 100949364644900102929432590) (lf 3293453) (lf 8043708267617806041160) (lf 1099005860212703320))) (node (node (lf 79791760605864921497911300) (lf 12691900403601495457864) (lf 117655797940259) (lf 1004413777510744084)) (node (lf 1826959) (lf 16577798375) (lf 15033008156) (lf 120952655151192)) (node (lf 7047028807) (lf 9224480056519836713138) (lf 123156980236334) (lf 909818389160312844)) (node (lf 62127843434513) (lf 3350935) (lf 123159127375948) (lf 62127843434513))) (node (node (lf 13892706443) (lf 68725718605853) (lf 113254932578320) (lf 1098969576328912934)) (node (lf 7046766601) (lf 131957033582820) (lf 8053489704) (lf 1099005867393450088)) (node (lf 127557309112518) (lf 16577781975) (lf 123159127375924) (lf 134148204101644)) (node (lf 63228026216531) (lf 3162451) (lf 1008926177123582030) (lf 63228026216531))) (node (node (lf 14161191059) (lf 1827031) (lf 131948912001040) (lf 108858027212870)) (node (lf 169332575739954) (lf 7449731119) (lf 109959484866600) (lf 945837291111350280)) (node (lf 5436448843) (lf 2023663) (lf 131948912148534) (lf 1044926379995103270)) (node (lf 5973385299) (lf 3178857) (lf 14965374984) (lf 5973385299))))) (node (node (node (node (lf 155659) (lf 5704933397) (lf 3342701) (lf 6376062984)) (node (lf 46731190509587) (lf 942181) (lf 15033008144) (lf 1044957722384859206)) (node (lf 516155) (lf 16040943823) (lf 113258019799080) (lf 91265370996744)) (node (lf 51132458688525) (lf 8658034801) (lf 954873077803057210) (lf 9003056040948131495986))) (node (node (lf 1220741) (lf 134155184283796) (lf 3539325) (lf 122610311200780)) (node (lf 10478164982626875818004) (lf 7852630117) (lf 3892641820) (lf 122609505861712)) (node (lf 127007486189767) (lf 7852679219) (lf 123156979679278) (lf 127550328864776)) (node (lf 113813078204559) (lf 3490077) (lf 954873080219074632) (lf 113813078204559))) (node (node (lf 13624270987) (lf 138003542139091) (lf 8053391376) (lf 1004423673115541524)) (node (lf 417827) (lf 16577781959) (lf 95661135872040) (lf 14966161496)) (node (lf 48933166964745) (lf 68727329169461) (lf 131948911968308) (lf 1044943972181000204)) (node (lf 12396716465226540220488) (lf 3260741) (lf 116556554731596) (lf 12396716465226540220488))) (node (node (lf 1140973581) (lf 123709890978005) (lf 8053489680) (lf 122610311200810)) (node (lf 15973343398) (lf 7315742795) (lf 15032827944) (lf 2818670600)) (node (lf 58829979639883) (lf 8389615675) (lf 1080981565829988404) (lf 1098959680723828756)) (node (lf 12470512453668838203410) (lf 3211609) (lf 1008926177526235220) (lf 12470512453668838203410)))) (node (node (node (lf 1204357) (lf 64327403610133) (lf 3506545) (lf 127558314950664)) (node (lf 14295408773) (lf 13060808272824844976162) (lf 123159530078224) (lf 1099000917913403462)) (node (lf 1728707) (lf 1974385) (lf 123159932780584) (lf 97859890659336)) (node (lf 5436448781) (lf 3260675) (lf 1080980466318344250) (lf 111057922883658))) (node (node (lf 4765048839) (lf 999917328870719638) (lf 3473791) (lf 134148203995148)) (node (lf 221199) (lf 1908965) (lf 131948911951900) (lf 122609640079442)) (node (lf 127008023109831) (lf 16443662547) (lf 123156979695662) (lf 1099005860212703240)) (node (lf 8781650092566125297806) (lf 3309867) (lf 1080987069293920328) (lf 8781650092566125297806))) (node (node (lf 15944059559941) (lf 9224371956933029675210) (lf 95661404307472) (lf 122605479493652)) (node (lf 15436464295) (lf 66528037642313) (lf 3624304680) (lf 1044957723861254236)) (node (lf 5436416009) (lf 16443654356) (lf 1080973869248479284) (lf 111057922768908)) (node (lf 132506252353743) (lf 3211591) (lf 131956428636236) (lf 132506252353743))) (node (node (lf 82209907356971112272592904) (lf 15034196180) (lf 116553870131216) (lf 1004413779524010034)) (node (lf 7583686697) (lf 16846250187) (lf 113254932627496) (lf 127550328242184)) (node (lf 129207314800843) (lf 14020102025499227619420) (lf 15033368628) (lf 1098959680724205588)) (node (lf 133605361377491) (lf 3277149) (lf 1080980467123880020) (lf 133605361377491)))) (node (node (node (lf 1204363) (lf 134705007206611) (lf 3375481) (lf 81370235961356)) (node (lf 1237127) (lf 1876163) (lf 123159932780560) (lf 1004423676739420234)) (node (lf 1459221260487196676) (lf 132507192074449) (lf 131949449314344) (lf 97863783038984)) (node (lf 59929625468941) (lf 3211529) (lf 109959216463944) (lf 9003002015344788996178))) (node (node (lf 13356032135) (lf 66526426882133) (lf 116553870311459) (lf 1004400583371014164)) (node (lf 1826971) (lf 7047274535) (lf 123158724673564) (lf 115455969452114)) (node (lf 8486466157489704943750) (lf 16846315731) (lf 900815591039369262) (lf 1098959680723648524)) (node (lf 44535523156041) (lf 3359031) (lf 954876376337989708) (lf 44535523156041))) (node (node (lf 5301739535) (lf 9224371956382669815962) (lf 3892740112) (lf 1044957720237375526)) (node (lf 2751782921) (lf 108807456308923179341512744) (lf 113254932578344) (lf 127550597431391)) (node (lf 48933703852041) (lf 8121147479) (lf 15033008180) (lf 7248478220)) (node (lf 131956429430990) (lf 3490127) (lf 8322482252) (lf 131956429430990))) (node (node (lf 10134659219) (lf 778319) (lf 5100748816) (lf 909835982755938374)) (node (lf 32439284441139) (lf 13429788191944845590604) (lf 8053538856) (lf 81366679191560)) (node (lf 1053955576127045770) (lf 2056439) (lf 109956263641142) (lf 801732000385220646)) (node (lf 8929206032956583854226) (lf 3228003) (lf 123159933026394) (lf 8929206032956583854226)))) (node (node (node (lf 1409359877) (lf 134155184283858) (lf 3219847) (lf 122608834625548)) (node (lf 3959660571) (lf 1089999768121016514) (lf 131949449314320) (lf 122609103372362)) (node (lf 12027664488512367419398) (lf 132507124957392) (lf 95661404356654) (lf 108858899480584)) (node (lf 114912858300615) (lf 3326221) (lf 1008919579651063880) (lf 114912858300615))) (node (node (lf 9740205152083120300036) (lf 1549287205854937160) (lf 15032614928) (lf 945837291984273428)) (node (lf 122056126677134) (lf 15638257863) (lf 123159127375900) (lf 122610311200856)) (node (lf 4899528713) (lf 2007157) (lf 123156980269102) (lf 1044926379994693644)) (node (lf 62127843418185) (lf 3547567) (lf 963886874261880908) (lf 62127843418185))) (node (node (lf 11745222791) (lf 68725718556749) (lf 116553870114832) (lf 1099000915765919782)) (node (lf 10994736874783047434250) (lf 128108541542600) (lf 8321925160) (lf 134148204101727)) (node (lf 13960290502) (lf 66528306077785) (lf 1080977167783411764) (lf 7748380189865518874644)) (node (lf 50033618214931) (lf 3195219) (lf 123159127720014) (lf 50033618214931))) (node (node (lf 14161207443) (lf 1827023) (lf 981894675969933328) (lf 122608834773062)) (node (lf 169332575739924) (lf 16175194347) (lf 117653516156968) (lf 1044916484389896200)) (node (lf 6241755211) (lf 1958111) (lf 123159127375926) (lf 1044926380263669798)) (node (lf 64327403610195) (lf 3211625) (lf 108858027065352) (lf 64327403610195))))))
set_option maxRecDepth 524288 in
private def p11521 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x192c012821300e21ed41e583a30116029431440c381761b3c36c82a902f61a6c0c082e703e6086c0fd86dd0d860db43e98799022102ee0bd869b0176010c31440bb817602740bd869b0db20b9c0c0866907820f340b682690f92086435a86c303be030c010860e8cd309a40fd86d9055205ec34d81810f9a0442134c27904f609a232bc183022d030e13f827d0f9208a4343805f0cae030c1c4802b0c1d0a7613e827b04fe05d40b98017053a07e20bdc6290faa192c36c87d70d9e19a4013827b04fe024400b817b05260322334c66903f60ba43e086dd07e61f6620283c905d51f5e13c827b04d91f5604287ca8fa7054c307413384fa09ec13f813102660a64009817a8fa3064c08b47cf847e0f9e1f383c28f9b183c0a986c28f9309e413e87c90b911f2e05d809c8f9318a40ca86d88f8f09e413e87c70a1b08e428647c78d86055430447c584fa09ec19183250c421f0e03e81f883e709f413d81f283e30cbc0f841f380fa07ca2fec1550bf90a1614281148f7b0b9c3d4c2a90f5110b621682d680f3010c0c380788247079400281228f77076c12c824f0482061c2e0414986920bcc16a4121856a052409047b9832a044a3d5c0750652079a1a5c293053a0d2a3d4c1170f4b108417a479185d20fca03cc24102d9015602a825d00f10e76202839d00a500f60108115072e00f2029c04100a515be201856e8f1f0ba41fa4757856a04722b9c2a30adf0c4c17a4551808201521a8c2ad06a10fde15880c88673041c1b383f6866b0ce419a452b80a2030405444dd8166095a233c37d0635107e04f836702050c36131841e810305fc0c181950f2101fe040807f017d0b8e3c781830ead0b860f4822c85230c3403181b0811f0b8414882e280330234047801888630c34218437186ca0dc21d3c3a7014d10c603180ea885f02d40d743bb883a02a21d3c3a70775107e04f8367083e02a212ac0b504a90f8e03183e2875f044c029839f07950e4e1c983ae885b0e341e1415d824a0572215c2af05bd041604f8104884f0264119442586b60e02211c16505fa066a19ac335070104161b3810487630c9c1d8441f86e210761d48426883702e404e43e3861a03a21d2c3e30272106c2334097812e0e9220dc4dd01da03cc2958573060a0c6c073c0e7055e106a1f8c391078d0f8e2b785510f7a13721cac3c907290c7e1b283f086170c0c18f42dd81d60f8c18582dc882b0c14073440d8016005404843b1818a0ec21f9c2a70f490bae0ca87b8808b0bac02243f184e61ea21f5c10d0f55037e06280de848709cc121419b84ee066a1d3c3f3074d0f5e1f983d6877b0fcc1f54009877a00221cfc3bd073d0e4e1f88392873b0fc41ce43d5881a0f52209c42508450fde21583f6877310ac1dc43b788560eda204c40908250fbe20483ee87d310241f443db882a0f6a1e9c41507a50e6e20a839a87cf107c1f343d9883e0f621fac41d07e90e2620e838887bb10741ee4375885e0dd2214c43106e90fe6216837487ef10a41ba428f87ee0a3a1fac3f5051d0e561fc828e80130e540044393872600221c7c38f00110e261c480088207041c0814105820e04120cec27703390a0e13c82828eb309f43dd433b821e1d62041c33b010506ce13f81b2849f09ec127417b821a05ea0bac10d02e905ce0868172835b09fc0d641ab84fe06aa0d8c27f036107e608781f883e7043c0f9423584fa08d2119c27d046508c613e8230826f042c09b4135821604d2098c10b026104ce085813282ef04340bb4179821a05e20fbc10f03ed08b613e822c845f09f4117425784f6095a129c27b04a5094613d825084ab09ec12a405f8216017a0f8c10f03e11f0615881088f7b09e43de84668f7f0ab41a647bd850603cc2b943ab86aa034c160816081630eac0584797804a04523afc09901390fee182831a877f0efc1fd405f806e0b2409b405b80be016c00c43bf840a08543af43a9877e0ea220dc2c105bd0bfe18082ff053d106620d84188f170b0416e4751830206543a8477b8ee2081c3cb43fb8eca081c3bd428184f20a021d8c2e900820a3c06f83fb077a0ec23acc07d03ed07c613d827d03e107d608781f48e9f0b04067428383a20a0a3a5c16302c2068c09b419182aa04fc3c5417f832205fc0c0875882ff05fc0c8c74f03221d2a39fc0dd01ae1cfa385c70b01b21cb23ddc09904611ee601187b48f6f02cc04e47b58552045a1e4c3f107911ece158834c87470ef41d1435585920d523d8c18d0552044a3d7c10b04fe09f409b4045808a037a084c0270191020e04181f882030424080403b8042044c01d8397872e0f0a3d6c02102251eae177817306d20a7a3d4c0a104851e860648027044d0bde14787a105ed0e5e20f83968f4f076c10f47a586da065c17b47a387160f023d0c401083a0fd23cfc2e905e91e6617b8421878a100e20a8402824300b409043d187a210741e043ff86060c721f1c30501d5061613c828280f30b9c0c282f680ef01e403b80be879f09fc18681b2835f09fc0d743cd883a0f421c5c38b07990eb620e83ac87230e441f1438d871a0ffa1d0c38d079d025e20683a0812b025c04a801886ab00dc069434f877210ac210433186aa0a541a7407b80f60cc407c471b827a05540a8871a836f07040db848c8ea71d4c3ab81930f311d4e0ca81910ea5) (ReplayFast.packedGroup 6 0x48e133828081a300dc068403f872e00fa090c71b0e4d046e0c087ac8203054439540df81ba1c2a06dc78101ae1cba062c77f01ae1cb2061c79503061d7205ec42d022502de0c087bc80f7082c03d408b8046195a003c2a5000d016602c8422808b0314022408380820ba406f407d82a6083408a407b8556054c08a407780ee024203cc2bb057a0e0202fc359020100ce01980be80ab06dc24381bb0b79012e0258499037e121a025c1c50382173a01ec307053d00a61bc81ae804b015c0de82fb03390026024824b02f1001e09e87968003021400480070002186431682a3004a187c03c86310f8a00f4312835f062600a201ec0790c620004012861f0096188413e862506be08a40ff85e4804b18b4000827f04fa017c30d8269056e0a8c0fd821d0c4a18c42fe835f0f8a00941e083fd082205240884025856e009430e4029856a012c310827d03f618942fe822905aa10f41fe838b07ba00f41fa4025818a0a8c3c740098012001c01286270c5a0db43e08630804b001c000837f06360094189862c804b09e42fc40098c32001e004864500120094003800100f619441af80290c8e065c1b685d6805318d417480550546043413481fb04fa09ec11182eb01060f04014863680f71f5c00482b104fa09ec03d8641065e07e400780c880f7002432381db0442009400482b10c6a000402a82a3017a0c8c1a94009804a001c3eb800880eb0ea42144009800201f400486650046199c0cb82a302a2082408983c7081201d403d87c10cd901ee1b6834880eb0c8c04586630f820c9403a400980020024191808b016e1f0403ac6cb00f61b52004c07d00020a8c3e080c300ea0022061c2e9018a02f41fa86d50d7e0f0410582ea817b065401182e9018a0a3c1fa82f707360f042a8826105d502de17480c5054602dc00486b1040a0c941ca82ea80fb000403e835f0cca1afc05bc2110fb21e4203ec001016e19943658023032a01f409c813d026619fa03ec07d06461eca05bc001017a199c36a8195056202dc1a640bd80021f0403d40bb880a0f2408840b78646008c0a8807d85d20314151811307820f141fa8403059a0bd203dc197054619b4011815102260ba42b783c4804b00041528001000e193c14e86b90cd6009403e827b04fe05cc172802300f60f0408981150326081436980790dc101ee062807a80fb09f413f82b7056a02da03dc3f506520c94339807b0dc1009609c81330d16051436340078046001c000869f0086060c30982a500d205541d740078f96001c000802504d207ec10e807d0d4500960038269000207ec05d82a305120b9c34a831305d60d7c0a88025078502ee0fd800105460c4c0ca87a505d501f60c480ba80f309e413d821d04d5012e10c81f28053031c1fa8329064e190410b8650800f001c0148647009618f202ac27d04fe0adc15a863300be18ea025c1870ca2000413c864506be174201ec28d0512048a014c0070052000413c827f054a008c03e87d107820f0c1c5838d00aa01e41af80bd056e182406d802b00961f1c01e806b03a61a9a025c001054a04e40258162817b000413e827f0ca6017c0b080bd0d2a182409081990d4e09e413f81d280f301d403c40bd84fa09fc329805f0cfd015603e86a300aa09e413d821f0d7609042f3407d842208243654075854a09e414582b7056a01f405e821100e902f6011827d04fe07cc0fd87d1078e10241a4836d016f196c02f868a80fb09f413f865f00be1a3a03cc19300460a9413e827b00fa1a8c36582090fa20f041e68079016e043c0418675018e0fd42e6827904fe059c2ef40b784f6087c35d82410bd1022e13e827b0f8501e613e827b051a0c8c03c87c30d7501f613c821100aa01d610f85ea80ab09f413d807d03f20a540844029800e09f413d802900aa1ac403e81f9052a1e8202ac0070f4e00a2025c27904fe0b5c18781d680531a5c0f986b10da6062436a80010d7e07fc1af85c4801309f413f82b7056a195402f8682800f000400380090096060c0118001054a07c4358804304fa09ec13f80550b7e17042db8437022e07740ef816707820e241fa8029023601d202ac1f10d6207f435f404b80120dec152804b00aa07c410486ae80ab07c402a86b88097080c3dd400983e21a4434b8203032609e42e14007800e191c31e80090c9d00961c682d48013010c0c381fb00020a8c1738023022e0f041e583c5079a0e7c2018024800f07ec00080bd016e086c025808b000e01ec1518041018a086c0fd80c3032e0154348866f0652008c08b83c107960f740044055832e008c08b83c107960f141e6839f08060152061c6970306008c05dc3130f7901d615987af0d05002610d86910d2a07ec03a81e5001208a4014867902160062045c6610cce0a9401181830cae0f041e583c5079a0e7c201866b00ab010c173802582da010c02a400784f209ec34f86d30d72060c12085ca80070e441c7400182f61a6c36c82e7030202ec367808b0d6a09041018001004a1b7419281e7000e000c0b683d10f69009604586b501761b3c0bd869b0482080c36c80010f5619c4012807b0c9500060c082e707c20e441e983c702da00043da402581761b3c04586b5040605ec34d86d903020b9c01287b507820f3403c8628811702ec36786d902f61a6c0c0827d04f6043c04186710186)) (q (ReplayFast.packedGroup 6 0xeec1b7402980ba06d406a8061007a0cbc195804b00d600a4118406b80ba0cbc13881bb03fd012e02e803d065e018413881b503fe06940e0403d80c2035402e81b5007a0ab4059804b00da05742ca404b836a017401e82ad061602cc03e804b00c2035412281c1024a04ba01ec1b500c201f40358271007901ae087810d0216064201ec03d00d608cc132829f02de06bc05c838080fb012c03080d502e2017413981b50bce085c03e81c0816702d402e404b84e6035402581270b9501f609280ca8097018406a817100ba06d4059824f035a0cbc0f4822b024a169403e804b035d01f602e830700fa02d6156814a8167018406a8171016602d40d4804b06ee094c0f4817c816705bc03080d500ba06d407a80b306ee0de419681b1024a043402e829f055a04a40c540b381aa05c4059817d824e170a059c06101aa017413881b503d2094c059821903fe06c4092817d055a049c0c5c14b0b2905f603081b501ea05bc086829e80c3035413a8061036a0ffa0b8c1fb066201720abc2070d6d04be2ca8481038616ba05cc3770456063a025c0b904e206d41c08157021604bc0d3812500ba06d413282ad00da0c64025859482af08d412681aa829f10043cf41278316049a094c27103160e041248127831a1b4207ac309025e06c2055c2b100b901b60c6817d0d39017606a805c80d70a6c097823280bb09d40ab814f03ba049402e806b0aca0d1c2fa406184a217ca02ec157029e01840368275036a01740ee810b024a04a409385e304ca087c111818f04b202142fa84c1015605c400c40ab84ea02ac0d7859106fa00f407a81be83bb06d40af814e80bb053c0da815f021e055c0a7806100da09d40da81250252049c2f181ed007a0a7c0b781af017201740ee415784ee01ac03081570bb217841a3855c82af09dc13a85db015607a410f82230afe096404284bf0bc215740f2858c8287082c3604141828605040ab85fe828719f40a18606829f09dc0f7814f0b3d07be030806d04e206d4117810f04be07bc01e8233045604bc1328380846700f40d581b102de02e4119829e845f08bc12f4029816602e40148256845f01840da81c1045e0df41bc81a509ba08c2117c099036a0704097810b00c201b4118837706b6063c0d7816f053d063e05a81a704ad018613b827304ea06d403080d50be217740e0818f01950706117822d01720df40d841bb84e609d42f8837d0eb101860da818500c103560da8184819707042d6406184e601842d682730381018613982770bba09d42f8810f00da06d40c782910b0614ec12a85e7037606c405c8061046603542e5850f0196063432c425580d609cc2fb83450ad1070624b81c10b95094624a81c30b9106b60d581ad06f20952127c24f04a20de42174191832206aa132c36906d60a7a0e4c2ab0391097e13a85c90b56070424a421986fa069411a41c78046010c1e88112831f09dc13982750be204942ee4111871605ac33e406d80da01ac0a782a104ee08640c780230222071c089421980d6053c10c806c822309d4105835f02220f9c11e41c787860f640e383110d89086615082770c56063418881c707b20f0c088820b0c45010e13b8273008501b603582af00d9053610582110d7901b60a782a10c1a0864366818b042201b40a642198542053c01081c90d660a5413a825f0432192410a8115078e0fa411f86c084bf091434c817d0f5a0f041e681690dad086610c833a840b09cc12f41c9840a0722104c3f10229072608a83f104e609d419281e0829b09dc0e482090221052e0a6814b0d81053e0a7814b0c0d097e1b68264848708fc01683e50716047a100c275040208fc12083dd07c905a613b827305ce05a20b5c27704ea1d5a021c04302d50906139827500e6078a035c62f0c2a008c0c78277048201ac0e483d907861ec436f424182ae1b2201bc0370481039e07383fa84830b2409a423386ba08ca11dc29905260b7a073c3050506039a0ccc199031215341a185a683130d040c44229866e0ccc1c042218b8e15541a185c4820b0e0c1b38105069e0dba104c3db078907fe196832b0701077621d81dc83e7162c079847683b70b1c1c0419d833a0e9428483470a35066e16784da82e70bbc0b940af82ca0bec1c282f304b60d9418a840f077a0f5c12180af033501f608581f2803f007c03e407b804201ea0dec35b0379034616480d0815b02b40ed41f385860a7a0f8c2ed02e5033e16280ce83d707ac37e82050e0507ae10a82070e4905fe2868512807f1eb4010803e820708143b540ad8216058204bc1ed04dd017e02f80ad020502060bf8193010101be04b806e83cf072c0c241bb86fa06ec01e419186f20df40c841e581ee06fa0efc2c30261077600c809c83b71d2c161816083af0d5c2a241c585da05da0c3c1550dd903f61d980fc802b0a0c180830306fa109c14081870029029e13080a6837f107c04f83a6837704940dd403d861200f207ac0f5067906f60f58758837707ac116401586fa04c409a87590ebe005410c8090836f0d041b7419d868a0d0c28541998b6a16a41a28552832f175c1a2855a8323095c0598234814f0dbc20e80a683130d1c1d2417b88260e0c1a0817a830f002c09a4121832204820bdc25f06e505b611d834106c5059e3c981830eb5052605083bb06e104ce09f81530f19) (ReplayFast.packedGroup 6 0x1c3c04b8716816f1b8c37480fb0de5011605e831701560abc064801b0212063c18780c301da011406b80b70dc6085437940458e721cf40228740818701a405e8317055e03e4084818f0156030c0a484150192003c076853903d6058e3af8064829302f418b82af0192003c084818f00221d7c16f814900f102de37880b70dd5057e2d485a70af200a42c340bd87fe057c16d80c90212002c3af80bc82bf0c74180842a81ab0354269403f82961c0c01f80d70eca0556157878a807f1c0c0aa877305521cdc0ca803e82ab1dbc0a9870280430654010414b861e1dcc39b8703003a01a43b38137832a0aa409b40bb8e0a1c1c174815101750336066844282270d540b041018882014425140f180be08b2040c7890e8a1e0c0ca82e90e320074034805307320e7c1d6840700d6020c2b9877901c21d3c3c340218042055418982a301020a2408940db81b6040439740db82a605543ce40cf819e036a05ec0bd02c502a62208191088d028e15f815b015101fe03f80a281bf1c6c0a9813b0e39031606f80c48093092c024409989f20484280823909fd024627a84c901e21112008c01102ca0fec14181b70122052c07681a88023004419083ff05b202640af4011844e088c0e8826d048e00440d1831a812f0ba40df401183a2089c05a82d905b6025c13681a50021068e0b0809d029e068c01a41c384ea09dc2ed41b789b2118c076814a812f025c137416d81da149a05ec16d02bd020601080bc80c71edc0b0875f010100c61aa8063006106ce1ac81d6836306c4266851901e211220c8c443088a00a422440e981d212a2068c19103d5033e06c80dd0e1903360db84e88123126c24e8471005211ea03bc4a900a2111a00bc40d00ee005c048403181a2033406780310365068600481a080bf0ddc1be805e831b155c0c6856c8383060c0ca87928227044c17a4179801a08ec0bc403b8076054c0a886ee817b055405e41a1834202fa0dfc195037d038e37280e30dcd06fe01187a883770ba43d441138842044a0b8c3a502e21582055c2c1015505f61e3835f02f906360e1846281ab138406a84fa8207040c0c6419b874a066c26982d10a9d066e169819a831707140c541b98372136c22080f1098906e60dc80ed01e614a20dcc465035f03bc2254097812e088a0c5c3eb0315032e0d780ca836f03c426341b1836203bc0798452836312840768542835f06bc07780f308a106be2a080ed093d032e0658516808b0aa402241ad85720ec207cc0f9019106ae2a585970b0a166401485768353139c28a84d90a2600a42794145828a12e20a5c53f0a5e14f429380290a650046008814a828b12cc25d80290961030e06181a701ae06a40ca814501f61cea0d4c76301f61dda0d3c1a70dd6060437841a7832a060c39141498292089a0d2c26f048e088a02fc05f031505d618280ce809301240ba4137873a1e7a05dc2a901760bd204cc09d006b00d404c813682930524111414b85e2052a04bc09704d9064606b83be831f0ab40c7834c8103000409b4065832207d200bc01700c900ce019808082bb057409041978e5205543cd41038426040a0c6c103042a1dea02fc05f06ba052a0aec15102b9061e249845f092211bc0148478807f01a401f41458e6a06043994135829e04d209ec13d0dfe04fc3b4413d82aa04f437d40bd81ba02f2093c145024e1c420a2c13d027e1c4a099c13302421cb40a2871e8077061c3aa402b805600ea05ec2a5017903e600780f882fb0fa411e40f9831a03e20bbc26102f9040e081820304221db2081c1030ee100ce0bb817505de094a000c0010065053e000814e81eb000407a4191800208a20c7c00103fd01de000807680f3000403c418d80020cd203fc00100fd062e0008380817f000405f417d870606da01ec09f06ce00f20b9c001006604d20b8c2370ac9000600087ca82db0afc09b400182ca0002069c24901a50596157810880fb0304131807c82bb04ec3a34095812a0272019c035006503f61b380fc829f0b0c0ed401180220bfa04ac0110129052e008829e82930cdc12381f880770aa401d411b84b6046a0a0c183038d006600c8602825f0064354412d80321aaa095c0190d49016e008805a82530e0c0b640fd813e03f208ac2ab0229049e0aa878481871d44061411b82ca0c7a022c04503020eb40a7410f85c606040ca8748821b0aa408d410b8f460452008c2970022032203ec05100f903f60448347014d018e03183ce81eb0e04126822903ed03a625384ab0052129206ac4eb005213f2069c24d0449032e26580f1088d02e6122826c816b09bc1368245044502be0dc80ae8147085c0514037833e00da023c047034205d2059c24902e502ae069874f006203a2054c19f0269028e197824503ed01f604f80a880db09740a4406b81c6020a030c29b052a0b7a02fc27d084901761108189032d01560e980e703a900a607b8367068603f41db83b900bd00660da81850052017413b82750bb602ac0308055025a04ac0358019013201b4118832b06a101b613a82770052176c02e80ab00aa0184095806b025a00641978350803309dc13985dd0872099413a85db03d210e404c801904a6087404e4019814600643db406b80aa06d40b14055805209dc02a859e80c309dc01480610282167a030c1b502bd012e0238176807b))) (q (q (ReplayFast.packedGroup 6 0x7340318480800f007c0018051032a01640158057003209d4032849503b204e4092805f0c9a1a24122816f02ae001c24786d7055a00ca001c43f003e12f40ca8277097e10cc13a84c100b200ac02b8023009a01ac0ec805f024a091432686b70d12055c001802d0c2101ae00f8195030609dc25f8057039a018c25b406584ee12fc2de805109190166035805900ca12f2035c01b003d0196015801f0c9a029436840638d3a067c344813b0d89018600a805f803e060c0ca869c80bb005402cc01f032a064c3684057803e006c097404584e6172c2618051092d010e1398267096a164c028847e807f0d2c078401f803e185c015c7c1003100860a882a50412090200fc01f041a188a00fc01f0bf5001e0158006803f09d43118153047e0fa41e3801f055218aa00ec13902a604ec30685ff033e0afc0248172803300643118019003a09d410585fb00f6054c3e7401980420074097812b054e008c0ca820b022e0f1c1f4820b04ea08fc0a980188043006c010403784ee09d40a382428043008400e82ab00461b14105803f006e1b5c34e80450d12010c30886b702a60722022c01d041609d409d87cf0229010e13b8273057e067c308813102a616740f4859a8043010c01180210d121b1409c801d041604541e0838b00ad010e02c815b003a0a9c09c82730046010c0ca804502820f1c1f7805d0cfa19dc1058053040a072c34082450b95017609c8023008a0f1420183c1071600741538141032a010c13b8275023a00d414486010c0e0fcc105860b00a6072c05c4059803a0a9c09c827704e609d402c8023008600840ca804502821a141e083c50d320e2c201811d05120fcc3668143048a014c0e585ca80b304e400e80230042011401f81110781015e01a861080a709dc13982750b7216ec0f485b68043010c09c801d05560504011827704e6056c02b811500420f1c36b869907de0654102819f00a61b3202bc01d04ee09cc105814d0d8a1a4c1228195033e16ea010c01d05560504011827704e6045401083c70d8a1a4c1f78195040a067c35e8053848a16ea021c139003a008c0e486b7008a0f041c580430cf6056c359803f0d59010e01a8604807f082c010c275004100de0c1804307a2022a019c05f05c100ae3d1816a804305440be8114803b007436f4003848201cc001401d8c2a04b400e80330d4200fc3178195004201a436d802b02b600dc32e4033807e00cc1e683c1021a185201fc03f0c290076346801d027e185200ec6150c5e09dc13a802d023e0e2c1e0801d008b0aa43dc403f82a61b2201ac27704ea00b409f811e806706040b4400f801e059a018c0df024100be0f3815b00c5006e0ca8014802f0e141864015802e003400a801b005e00c401481f28063122c07985d4805f1564079845a803715f4079846c802f005428184e309da00a426a40158a021224079800d0ba5004e00681b8802300440118013002a005c06c80c5062606540dd8704802f005438480130022031417583c1075a01ac38940158026004401180dd00d2035c3bf82eb032a0f2c1cf80530ee9004e00980dd01ae00543b087c1019e082c3be4015841a1df2009c013002a1bfc1068726802b1f04067820b0e4d004e06c80130dea1f04067820b0e0d004e106870680231cfc37780d90dc9002e00580130129003e0c081c10e990036007831b06020c0c008809d006a00540ba846707f60c3c0318017005e00cc00d81fb007e0fdc158800d0356062c0d3873f01ba0702017c121027a00c40fd820f0662036a00bc0a901aa02640ae805101d20402008c015001e0c6c0ba830307f60c3c01387c1002e07ec00881df005e00c401fc0c5019e00fc39f80d7003a01a406e81370ee900fe01f86ed01c61bbc1af8536807f00fc06c8195017500fe04b8712806300ec0998097024d00be00a800f06360c0c3e083fb004e005c00881df0152035401d812100d205fc09181f1034e026200ac00f06360054181832108ce00bc3ac875f043600440e9402f801e0c6c1fd83030ebe009c00b401b8662057c0a281990112052a007c01b001e0e94165833f0f7e0cc40c78061037a0be418283030506070c0d9857107060d8420b8339007d003e007802f017a06d400d82cb01ce073c019803f0062137c23480ed0a5900fe28f84d101da115a018c3a50706041c1b3803109ae135422084cf0946131413b807d06b20bf403a4031807e00c422a80ed0a3900fe22e80ed0a4900c6018844b095a148c01c805701820144037807c806309dc1d2835906ce041c1c182fd06ea0fe407683d50832116c02c812908c2048c0c3400f805e02f400d81d3001e00c42188463003605b40d4403389a614840768458801f00bc05e831700360abc064810905be05e403c824901a60abc064810905be003c15e80f502061582017c01b05060b6c008826f0aae1d4c0b881090ebd006e05e8317031e0abc064810901f2003c0558149005e006c0c3816301a100be0ce80e9010200fc04484e501ee13c200dc149017a0c5c05582af0192006c007800d001603e4084818f061e0114051802f007200cc03480d70e8500ce18b818f03320a0c0e6875f0f6e02d402e8065006500be05b80c3010200fc38687150e421cc4063807100d60104017839281870aac06187010df61be437b86f501da06b2061c0fb042a) (ReplayFast.packedGroup 5 0x12004c00b08361d7c05683ab0011001e02d8006801b10c4003400581ca001a001c005032d00060178033008a003400180350396008c0008039003900060178045001a000c01a81cb0002008c1d2875f005a00c402182390e4d000e00680130006007c00a802f00660a04020825904ce003c08d80a107da0ea4295401589be00a40798032800700bc0fd8331074a00cc1408259001a005401483830312010401b80c1020e0d9c04f802b007a0414003803f014e104c0348067009e038404380030e62024c010400d806603cc0064045830a00ba019c441006606bc1d2844100660b440178045030a0f8c02a4045806600bc2348385008a079c22d845d05e602bc17d8461062a048c205817b08bd00be017846301e61362022c1b5030a011200bc2dd000d00360068016803f003400f401d801a0072023c00d02a90116006818c808700340cd4041801a12ba01fc00d0a8d00de0068548806b00342af4033801a1192018c00d0acd00be006856c805300342ba4015801a10d2009c00d0ab1003e006856a801303ac0034001802a008c0008165001d00060c2809b00460a04000823b0012068402580be800f004c0068007036200bc065803101de11f401484728063113c014844c805f032c07980ed0a6a00a42984007801a001a016c00d011d005e00e84d509be1104251801709a100ae1b381768047003406a802b01e6008a015c5890b6616c42a780290af5008e235848308b211d40148484800304e40008030804301041c98082803f17b42b185ef0b1e00a42c0401d8a32136c27a8019005213a200bc0c100a2005a00cc51b001a111c254851701820e141d280190a1203f427b4019870a144c25484470182048c280851105e601dc0364001833e012405980010269005e1798016801f069c0078159021d001e06680cb036200a4048400582a605443964003816200ac001800700320014321820704820f7c1d080350c0d001600c8003000e007c011827704e609d40fe813b003a078c0f08005050e042c08f401d8006001c09d801903fa007c011827704ea0f7c1c883a1078e0a1408e40198006001c00c805700c2017400e802b0c7e1ab410680370c09000e02b806100ba000c015819f009202cc000814f005e04d2003c01900ae018402e801d0056007c01186390cfa001c33d820d00421a1200ec245008e01fa003c02b0c72083400380570006007c00c82ad003a072c3448201032a014c33d401d8006017400f8273003a010c2d1401d80060174030801904ea099c122803f0b41001e030805700ba054400e40038006011400f4003802a000c02b801f03060654028800700ca)) (q (ReplayFast.packedGroup 1 0x5a000c009000202140028113002200740ce8019001a06441c380e901fe03041da83d702c2046401285050a0e03f427740058012009c0468113000e) (ReplayFast.packedGroup 0 0x40118001005a000c00d803a800300140b28000800b000420d8047055e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11521 : (runProg 5 (evenMask 217) (s11521,get4 s11521 0) p11521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h34 h48 h68 h72 h76 h82 h86 h88 h90 h96 h98 h102 h108 h118 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u94 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96) u128 128)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u85 := (R u94 (R u86 (R u82 Z1107 82) 86) 94)
  have u70 := (R u94 (R u86 (R u82 Z1119 82) 86) 94)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1437 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u86 Z1528 86) 94) 96)
  have u78 := (R u96 (R u94 (R u86 Z1540 86) 94) 96)
  have u126 := (R u96 (R u94 (R u86 Z1541 86) 94) 96)
  have good : Claims4 f s11521 := ⟨⟨⟨⟨⟨(R u1 Z4 1),Z2140,Z3810,(R Z5999 u68 68)⟩,⟨(R u65 Z450 65),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R Z4864 u48 48) u72 72),Z6587⟩,⟨(R Z1364 u28 28),(R u127 Z2837 127),(R (R (R Z5283 u84 84) u102 102) u124 124),(R (R Z6746 u68 68) u118 118)⟩,⟨(R u34 Z1930 34),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z5635 u91 91),Z7396⟩⟩,⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z2184 u98 98) u108 108),Z3873,(R Z6080 u70 70)⟩,⟨(R u15 Z622 15),Z2541,(R (R Z4902 u72 72) u126 126),Z6627⟩,⟨(R Z1788 u33 33),(R (R (R Z2911 u88 88) u118 118) u128 128),(R Z5421 u90 90),(R Z6855 u68 68)⟩,⟨Z2007,Z3395,Z5768,Z2007⟩⟩,⟨⟨(R u1 Z200 1),Z2300,(R (R (R Z4770 u72 72) u84 84) u90 90),Z6148⟩,⟨(R u15 Z760 15),(R u113 Z2624 113),(R (R Z5179 u48 48) u78 78),(R Z6679 u108 108)⟩,⟨Z1823,Z2977,(R Z5506 u124 124),(R (R Z6930 u70 70) u118 118)⟩,⟨Z2043,Z3632,(R Z5797 u102 102),Z2043⟩⟩,⟨⟨(R u79 Z344 79),Z2367,(R (R Z4821 u72 72) u90 90),(R Z6320 u85 85)⟩,⟨Z1129,(R (R Z2698 u84 84) u124 124),(R (R Z5237 u84 84) u91 91),(R Z6712 u118 118)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R Z3093 u28 28),(R (R Z5568 u48 48) u90 90),Z7065⟩,⟨(R Z2104 u33 33),Z3701,(R (R Z5834 u48 48) u126 126),(R Z2104 u33 33)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u33 33),(R u34 Z2147 34),Z3823,(R (R Z6012 u68 68) u108 108)⟩,⟨Z478,(R u49 Z2514 49),(R (R (R Z4874 u72 72) u102 102) u124 124),(R Z6595 u118 118)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R u127 Z2849 127),(R (R Z5296 u84 84) u124 124),(R Z6776 u68 68)⟩,⟨Z1934,Z3317,(R Z5669 u93 93),(R Z7632 u118 118)⟩⟩,⟨⟨Z88,Z2191,Z3880,(R Z6092 u70 70)⟩,⟨(R Z695 u30 30),(R u49 (R u34 Z2547 34) 49),(R (R (R Z5071 u78 78) u84 84) u124 124),(R Z6647 u118 118)⟩,⟨Z1798,(R u49 Z2932 49),(R Z5428 u90 90),(R (R (R Z6876 u68 68) u108 108) u118 118)⟩,⟨Z2019,Z3458,(R Z5773 u126 126),Z2019⟩⟩,⟨⟨(R u65 Z238 65),Z2329,(R (R (R Z4783 u72 72) u84 84) u126 126),Z6159⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R u113 Z2636 113),(R (R Z5210 u84 84) u93 93),(R Z6687 u108 108)⟩,⟨Z1828,Z2986,(R (R Z5529 u90 90) u93 93),(R (R Z7011 u70 70) u108 108)⟩,⟨(R Z2052 u48 48),Z3639,(R (R Z5803 u48 48) u102 102),(R Z2052 u48 48)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z2395 u102 102) u126 126),(R (R (R Z4825 u72 72) u90 90) u126 126),(R Z6340 u85 85)⟩,⟨(R (R (R Z1179 u85 85) u88 88) u95 95),(R u49 Z2707 49),(R (R Z5244 u84 84) u91 91),(R (R Z6718 u68 68) u70 70)⟩,⟨(R Z1892 u33 33),(R u127 Z3162 127),(R (R Z5577 u48 48) u90 90),Z7142⟩,⟨Z2110,Z3729,(R Z5845 u124 124),Z2110⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u34 Z2153 34),Z3842,(R (R Z6023 u68 68) u118 118)⟩,⟨(R (R Z510 u78 78) u90 90),(R u113 Z2525 113),(R (R Z4887 u72 72) u124 124),Z6608⟩,⟨(R u34 (R Z1733 u33 33) 34),Z2871,(R (R Z5305 u84 84) u124 124),(R (R Z6784 u68 68) u85 85)⟩,⟨(R u34 Z1941 34),Z3324,(R (R Z5694 u48 48) u93 93),(R Z7813 u118 118)⟩⟩,⟨⟨(R u65 Z126 65),(R Z2238 u108 108),Z3886,(R Z6100 u70 70)⟩,⟨(R u15 Z741 15),(R u113 (R u82 Z2576 82) 113),(R (R Z5117 u78 78) u91 91),Z6660⟩,⟨Z1812,(R u113 Z2947 113),(R Z5440 u91 91),(R (R Z6883 u68 68) u118 118)⟩,⟨Z2028,Z3525,(R Z5786 u124 124),Z2028⟩⟩,⟨⟨Z262,Z2343,(R (R Z4811 u72 72) u124 124),Z6168⟩,⟨(R (R Z966 u81 81) u84 84),Z2665,(R (R (R Z5223 u84 84) u90 90) u93 93),(R Z6695 u118 118)⟩,⟨(R u34 Z1832 34),(R (R Z3015 u90 90) u124 124),(R (R Z5549 u90 90) u124 124),(R Z7015 u70 70)⟩,⟨Z2073,Z3661,(R (R (R Z5812 u48 48) u102 102) u124 124),Z2073⟩⟩,⟨⟨(R u1 Z414 1),Z2401,(R (R (R Z4834 u48 48) u72 72) u91 91),Z6440⟩,⟨(R u24 Z1192 24),(R (R Z2750 u85 85) u118 118),(R (R Z5251 u84 84) u93 93),(R (R (R Z6729 u68 68) u70 70) u118 118)⟩,⟨Z1912,(R Z3201 u30 30),(R (R (R Z5583 u48 48) u90 90) u126 126),Z7169⟩,⟨Z2130,Z3756,(R Z5853 u48 48),Z2130⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z2169,Z3860,(R Z6032 u70 70)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u113 Z2530 113),(R (R Z4898 u48 48) u72 72),Z6619⟩,⟨Z1765,(R (R Z2906 u118 118) u128 128),(R (R Z5311 u84 84) u126 126),(R Z6817 u68 68)⟩,⟨Z1978,Z3372,(R (R Z5760 u102 102) u126 126),(R (R Z7844 u108 108) u118 118)⟩⟩,⟨⟨Z160,Z2250,(R Z4636 u48 48),Z6135⟩,⟨(R u79 Z751 79),(R u49 Z2610 49),(R (R Z5155 u78 78) u124 124),(R Z6668 u118 118)⟩,⟨Z1818,(R u113 Z2956 113),(R Z5474 u102 102),(R (R Z6917 u70 70) u85 85)⟩,⟨Z2033,Z3589,(R Z5790 u102 102),Z2033⟩⟩,⟨⟨(R u15 Z320 15),Z2348,(R (R Z4816 u72 72) u90 90),(R Z6287 u118 118)⟩,⟨(R u24 Z977 24),Z2679,(R (R (R Z5231 u48 48) u84 84) u90 90),(R Z6704 u118 118)⟩,⟨Z1838,(R u63 Z3025 63),(R (R Z5556 u90 90) u102 102),(R (R Z7032 u70 70) u118 118)⟩,⟨(R (R Z2082 u72 72) u102 102),Z3690,(R Z5819 u48 48),(R (R Z2082 u72 72) u102 102)⟩⟩,⟨⟨(R u65 Z437 65),(R u127 (R u79 Z2437 79) 127),(R (R Z4842 u72 72) u93 93),Z6572⟩,⟨(R (R (R Z1285 u81 81) u90 90) u91 91),Z2806,(R (R Z5268 u84 84) u102 102),(R Z6735 u68 68)⟩,⟨(R Z1922 u102 102),(R u127 Z3254 127),(R Z5610 u91 91),Z7331⟩,⟨Z2135,Z3773,(R (R Z5870 u48 48) u126 126),Z2135⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u34 Z2141 34),Z3813,(R Z6003 u68 68)⟩,⟨(R u65 Z452 65),(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R Z4866 u72 72) u124 124),Z6588⟩,⟨(R Z1470 u30 30),(R u127 Z2840 127),(R (R (R Z5284 u84 84) u102 102) u126 126),(R Z6747 u68 68)⟩,⟨(R u34 Z1931 34),(R u63 Z3265 63),(R (R Z5643 u48 48) u91 91),(R Z7422 u85 85)⟩⟩,⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z2186 u98 98) u108 108),Z3874,(R (R Z6083 u70 70) u108 108)⟩,⟨(R u79 Z659 79),(R u49 Z2542 49),(R (R (R Z5059 u78 78) u84 84) u90 90),Z6628⟩,⟨(R Z1789 u33 33),Z2912,(R (R Z5422 u90 90) u102 102),(R (R Z6861 u68 68) u118 118)⟩,⟨Z2009,Z3420,Z5769,Z2009⟩⟩,⟨⟨(R u1 Z201 1),Z2319,(R (R (R Z4771 u72 72) u84 84) u91 91),(R Z6151 u108 108)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u113 Z2632 113),(R (R Z5183 u48 48) u78 78),(R Z6680 u108 108)⟩,⟨Z1825,Z2978,(R Z5507 u126 126),(R Z6931 u70 70)⟩,⟨Z2046,Z3633,(R (R Z5798 u48 48) u102 102),Z2046⟩⟩,⟨⟨(R u79 Z346 79),Z2368,(R (R (R Z4822 u48 48) u72 72) u90 90),(R Z6328 u85 85)⟩,⟨(R u24 Z1130 24),(R (R Z2699 u84 84) u124 124),(R (R (R Z5238 u84 84) u91 91) u102 102),(R (R Z6713 u68 68) u70 70)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u108 108),(R Z3097 u28 28),(R Z5569 u90 90),(R Z7066 u118 118)⟩,⟨(R Z2105 u33 33),Z3703,(R Z5839 u48 48),(R Z2105 u33 33)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u34 Z2150 34),Z3827,(R Z6015 u68 68)⟩,⟨(R Z481 u12 12),(R u49 Z2515 49),(R (R (R Z4875 u72 72) u102 102) u126 126),(R Z6596 u118 118)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R u127 Z2850 127),(R (R Z5297 u84 84) u126 126),(R (R Z6777 u68 68) u118 118)⟩,⟨(R u34 Z1935 34),Z3318,(R (R Z5677 u93 93) u102 102),(R Z7788 u108 108)⟩⟩,⟨⟨(R u1 Z91 1),Z2229,Z3881,(R (R Z6095 u70 70) u118 118)⟩,⟨(R u15 Z730 15),(R u49 (R u34 Z2549 34) 49),(R (R (R Z5072 u78 78) u84 84) u126 126),Z6651⟩,⟨Z1799,(R u113 Z2940 113),(R (R Z5429 u90 90) u124 124),(R (R Z6877 u68 68) u108 108)⟩,⟨Z2024,Z3462,(R Z5775 u48 48),Z2024⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z2330,(R (R Z4799 u72 72) u90 90),Z6160⟩,⟨Z922,Z2647,(R (R Z5220 u84 84) u124 124),(R Z6688 u108 108)⟩,⟨(R u34 Z1829 34),(R (R Z3012 u124 124) u126 126),(R (R Z5542 u90 90) u102 102),(R Z7012 u70 70)⟩,⟨Z2061,Z3641,(R (R Z5807 u48 48) u102 102),Z2061⟩⟩,⟨⟨Z366,(R (R Z2397 u78 78) u126 126),(R (R Z4828 u72 72) u91 91),(R (R Z6344 u85 85) u118 118)⟩,⟨(R (R Z1180 u88 88) u95 95),(R u49 Z2719 49),(R (R Z5248 u84 84) u93 93),(R (R Z6723 u68 68) u70 70)⟩,⟨(R Z1893 u33 33),(R u127 Z3164 127),(R Z5578 u90 90),Z7159⟩,⟨Z2112,Z3739,(R (R Z5848 u48 48) u124 124),Z2112⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u34 Z2154 34),Z3847,(R (R Z6024 u68 68) u118 118)⟩,⟨(R u15 Z529 15),(R u113 Z2526 113),(R (R Z4888 u72 72) u126 126),(R Z6611 u108 108)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R u24 Z2872 24),(R (R (R Z5308 u48 48) u84 84) u124 124),(R (R Z6790 u68 68) u85 85)⟩,⟨(R u34 Z1942 34),Z3325,(R Z5756 u102 102),(R Z7815 u118 118)⟩⟩,⟨⟨(R u65 Z127 65),(R Z2240 u108 108),(R (R Z4173 u48 48) u78 78),Z6108⟩,⟨(R u79 Z747 79),Z2594,(R (R Z5128 u78 78) u93 93),Z6663⟩,⟨Z1813,(R u113 Z2952 113),(R (R Z5450 u48 48) u93 93),(R Z6893 u70 70)⟩,⟨Z2029,Z3563,(R Z5787 u126 126),Z2029⟩⟩,⟨⟨(R Z270 u22 22),Z2344,(R (R Z4812 u72 72) u126 126),(R Z6276 u108 108)⟩,⟨(R (R (R Z967 u81 81) u84 84) u91 91),Z2667,(R (R Z5225 u84 84) u90 90),(R Z6696 u118 118)⟩,⟨(R u34 Z1833 34),(R (R Z3016 u90 90) u126 126),(R (R Z5550 u90 90) u126 126),(R (R Z7027 u70 70) u108 108)⟩,⟨(R (R Z2078 u72 72) u102 102),Z3665,(R (R Z5814 u102 102) u124 124),(R (R Z2078 u72 72) u102 102)⟩⟩,⟨⟨(R u1 Z415 1),(R u63 (R u15 Z2417 15) 63),(R (R Z4835 u72 72) u91 91),(R Z6444 u118 118)⟩,⟨(R u24 Z1201 24),Z2767,(R (R (R Z5254 u48 48) u84 84) u93 93),(R (R Z6730 u68 68) u70 70)⟩,⟨(R Z1918 u102 102),(R Z3203 u30 30),(R (R Z5584 u90 90) u124 124),(R Z7172 u118 118)⟩,⟨Z2131,Z3763,(R Z5857 u48 48),Z2131⟩⟩⟩,⟨⟨⟨Z35,Z2172,Z3861,(R Z6040 u70 70)⟩,⟨(R u92 (R u76 Z594 76) 92),(R u113 Z2531 113),(R (R (R Z4899 u48 48) u72 72) u124 124),Z6620⟩,⟨Z1783,(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R (R Z5312 u84 84) u124 124) u126 126),(R (R Z6851 u68 68) u108 108)⟩,⟨Z2001,Z3375,Z5761,(R (R Z7846 u108 108) u118 118)⟩⟩,⟨⟨(R Z163 u12 12),Z2256,(R Z4680 u48 48),Z6136⟩,⟨(R u79 Z753 79),(R u113 Z2621 113),(R (R Z5156 u78 78) u126 126),Z6672⟩,⟨(R u34 Z1820 34),(R u113 Z2958 113),(R Z5499 u48 48),(R Z6919 u70 70)⟩,⟨Z2037,Z3595,(R Z5791 u102 102),Z2037⟩⟩,⟨⟨(R u79 Z340 79),Z2356,(R (R (R Z4817 u72 72) u90 90) u102 102),(R Z6288 u118 118)⟩,⟨Z980,Z2685,(R (R Z5232 u84 84) u90 90),Z6707⟩,⟨Z1850,(R u127 Z3056 127),(R (R (R Z5558 u90 90) u102 102) u126 126),(R (R Z7034 u70 70) u118 118)⟩,⟨Z2083,Z3691,(R Z5824 u48 48),Z2083⟩⟩,⟨⟨(R u65 Z440 65),(R u127 (R u79 Z2443 79) 127),(R (R (R Z4845 u48 48) u72 72) u93 93),Z6579⟩,⟨Z1298,(R u63 Z2814 63),(R (R Z5275 u84 84) u124 124),(R Z6739 u68 68)⟩,⟨Z1923,(R u127 Z3255 127),(R Z5614 u91 91),Z7387⟩,⟨Z2136,Z3774,(R (R Z5955 u68 68) u70 70),Z2136⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u34 Z2144 34),Z3816,(R Z6007 u68 68)⟩,⟨Z459,(R u49 Z2509 49),(R (R Z4867 u72 72) u126 126),Z6591⟩,⟨(R Z1471 u30 30),(R u127 Z2841 127),(R Z5285 u84 84),(R (R Z6764 u68 68) u85 85)⟩,⟨Z1932,(R u63 Z3266 63),(R (R Z5663 u93 93) u102 102),(R Z7458 u85 85)⟩⟩,⟨⟨(R u34 (R u1 Z44 1) 34),(R Z2187 u98 98),Z3875,(R (R Z6084 u70 70) u108 108)⟩,⟨Z689,(R u49 (R u34 Z2544 34) 49),(R (R (R Z5060 u78 78) u84 84) u91 91),(R Z6635 u108 108)⟩,⟨Z1796,(R u49 Z2920 49),(R Z5423 u90 90),(R Z6873 u68 68)⟩,⟨Z2015,Z3455,(R Z5770 u48 48),Z2015⟩⟩,⟨⟨(R u1 Z213 1),Z2326,(R (R (R Z4772 u72 72) u84 84) u93 93),(R Z6152 u108 108)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u113 Z2633 113),(R (R Z5208 u84 84) u90 90),(R (R Z6683 u108 108) u118 118)⟩,⟨Z1826,Z2981,(R (R Z5515 u90 90) u91 91),(R Z6970 u70 70)⟩,⟨Z2049,Z3635,(R (R Z5800 u102 102) u124 124),Z2049⟩⟩,⟨⟨(R Z349 u72 72),(R Z2369 u48 48),(R (R Z4823 u72 72) u90 90),(R (R Z6332 u85 85) u108 108)⟩,⟨(R (R (R Z1176 u85 85) u88 88) u95 95),Z2700,(R (R Z5240 u84 84) u91 91),(R (R Z6715 u68 68) u70 70)⟩,⟨Z1873,(R u63 Z3127 63),(R (R Z5573 u48 48) u90 90),Z7067⟩,⟨(R Z2107 u33 33),Z3725,(R Z5841 u124 124),(R Z2107 u33 33)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u34 Z2151 34),Z3830,(R Z6019 u68 68)⟩,⟨(R u76 Z489 76),(R u49 Z2518 49),(R (R Z4879 u48 48) u72 72),Z6599⟩,⟨(R u113 (R u65 Z1704 65) 113),(R u127 Z2852 127),(R (R Z5299 u48 48) u84 84),(R Z6778 u68 68)⟩,⟨(R u34 Z1936 34),Z3320,(R (R Z5683 u48 48) u93 93),(R (R Z7789 u108 108) u118 118)⟩⟩,⟨⟨(R u1 Z92 1),(R Z2236 u108 108),Z3883,(R (R Z6096 u70 70) u118 118)⟩,⟨(R u15 Z731 15),(R u113 Z2569 113),(R (R Z5088 u78 78) u90 90),(R Z6655 u108 108)⟩,⟨Z1800,(R u113 Z2943 113),(R (R Z5430 u90 90) u126 126),(R (R Z6881 u68 68) u118 118)⟩,⟨Z2025,Z3517,(R Z5779 u48 48),Z2025⟩⟩,⟨⟨Z251,Z2338,(R (R Z4800 u72 72) u91 91),(R Z6163 u118 118)⟩,⟨(R (R (R Z964 u81 81) u84 84) u91 91),Z2652,(R (R Z5221 u84 84) u126 126),Z6691⟩,⟨(R u34 Z1830 34),(R (R (R Z3013 u90 90) u124 124) u126 126),(R Z5544 u90 90),(R Z7013 u70 70)⟩,⟨Z2062,Z3642,(R (R Z5809 u102 102) u124 124),Z2062⟩⟩,⟨⟨(R u24 Z372 24),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z4829 u72 72) u91 91) u102 102),(R Z6348 u85 85)⟩,⟨(R u24 Z1188 24),(R u113 Z2738 113),(R (R (R Z5249 u84 84) u93 93) u102 102),(R (R (R Z6726 u68 68) u70 70) u108 108)⟩,⟨(R Z1896 u33 33),Z3194,(R (R Z5581 u48 48) u90 90),Z7162⟩,⟨Z2115,Z3741,(R Z5850 u124 124),Z2115⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u34 Z2156 34),Z3854,(R Z6027 u68 68)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u113 Z2527 113),(R (R Z4890 u48 48) u72 72),(R Z6612 u108 108)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z2880,(R (R (R Z5309 u48 48) u84 84) u126 126),(R (R Z6792 u68 68) u85 85)⟩,⟨(R u34 Z1943 34),Z3327,(R (R Z5757 u48 48) u102 102),(R Z7817 u118 118)⟩⟩,⟨⟨(R u65 Z129 65),Z2241,(R Z4409 u90 90),(R Z6112 u85 85)⟩,⟨(R u79 Z748 79),(R u49 Z2597 49),(R Z5152 u78 78),Z6664⟩,⟨Z1814,(R u113 Z2953 113),(R Z5451 u93 93),(R (R Z6899 u70 70) u118 118)⟩,⟨Z2030,Z3569,(R (R Z5788 u124 124) u126 126),Z2030⟩⟩,⟨⟨(R Z272 u22 22),Z2345,(R (R (R Z4813 u72 72) u90 90) u91 91),Z6280⟩,⟨(R (R Z969 u81 81) u91 91),Z2668,(R (R (R Z5226 u84 84) u90 90) u102 102),Z6700⟩,⟨(R u34 Z1834 34),(R (R (R Z3017 u90 90) u124 124) u126 126),(R (R Z5552 u90 90) u102 102),(R (R Z7028 u70 70) u108 108)⟩,⟨(R (R Z2079 u72 72) u102 102),Z3684,(R (R Z5815 u102 102) u126 126),(R (R Z2079 u72 72) u102 102)⟩⟩,⟨⟨(R u1 Z426 1),(R u63 (R u15 Z2420 15) 63),(R (R Z4839 u72 72) u93 93),Z6448⟩,⟨Z1235,(R Z2776 u22 22),(R (R Z5255 u84 84) u93 93),(R Z6732 u68 68)⟩,⟨(R Z1919 u102 102),(R u63 Z3247 63),(R (R Z5585 u90 90) u126 126),(R Z7304 u85 85)⟩,⟨Z2133,Z3765,(R (R Z5859 u48 48) u126 126),Z2133⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2181,Z3866,(R (R Z6044 u70 70) u85 85)⟩,⟨(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),(R u113 Z2534 113),(R (R (R Z4900 u48 48) u72 72) u126 126),(R Z6623 u118 118)⟩,⟨(R Z1786 u33 33),(R (R (R Z2909 u88 88) u118 118) u128 128),(R (R Z5418 u90 90) u91 91),(R Z6853 u68 68)⟩,⟨Z2002,Z3378,Z5763,(R Z7847 u108 108)⟩⟩,⟨⟨Z164,(R Z2263 u48 48),(R Z4685 u124 124),Z6140⟩,⟨(R u79 Z755 79),(R u113 Z2622 113),(R (R (R Z5161 u48 48) u78 78) u102 102),(R Z6675 u108 108)⟩,⟨(R u34 Z1821 34),Z2961,(R (R Z5504 u48 48) u124 124),(R Z6924 u70 70)⟩,⟨Z2040,Z3613,(R (R Z5792 u48 48) u102 102),Z2040⟩⟩,⟨⟨(R u79 Z341 79),Z2358,(R (R Z4818 u72 72) u90 90),Z6291⟩,⟨(R u24 Z989 24),(R (R Z2695 u84 84) u124 124),(R (R (R Z5233 u84 84) u90 90) u124 124),Z6708⟩,⟨(R (R Z1865 u98 98) u108 108),(R u127 Z3061 127),(R (R Z5562 u48 48) u90 90),(R (R Z7036 u70 70) u118 118)⟩,⟨Z2095,Z3697,(R Z5828 u48 48),Z2095⟩⟩,⟨⟨(R u65 Z441 65),(R u127 (R u79 Z2446 79) 127),(R (R Z4846 u72 72) u93 93),(R Z6583 u108 108)⟩,⟨(R (R (R Z1310 u18 18) u28 28) u30 30),(R u63 Z2826 63),(R (R Z5276 u84 84) u126 126),(R Z6742 u68 68)⟩,⟨(R u34 Z1925 34),(R u127 Z3257 127),(R (R Z5622 u91 91) u102 102),(R Z7389 u108 108)⟩,⟨(R u34 Z2138 34),Z3793,(R (R Z5956 u68 68) u70 70),(R u34 Z2138 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u34 Z2145 34),Z3817,(R (R Z6011 u68 68) u108 108)⟩,⟨Z466,(R u49 Z2511 49),(R (R (R Z4872 u48 48) u72 72) u102 102),Z6592⟩,⟨(R u63 (R u15 Z1569 15) 63),(R u127 Z2846 127),(R (R Z5291 u84 84) u126 126),(R (R Z6774 u68 68) u108 108)⟩,⟨Z1933,(R u63 Z3269 63),(R Z5665 u93 93),Z7631⟩⟩,⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z2188 u98 98) u108 108),Z3879,(R Z6088 u70 70)⟩,⟨(R Z694 u30 30),(R u49 Z2546 49),(R (R (R Z5061 u78 78) u84 84) u93 93),(R Z6636 u108 108)⟩,⟨Z1797,(R u49 Z2921 49),(R (R Z5427 u48 48) u90 90),(R (R Z6875 u68 68) u108 108)⟩,⟨Z2016,Z3456,(R Z5772 u124 124),Z2016⟩⟩,⟨⟨(R u65 Z233 65),Z2327,(R (R (R Z4782 u72 72) u84 84) u124 124),Z6156⟩,⟨(R u49 (R u1 Z831 1) 49),(R u113 Z2634 113),(R (R Z5209 u84 84) u91 91),(R (R Z6684 u108 108) u118 118)⟩,⟨Z1827,Z2984,(R (R Z5518 u90 90) u91 91),(R Z7006 u70 70)⟩,⟨(R Z2051 u48 48),Z3637,(R (R Z5801 u102 102) u126 126),(R Z2051 u48 48)⟩⟩,⟨⟨(R u24 Z356 24),Z2375,(R (R (R Z4824 u72 72) u90 90) u124 124),(R Z6336 u85 85)⟩,⟨(R (R (R Z1177 u85 85) u88 88) u95 95),(R u49 Z2706 49),(R (R (R Z5243 u48 48) u84 84) u91 91),(R (R (R Z6716 u68 68) u70 70) u85 85)⟩,⟨Z1885,(R u63 Z3128 63),(R Z5574 u90 90),(R Z7081 u85 85)⟩,⟨(R Z2108 u33 33),Z3726,(R Z5843 u48 48),(R Z2108 u33 33)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z2152,Z3831,(R Z6020 u68 68)⟩,⟨(R u76 Z500 76),(R u49 (R Z2524 u33 33) 49),(R (R Z4885 u48 48) u72 72),Z6600⟩,⟨(R u113 (R u65 Z1705 65) 113),Z2859,(R (R Z5303 u48 48) u84 84),(R (R Z6780 u68 68) u85 85)⟩,⟨(R u34 Z1937 34),Z3323,(R Z5690 u93 93),(R (R Z7810 u108 108) u118 118)⟩⟩,⟨⟨(R u1 Z104 1),(R Z2237 u108 108),Z3884,(R Z6099 u70 70)⟩,⟨(R u15 Z732 15),(R u113 (R u82 Z2571 82) 113),(R (R Z5112 u78 78) u90 90),(R Z6656 u108 108)⟩,⟨Z1808,(R u113 Z2946 113),(R (R Z5439 u48 48) u91 91),(R Z6882 u68 68)⟩,⟨Z2027,Z3524,(R Z5783 u48 48),Z2027⟩⟩,⟨⟨Z258,Z2342,(R (R Z4801 u72 72) u93 93),(R Z6164 u118 118)⟩,⟨(R (R (R Z965 u81 81) u84 84) u91 91),Z2664,(R (R (R Z5222 u84 84) u90 90) u91 91),Z6692⟩,⟨(R u34 Z1831 34),(R (R (R Z3014 u90 90) u124 124) u126 126),(R Z5548 u90 90),(R (R Z7014 u70 70) u118 118)⟩,⟨Z2064,Z3644,(R (R Z5811 u48 48) u102 102),Z2064⟩⟩,⟨⟨Z375,(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R Z4831 u72 72) u91 91),Z6420⟩,⟨(R u24 Z1189 24),(R u113 Z2743 113),(R (R Z5250 u84 84) u93 93),(R (R Z6728 u68 68) u70 70)⟩,⟨Z1911,(R Z3200 u30 30),(R (R (R Z5582 u48 48) u90 90) u124 124),(R Z7166 u108 108)⟩,⟨Z2121,Z3746,(R Z5851 u126 126),Z2121⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2168,Z3858,(R Z6031 u70 70)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u113 Z2528 113),(R (R Z4894 u48 48) u72 72),Z6616⟩,⟨(R u34 (R Z1737 u33 33) 34),Z2891,(R (R Z5310 u84 84) u124 124),(R (R Z6816 u68 68) u118 118)⟩,⟨Z1944,Z3352,(R (R Z5759 u102 102) u124 124),Z7839⟩⟩,⟨⟨(R u65 Z130 65),Z2245,(R Z4593 u102 102),Z6120⟩,⟨(R u79 Z750 79),(R u49 Z2598 49),(R (R Z5153 u48 48) u78 78),(R Z6667 u118 118)⟩,⟨Z1817,(R u113 Z2955 113),(R Z5471 u124 124),(R Z6900 u70 70)⟩,⟨Z2031,Z3572,(R Z5789 u102 102),Z2031⟩⟩,⟨⟨(R u15 Z309 15),Z2347,(R (R (R Z4814 u72 72) u90 90) u93 93),Z6284⟩,⟨(R u24 Z976 24),Z2670,(R (R Z5227 u84 84) u90 90),(R Z6703 u118 118)⟩,⟨Z1836,(R u63 Z3024 63),(R (R (R Z5555 u48 48) u90 90) u102 102),(R (R (R Z7029 u70 70) u108 108) u118 118)⟩,⟨(R (R Z2080 u72 72) u102 102),Z3686,(R (R (R Z5816 u102 102) u124 124) u126 126),(R (R Z2080 u72 72) u102 102)⟩⟩,⟨⟨(R u65 Z434 65),(R u63 (R u15 Z2421 15) 63),(R (R (R Z4840 u72 72) u93 93) u102 102),Z6571⟩,⟨Z1236,(R Z2778 u22 22),(R (R (R Z5256 u84 84) u93 93) u124 124),(R (R Z6733 u68 68) u85 85)⟩,⟨(R Z1920 u102 102),(R u127 Z3253 127),(R (R Z5608 u91 91) u102 102),(R Z7330 u118 118)⟩,⟨Z2134,Z3769,(R (R Z5864 u48 48) u124 124),Z2134⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z2183 u98 98) u108 108),Z3868,(R Z6068 u70 70)⟩,⟨(R u15 Z621 15),(R u113 (R Z2540 u81 81) 113),(R (R Z4901 u72 72) u124 124),(R Z6624 u118 118)⟩,⟨(R Z1787 u33 33),(R (R Z2910 u88 88) u128 128),(R (R Z5419 u90 90) u93 93),(R (R Z6854 u68 68) u118 118)⟩,⟨Z2004,Z3380,(R Z5764 u48 48),Z2004⟩⟩,⟨⟨(R Z167 u12 12),(R (R Z2264 u12 12) u48 48),(R (R (R Z4764 u48 48) u72 72) u78 78),Z6147⟩,⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R u113 Z2623 113),(R (R Z5168 u48 48) u78 78),(R Z6676 u108 108)⟩,⟨(R u34 Z1822 34),Z2965,(R (R Z5505 u48 48) u126 126),(R Z6929 u70 70)⟩,⟨Z2042,Z3620,(R Z5796 u102 102),Z2042⟩⟩,⟨⟨(R u79 Z343 79),Z2365,(R (R Z4819 u72 72) u90 90),Z6292⟩,⟨(R Z1046 u22 22),(R (R Z2697 u84 84) u124 124),(R (R (R Z5234 u84 84) u90 90) u126 126),(R Z6711 u118 118)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),Z3085,(R Z5563 u90 90),Z7062⟩,⟨Z2096,Z3699,(R (R Z5833 u48 48) u124 124),Z2096⟩⟩,⟨⟨(R u65 Z447 65),(R u127 (R u79 Z2447 79) 127),(R Z4863 u72 72),(R Z6584 u108 108)⟩,⟨(R (R (R Z1314 u18 18) u28 28) u30 30),(R u127 Z2834 127),(R (R Z5279 u84 84) u102 102),(R Z6745 u68 68)⟩,⟨(R u34 Z1929 34),(R u127 Z3260 127),(R (R Z5628 u48 48) u91 91),(R Z7395 u118 118)⟩,⟨Z2139,Z3794,(R Z5995 u68 68),Z2139⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11521 ok11521)
