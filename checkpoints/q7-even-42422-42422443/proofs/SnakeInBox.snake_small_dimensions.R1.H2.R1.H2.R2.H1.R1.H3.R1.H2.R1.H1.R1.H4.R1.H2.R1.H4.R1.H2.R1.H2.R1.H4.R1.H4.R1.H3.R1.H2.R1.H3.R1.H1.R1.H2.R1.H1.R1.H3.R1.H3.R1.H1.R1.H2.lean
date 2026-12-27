import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s26328 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113260637044764) (lf 57349) (lf 57349)) (node (lf 1053944579064422562) (lf 918836583665713180) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 61028197556295) (lf 860288695038050342) (lf 61028197556295) (lf 61028197556295)) (node (lf 16711884985) (lf 7969885243834116915238) (lf 16711884985) (lf 16711884985))) (node (node (lf 9597722763) (lf 963877534318641198) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025331) (lf 1117004865827602472) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777879) (lf 101164465455116) (lf 1777879) (lf 1777879)) (node (lf 1056833) (lf 7453376426261984362564) (lf 1056833) (lf 1056833))) (node (node (lf 14161207443) (lf 138551552344128) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109995) (lf 6863008549512073887796) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443547845) (lf 7305658332095684329492) (lf 16443547845) (lf 16443547845)) (lf 3391803)) (node (node (lf 10478020865789331144716) (lf 7600869285471334072336) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1026932878448541828) (lf 131948912214080) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577896691) (lf 11946033202) (lf 16577896691) (lf 16577896691)) (lf 3309933))) (node (node (node (lf 1335431) (lf 10939269160) (lf 1335431) (lf 1335431)) (node (lf 11745452175) (lf 1117005965339246620) (lf 11745452175) (lf 11745452175)) (node (lf 50033618231379) (lf 122609640243282) (lf 50033618231379) (lf 50033618231379)) (node (lf 2072701) (lf 9002893911361545863218) (lf 2072701) (lf 2072701))) (node (node (lf 81000833945388945089052676) (lf 981883685752750132) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 30239992635415) (lf 1116988373152940076) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675210) (lf 7969822179145682452492) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211529) (lf 7969939303522319876164) (lf 3211529) (lf 3211529))) (node (node (lf 3691175955) (lf 1117005970372755534) (lf 3691175955) (lf 3691175955)) (node (lf 33539064438813) (lf 8855355988668131672116) (lf 33539064438813) (lf 33539064438813)) (node (lf 1974501) (lf 990895282047123476) (lf 1974501) (lf 1974501)) (lf 3293509)) (node (node (lf 1564823) (lf 1134986279256588304) (lf 1564823) (lf 1564823)) (node (lf 1613961) (lf 9150566958536455831630) (lf 1613961) (lf 1613961)) (node (lf 66528306045013) (lf 107764756545596) (lf 66528306045013) (lf 66528306045013)) (lf 3539321))) (node (node (node (lf 10000343173) (lf 107214463729708) (lf 10000343173) (lf 10000343173)) (node (lf 32439284441139) (lf 119852807585832) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158293) (lf 101164197019656) (lf 64327135158293) (lf 64327135158293)) (node (lf 1139548161054572732) (lf 945857082321141816) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 9731956871) (lf 981891933365026870) (lf 9731956871) (lf 9731956871)) (node (lf 1515577) (lf 102260219002924) (lf 1515577) (lf 1515577)) (node (lf 193522637144144) (lf 7453376395475658784780) (lf 193522637144144) (lf 193522637144144)) (node (lf 3473693) (lf 972888576092667978) (lf 3473693) (lf 3473693))) (node (node (lf 12416376969) (lf 1135026965952036954) (lf 12416376969) (lf 12416376969)) (node (lf 138551150198964) (lf 837769590544482358) (lf 138551150198964) (lf 138551150198964)) (node (lf 68727060930605) (lf 9002956945263654748180) (lf 68727060930605) (lf 68727060930605)) (lf 3211601)) (node (node (lf 1368227) (lf 2953117724) (lf 1368227) (lf 1368227)) (node (lf 129206509461643) (lf 1099000914021089292) (lf 129206509461643) (lf 129206509461643)) (node (lf 1135043461982748852) (lf 111063962566726) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 89619861569552))) (node (node (node (lf 1122313) (lf 131952334995500) (lf 1122313) (lf 1122313)) (node (lf 8929061900174174208146) (lf 102258876825640) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804250415255) (lf 7969822176946659196936) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023663) (lf 7969876248729490063420) (lf 2023663) (lf 2023663))) (node (node (lf 10805715085) (lf 1080971125435793466) (lf 10805715085) (lf 10805715085)) (node (lf 16711622839) (lf 113255335444524) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 91269397528596) (lf 1925351) (lf 1925351)) (node (lf 3457325) (lf 990910679370891346) (lf 3457325) (lf 3457325))) (node (node (lf 972878685320413320) (lf 819734300642836496) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1597507) (lf 1116994970222854202) (lf 1597507) (lf 1597507)) (node (lf 16175194319) (lf 101166478721066) (lf 16175194319) (lf 16175194319)) (lf 3318163)) (node (node (lf 8486322024707295297670) (lf 119852807585820) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162573) (lf 14966882372) (lf 59928820162573) (lf 59928820162573)) (node (lf 66528305946681) (lf 118761349382226) (lf 66528305946681) (lf 66528305946681)) (lf 1116982327450206224)))) (node (node (node (node (lf 548869) (lf 117660831105052) (lf 548869) (lf 548869)) (node (lf 33538124898317) (lf 112155286831132) (lf 33538124898317) (lf 33538124898317)) (node (lf 999912930287337614) (lf 122607492530226) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389615675) (lf 6936804527508742930474) (lf 8389615675) (lf 8389615675))) (node (node (lf 11476787339) (lf 1080971124630487086) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447573) (lf 117653516222504) (lf 103916265447573) (lf 103916265447573)) (node (lf 67626072694859) (lf 9395896332) (lf 67626072694859) (lf 67626072694859)) (node (lf 141304157634800) (lf 9002902928456405270596) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 7748434236364146507923) (lf 981896882039767116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029098) (lf 837768491032854580) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2023655) (lf 7231925398996240449556) (lf 2023655) (lf 2023655)) (lf 3350935)) (node (node (lf 221207) (lf 9297969740255699828752) (lf 221207) (lf 221207)) (node (lf 12027664488512300269574) (lf 927853679062138956) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577880275) (lf 11946262578) (lf 16577880275) (lf 16577880275)) (lf 3482023))) (node (node (node (lf 1597579) (lf 10939433000) (lf 1597579) (lf 1597579)) (node (lf 16040452239) (lf 138546787287068) (lf 16040452239) (lf 16040452239)) (node (lf 120410953375891) (lf 134155384815724) (lf 120410953375891) (lf 120410953375891)) (node (lf 14020102025499227619388) (lf 990895284463042616) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 112709673787525) (lf 1135014320561684532) (lf 112709673787525) (lf 112709673787525)) (node (lf 135802102669491) (lf 918833285130780716) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 7231970430594467725324) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 990910678431367236) (lf 3326217) (lf 3326217))) (node (node (lf 1237139) (lf 117660831105108) (lf 1237139) (lf 1237139)) (node (lf 35738221977629) (lf 8855364995867386429492) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925227) (lf 7748515297854340235284) (lf 1925227) (lf 1925227)) (lf 3227975)) (node (node (lf 8191210140627507527822) (lf 9150503874056812068880) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033081294923) (lf 1117012562409111636) (lf 50033081294923) (lf 50033081294923)) (node (lf 112434676557187077582389300) (lf 118759872987196) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3391869))) (node (node (node (lf 882786900221427845) (lf 107214866432044) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 92487031319405306755432466) (lf 918829986595848232) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135043605) (lf 111059801817096) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007735) (lf 7969939296925250109496) (lf 1007735) (lf 1007735))) (node (node (lf 13892706443) (lf 1135014320695902262) (lf 13892706443) (lf 13892706443)) (node (lf 35737953558569) (lf 113254932676652) (lf 35737953558569) (lf 35737953558569)) (node (lf 1585337443484827680) (lf 7748542315054057996300) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3440927) (lf 990907380299087946) (lf 3440927) (lf 3440927))) (node (node (lf 14563942549) (lf 1135043458626453624) (lf 14563942549) (lf 14563942549)) (node (lf 532543) (lf 9297996782744185028662) (lf 532543) (lf 532543)) (node (lf 110016382146554406048989228) (lf 97867675353126) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3162451)) (node (node (lf 30239724216359) (lf 113254932480028) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634004080183119200394) (lf 12819152934) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986667575) (lf 13288439878) (lf 7986667575) (lf 7986667575)) (lf 89619861700624))) (node (node (node (lf 1188972292462395396) (lf 138549404860460) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 31339638579221) (lf 112155286831144) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571270) (lf 9002893888271801679880) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1958079) (lf 990902981312987196) (lf 1958079) (lf 1958079))) (node (node (lf 1812111379) (lf 112163272884288) (lf 1812111379) (lf 1812111379)) (node (lf 33539064487979) (lf 1135020364117164076) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990891) (lf 103364025614356) (lf 1990891) (lf 1990891)) (lf 3522863)) (node (node (lf 6107389979) (lf 927820693310341136) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 1135009369000935482) (lf 680003) (lf 680003)) (node (lf 16040911055) (lf 111062083518506) (lf 16040911055) (lf 16040911055)) (lf 3473761)) (node (node (lf 1400875) (lf 95661806960668) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1564752) (lf 112713566560397) (lf 112713566560397)) (node (lf 13872496543863466033208) (lf 14765719640) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 13086556188)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136352529055772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351112876580225036) (lf 136347495432220) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 5436465229) (lf 1004418178912763974) (lf 5436465229) (lf 5436465229)) (node (lf 16980599019) (lf 7231970447087142141994) (lf 16980599019) (lf 16980599019))) (node (node (lf 13624500363) (lf 819754099167117364) (lf 13624500363) (lf 13624500363)) (node (lf 846777897163571348) (lf 1117010363385823272) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 121510733439179) (lf 9396125708) (lf 121510733439179) (lf 121510733439179)) (node (lf 3219847) (lf 990902981849858116) (lf 3219847) (lf 3219847))) (node (node (lf 10182981059645553156114) (lf 113262784577614) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1548349) (lf 918833285130879028) (lf 1548349) (lf 1548349)) (node (lf 16040911015) (lf 7748461254658811691028) (lf 16040911015) (lf 16040911015)) (lf 3473729)) (node (node (lf 1319055) (lf 837748701165731856) (lf 1319055) (lf 1319055)) (node (lf 13893165191) (lf 1080976068271833164) (lf 13893165191) (lf 13893165191)) (node (lf 16309182643) (lf 108863999754296) (lf 16309182643) (lf 16309182643)) (lf 3277173))) (node (node (node (lf 1089541) (lf 119857706909736) (lf 1089541) (lf 1089541)) (node (lf 16174669969) (lf 98959536521256) (lf 16174669969) (lf 16174669969)) (node (lf 1089988771729391762) (lf 7231790284410349322248) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139105067049149) (lf 7748515317645549535288) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 112159850864778) (lf 107214598045750) (lf 112159850864778) (lf 112159850864778)) (node (lf 100617327796375) (lf 1135006070465789996) (lf 100617327796375) (lf 100617327796375)) (node (lf 16913244378) (lf 7305793435686459179020) (lf 16913244378) (lf 16913244378)) (node (lf 3457297) (lf 1098999268511744068) (lf 3457297) (lf 3457297))) (node (node (lf 12282159251) (lf 136352529055828) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311901) (lf 981883680853753908) (lf 68723839311901) (lf 68723839311901)) (node (lf 7181262891) (lf 7748524305053594992660) (lf 7181262891) (lf 7181262891)) (lf 3162443)) (node (node (lf 270365) (lf 8855364976076177129488) (lf 270365) (lf 270365)) (node (lf 99740291233316286277107722) (lf 9298276037806919712880) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136905641320629) (lf 108864805060676) (lf 136905641320629) (lf 136905641320629)) (lf 3539325))) (node (node (node (lf 4765048839) (lf 113260637044780) (lf 4765048839) (lf 4765048839)) (node (lf 133602945179827) (lf 927840484519739432) (lf 133602945179827) (lf 133602945179827)) (node (lf 1761367) (lf 14765064200) (lf 1761367) (lf 1761367)) (node (lf 2105591) (lf 972878681830260792) (lf 2105591) (lf 2105591))) (node (node (lf 7600842263877932630150) (lf 927843788759089210) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524816023605) (lf 131948912050220) (lf 66524816023605) (lf 66524816023605)) (node (lf 942183) (lf 120955674951692) (lf 942183) (lf 942183)) (node (lf 3162407) (lf 120960372588624) (lf 3162407) (lf 3162407))) (node (node (lf 12416458889) (lf 79169132396560) (lf 12416458889) (lf 12416458889)) (node (lf 1564859) (lf 1116992771199598646) (lf 1564859) (lf 1564859)) (node (lf 1957999) (lf 108862791794726) (lf 1957999) (lf 1957999)) (lf 3424597)) (node (node (lf 56628540137479) (lf 98959536521244) (lf 56628540137479) (lf 56628540137479)) (node (lf 44535388921925) (lf 12819251250) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577880247) (lf 118760812511306) (lf 16577880247) (lf 16577880247)) (lf 878304191582781456))) (node (node (node (lf 1122439) (lf 837765199141748782) (lf 1122439) (lf 1122439)) (node (lf 64324987412501) (lf 119852807749672) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798001593970114710) (lf 9002956938666584981512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658067569) (lf 1098981670956695612) (lf 8658067569) (lf 8658067569))) (node (node (lf 5570224147) (lf 13086916672) (lf 5570224147) (lf 5570224147)) (node (lf 94905178124558541550600218) (lf 138546787287084) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990819) (lf 9932767252) (lf 1990819) (lf 1990819)) (lf 3309875)) (node (node (lf 14698111115) (lf 1116971880478474256) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 1080976068271767616) (lf 1728707) (lf 1728707)) (node (lf 13577380161132323242064) (lf 14765342762) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3162467)) (node (node (lf 58827831894059) (lf 1116991671687872540) (lf 58827831894059) (lf 58827831894059)) (node (lf 990904631520952460) (lf 14497079384) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130745) (lf 16376365172) (lf 16712130745) (lf 16712130745)) (lf 107214061027356)))) (node (node (node (node (lf 1335429) (lf 107214061027368) (lf 1335429) (lf 1335429)) (node (lf 61026049810471) (lf 963882476215304220) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436448785) (lf 1099000918181838922) (lf 5436448785) (lf 5436448785)) (node (lf 16846315707) (lf 7231952437086679138354) (lf 16846315707) (lf 16846315707))) (node (node (lf 24740957921293) (lf 107214463828020) (lf 24740957921293) (lf 24740957921293)) (node (lf 1098981675319574676) (lf 837765192095219756) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 121510733373595) (lf 7231889365801174908940) (lf 121510733373595) (lf 121510733373595)) (node (lf 3285391) (lf 972885277557784644) (lf 3285391) (lf 3285391))) (node (node (lf 12147925139) (lf 981897981551394894) (lf 12147925139) (lf 12147925139)) (node (lf 68723839311931) (lf 1116991671687970868) (lf 68723839311931) (lf 68723839311931)) (node (lf 16712081639) (lf 7231970434992514236436) (lf 16712081639) (lf 16712081639)) (lf 3178821)) (node (node (lf 1269903) (lf 79170474868752) (lf 1269903) (lf 1269903)) (node (lf 13356277897) (lf 9298276018015710412876) (lf 13356277897) (lf 13356277897)) (node (lf 66528306159701) (lf 118759604551736) (lf 66528306159701) (lf 66528306159701)) (lf 3375481))) (node (node (node (lf 1409392645) (lf 138549404860456) (lf 1409392645) (lf 1409392645)) (node (lf 16107552912) (lf 112155286667304) (lf 16107552912) (lf 16107552912)) (node (lf 64327403610195) (lf 9002677715489687502856) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104664395965) (lf 9002893914660080746552) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3154255887) (lf 107214598209590) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925158) (lf 100061195714604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 7969876222341210996748) (lf 1827031) (lf 1827031)) (node (lf 3293461) (lf 1098987168514834502) (lf 3293461) (lf 3293461))) (node (node (lf 14429905047) (lf 1117010368419266646) (lf 14429905047) (lf 14429905047)) (node (lf 68723570745373) (lf 9150548929844295155764) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846250155) (lf 120956211822612) (lf 16846250155) (lf 16846250155)) (lf 3359055)) (node (node (lf 1319057) (lf 1116971880478834704) (lf 1319057) (lf 1319057)) (node (lf 129207314784459) (lf 14966390792) (lf 129207314784459) (lf 129207314784459)) (node (lf 1135043461982863588) (lf 118760409858116) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3506559))) (node (node (node (lf 11208417415) (lf 117658683621420) (lf 11208417415) (lf 11208417415)) (node (lf 133603213598867) (lf 918834384642424872) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104419557713788950) (lf 7748434226463977652232) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056439) (lf 1098979471933669432) (lf 2056439) (lf 2056439))) (node (node (lf 10035389081661512728584) (lf 963877535123947578) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11511308769138242404404) (lf 112155823800364) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1925349) (lf 9002956940865608237068) (lf 1925349) (lf 1925349)) (node (lf 3162411) (lf 1098997064119550032) (lf 3162411) (lf 3162411))) (node (node (lf 972865490509791368) (lf 1116971880478375952) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11806492703664705601592) (lf 1080963973643927606) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449927759) (lf 118758396592166) (lf 7449927759) (lf 7449927759)) (lf 3277145)) (node (node (lf 100617059360903) (lf 112155286667292) (lf 100617059360903) (lf 100617059360903)) (node (lf 42336231399437) (lf 12819333180) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150697582724241866934) (lf 14496235600) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 89619862028304))) (node (node (node (lf 1812045835) (lf 927837191689322542) (lf 1812045835) (lf 1812045835)) (node (lf 64325524299797) (lf 112155823800360) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120901719) (lf 7748299120674179547148) (lf 8120901719) (lf 8120901719)) (node (lf 1056889) (lf 9002983988851651575868) (lf 1056889) (lf 1056889))) (node (node (lf 10403094675) (lf 131954482479168) (lf 10403094675) (lf 10403094675)) (node (lf 103916399583387) (lf 1135043453861691436) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315693637) (lf 9932996628) (lf 7315693637) (lf 7315693637)) (lf 3424567)) (node (node (lf 85835946946058649289785356) (lf 79170474704912) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11953940561512599404548) (lf 1080977167783411776) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990771) (lf 103366038880306) (lf 1990771) (lf 1990771)) (lf 3342691)) (node (node (lf 102816082649227) (lf 918834384642424860) (lf 102816082649227) (lf 102816082649227)) (node (lf 1695823) (lf 1564780) (lf 1695823) (lf 1695823)) (node (lf 16712114361) (lf 7305757421183091310630) (lf 16712114361) (lf 16712114361)) (lf 107214866432028))))) (node (node (node (node (node (lf 90117) (lf 113262784528412) (lf 90117) (lf 90117)) (node (lf 1053937981793255562) (lf 102260219002908) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12322920481182758551566) (lf 1099000915765919782) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9445854497302812229816) (lf 972868784883367974) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10403029131) (lf 981880387217866798) (lf 10403029131) (lf 10403029131)) (node (lf 103915996995733) (lf 113255335444520) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711885015) (lf 103363488743436) (lf 16711885015) (lf 16711885015)) (node (lf 17249050873) (lf 891820483728162884) (lf 17249050873) (lf 17249050873))) (node (node (lf 12013756563) (lf 927853684363739212) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109979) (lf 819754092523339828) (lf 138001260109979) (lf 138001260109979)) (node (lf 7449927719) (lf 7748380189865518874644) (lf 7449927719) (lf 7449927719)) (lf 3473723)) (node (node (lf 10478020867438799912972) (lf 810727103401459728) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1630279) (lf 136347495596096) (lf 1630279) (lf 1630279)) (node (lf 16846332147) (lf 115460666966066) (lf 16846332147) (lf 16846332147)) (lf 3342701))) (node (node (node (lf 1597575) (lf 112161125400616) (lf 1597575) (lf 1597575)) (node (lf 16040452267) (lf 117653516222492) (lf 16040452267) (lf 16040452267)) (node (lf 102158438002440724053245970) (lf 1098993770618060882) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727732019261) (lf 945853783786258482) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 81000834017446539126980612) (lf 981891933230809140) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93696104730989123407855638) (lf 819754091852234796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 990893082486964236) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3227913) (lf 990907379896434756) (lf 3227913) (lf 3227913))) (node (node (lf 5838659603) (lf 1135020366734786638) (lf 5838659603) (lf 5838659603)) (node (lf 68723570860077) (lf 9150503893848021368884) (lf 68723570860077) (lf 68723570860077)) (node (lf 2040037) (lf 846758101054357524) (lf 2040037) (lf 2040037)) (lf 3342661)) (node (node (lf 1826967) (lf 7600977371862391160848) (lf 1826967) (lf 1826967)) (node (lf 1777801) (lf 981902372551442516) (lf 1777801) (lf 1777801)) (node (lf 66528305913909) (lf 108864268189756) (lf 66528305913909) (lf 66528305913909)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 100066497314860) (lf 10000375941) (lf 10000375941)) (node (lf 30240126951443) (lf 131948911886376) (lf 30240126951443) (lf 30240126951443)) (node (lf 64327403610181) (lf 103363220307976) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153060609204125884) (lf 972878680488017976) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 11745239183) (lf 1080971125167358006) (lf 11745239183) (lf 11745239183)) (node (lf 35737953558581) (lf 1116994970222805036) (lf 35737953558581) (lf 35737953558581)) (node (lf 193519952724000) (lf 7969885229540465754124) (lf 193519952724000) (lf 193519952724000)) (node (lf 3490077) (lf 120959835701322) (lf 3490077) (lf 3490077))) (node (node (lf 14564139159) (lf 1117024662070427760) (lf 14564139159) (lf 14564139159)) (node (lf 16912982202) (lf 7527109351664846848054) (lf 16912982202) (lf 16912982202)) (node (lf 62129722466349) (lf 990910675210141716) (lf 62129722466349) (lf 62129722466349)) (lf 3244369)) (node (node (lf 1400995) (lf 100059182333980) (lf 1400995) (lf 1400995)) (node (lf 129207314768011) (lf 12819005460) (lf 129207314768011) (lf 129207314768011)) (node (lf 2023543) (lf 13288210502) (lf 2023543) (lf 2023543)) (lf 107212047613968))) (node (node (node (lf 9740061023700435124228) (lf 131954482479148) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8929061901273685835922) (lf 918836583665713192) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 9002839845076273135624) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023647) (lf 990899682778054716) (lf 2023647) (lf 2023647))) (node (node (lf 720655664502898824) (lf 1135009371618508858) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16711622837) (lf 963883575726948396) (lf 16711622837) (lf 16711622837)) (node (lf 1990887) (lf 93468420816916) (lf 1990887) (lf 1990887)) (node (lf 3359023) (lf 1098999269451268178) (lf 3359023) (lf 3359023))) (node (node (lf 1269787) (lf 837748699420753936) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 1135009369000771642) (lf 565315) (lf 565315)) (node (lf 16175194287) (lf 103365502009386) (lf 16175194287) (lf 16175194287)) (lf 3375457)) (node (node (lf 31338833174537) (lf 131948911886364) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551661581) (lf 14966898758) (lf 59928551661581) (lf 59928551661581)) (node (lf 13872528070710259515480) (lf 14765670482) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 1134996725959720976)))) (node (node (node (node (lf 90119) (lf 119859854393372) (lf 90119) (lf 90119)) (node (lf 59927477723179) (lf 113254932676636) (lf 59927477723179) (lf 59927477723179)) (node (lf 1071978770998050958) (lf 1099000916571226162) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255332443) (lf 7969822195638356869162) (lf 8255332443) (lf 8255332443))) (node (node (lf 13624270987) (lf 1116988376039227438) (lf 13624270987) (lf 13624270987)) (node (lf 134702859493557) (lf 131948912214056) (lf 134702859493557) (lf 134702859493557)) (node (lf 1558295504352788506) (lf 115458116829196) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162371) (lf 909834882237677636) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 1080976071694614604) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 837768492375031860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892551) (lf 7748434233061047418900) (lf 1892551) (lf 1892551)) (lf 3375425)) (node (node (lf 10551816850932691550222) (lf 819734301314039824) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 12027736546106338197510) (lf 8855365009061525962828) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577880243) (lf 134152364916786) (lf 16577880243) (lf 16577880243)) (lf 3506545))) (node (node (node (lf 1335443) (lf 13086916648) (lf 1335443) (lf 1335443)) (node (lf 131403384971431) (lf 1117010363385823260) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361344659) (lf 76974940848136) (lf 133605361344659) (lf 133605361344659)) (node (lf 14020102025499227553852) (lf 846777892263657528) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 79174300680324) (lf 837769597188259894) (lf 79174300680324) (lf 79174300680324)) (node (lf 101717107859607) (lf 98961684070444) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766861) (lf 7748479264659274694668) (lf 139103053766861) (lf 139103053766861)) (node (lf 3178765) (lf 972885278900027460) (lf 3178765) (lf 3178765))) (node (node (lf 1237127) (lf 119859854393428) (lf 1237127) (lf 1237127)) (node (lf 68723839311925) (lf 9150512901047276126260) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315742795) (lf 7969876226739257507860) (lf 7315742795) (lf 7315742795)) (lf 3260743)) (node (node (lf 1318945) (lf 927820693713305616) (lf 1318945) (lf 1318945)) (node (lf 58829979639883) (lf 1117024657037197396) (lf 58829979639883) (lf 58829979639883)) (node (lf 112434528969722038816768052) (lf 14765490236) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3416479))) (node (node (node (lf 1105927) (lf 10939269164) (lf 1105927) (lf 1105927)) (node (lf 92487031319406406267060242) (lf 819754091852234792) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12544182333624451366932) (lf 9127460872) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 974959) (lf 990907379091128376) (lf 974959) (lf 974959))) (node (node (lf 11745222791) (lf 102265520652346) (lf 11745222791) (lf 11745222791)) (node (lf 66524816023607) (lf 5637668908) (lf 66524816023607) (lf 66524816023607)) (node (lf 843877) (lf 7969903243938975268876) (lf 843877) (lf 843877)) (node (lf 3473695) (lf 945866979670638666) (lf 3473695) (lf 3473695))) (node (node (lf 12416360585) (lf 79167521783824) (lf 12416360585) (lf 12416360585)) (node (lf 516155) (lf 918834384642506806) (lf 516155) (lf 516155)) (node (lf 110016824881924623630434348) (lf 101166210285606) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3227987)) (node (node (lf 56628003282983) (lf 5637472284) (lf 56628003282983) (lf 56628003282983)) (node (lf 8634058123378647646346) (lf 14966636582) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712130775) (lf 134153707094086) (lf 16712130775) (lf 16712130775)) (lf 878297594512916496))) (node (node (node (lf 1188972292932182022) (lf 810743601377476654) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 64325255864371) (lf 113254932676648) (lf 64325255864371) (lf 64325255864371)) (node (lf 8191327264458147414166) (lf 945830694042075144) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445859000902036996286) (lf 945859281344397372) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3422724115) (lf 113260637044800) (lf 3422724115) (lf 3422724115)) (node (lf 32439015923739) (lf 117653516222508) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925315) (lf 107762072190996) (lf 1925315) (lf 1925315)) (lf 3162419)) (node (node (lf 12550627475) (lf 79170474672144) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 9298276008120105762874) (lf 1614019) (lf 1614019)) (node (lf 16040911023) (lf 11409162282) (lf 16040911023) (lf 16040911023)) (lf 3490145)) (node (node (lf 32438747504683) (lf 837768490630152220) (lf 32438747504683) (lf 32438747504683)) (node (lf 121509793849485) (lf 1826896) (lf 121509793849485) (lf 121509793849485)) (node (lf 13872528070710259286072) (lf 14496399448) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 10939105308)))) (node (node (node (node (lf 1106053) (lf 138549404860444) (lf 1106053) (lf 1106053)) (node (lf 1351139265865949196) (lf 138546787123228) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 7583965263) (lf 1099000917913403462) (lf 7583965263) (lf 7583965263)) (node (lf 16980599003) (lf 990895283523518506) (lf 16980599003) (lf 16980599003))) (node (node (lf 7453250302387237781643) (lf 878301994975412276) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098981675520925874) (lf 1117012562409111592) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 138003542139091) (lf 134149814779916) (lf 138003542139091) (lf 138003542139091)) (node (lf 3227907) (lf 909834884116725828) (lf 3227907) (lf 3227907))) (node (node (lf 10182981059645083369476) (lf 963883580894396494) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35738222026805) (lf 927840484519837748) (lf 35738222026805) (lf 35738222026805)) (node (lf 16577781959) (lf 990893083023835156) (lf 16577781959) (lf 16577781959)) (lf 3506497)) (node (node (lf 1564833) (lf 9150422809263519252496) (lf 1564833) (lf 1564833)) (node (lf 14430036103) (lf 1117004865827668044) (lf 14430036103) (lf 14430036103)) (node (lf 9224480056519836713138) (lf 111063023042616) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3309941))) (node (node (node (lf 872488965) (lf 119859854393384) (lf 872488965) (lf 872488965)) (node (lf 1425552) (lf 100059182366760) (lf 1425552) (lf 1425552)) (node (lf 1089990970752647314) (lf 7453151213295266594824) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141304224719069) (lf 7969876246530466807864) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 112159649513604) (lf 918841538581725238) (lf 112159649513604) (lf 112159649513604)) (node (lf 135801968418983) (lf 837769590141796396) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553297944780) (lf 7453367388276404027404) (lf 138553297944780) (lf 138553297944780)) (node (lf 3490065) (lf 909835983628353606) (lf 3490065) (lf 3490065))) (node (node (lf 14429642899) (lf 138551552344148) (lf 14429642899) (lf 14429642899)) (node (lf 33538661785629) (lf 1080962874132299828) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040943819) (lf 7748542319452104507412) (lf 16040943819) (lf 16040943819)) (lf 3195211)) (node (node (lf 4362346513) (lf 9150512881256066826256) (lf 4362346513) (lf 4362346513)) (node (lf 120410416455883) (lf 1826879) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104664576181) (lf 111063828348996) (lf 139104664576181) (lf 139104664576181)) (lf 3359103))) (node (node (node (lf 11208302727) (lf 113262784528428) (lf 11208302727) (lf 11208302727)) (node (lf 102816485367955) (lf 1116991671687872552) (lf 102816485367955) (lf 102816485367955)) (node (lf 48934106587207) (lf 9127690248) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105583) (lf 9002983986652628320312) (lf 2105583) (lf 2105583))) (node (node (lf 1187857) (lf 927848738104918074) (lf 1187857) (lf 1187857)) (node (lf 66524279119913) (lf 136347495432236) (lf 66524279119913) (lf 66524279119913)) (node (lf 942187) (lf 76973062357004) (lf 942187) (lf 942187)) (node (lf 3309863) (lf 115455969345616) (lf 3309863) (lf 3309863))) (node (node (lf 14564139169) (lf 918813493921284112) (lf 14564139169) (lf 14564139169)) (node (lf 1564855) (lf 9150503894947532996662) (lf 1564855) (lf 1564855)) (node (lf 7584211023) (lf 111061815083046) (lf 7584211023) (lf 7584211023)) (lf 3359063)) (node (node (lf 88858040197222780681601030) (lf 100059182366748) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162635) (lf 14966734898) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577781975) (lf 13556875338) (lf 16577781975) (lf 16577781975)) (lf 89619861864464))) (node (node (node (lf 1122437) (lf 95668450885678) (lf 1122437) (lf 1122437)) (node (lf 33538930286613) (lf 136347495432232) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777753) (lf 81373255860236) (lf 1777753) (lf 1777753)) (node (lf 1056893) (lf 990907379359563836) (lf 1056893) (lf 1056893))) (node (node (lf 5570256915) (lf 117660831105088) (lf 5570256915) (lf 5570256915)) (node (lf 103916399648939) (lf 1117010363385823276) (lf 103916399648939) (lf 103916399648939)) (node (lf 8929278100447367282850) (lf 115458653700116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326259)) (node (node (lf 14698373275) (lf 837748699420786704) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 1117004865827602496) (lf 1613893) (lf 1613893)) (node (lf 1657395039200723024) (lf 11409391658) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3228003)) (node (node (lf 90068884478223274941366282) (lf 1135006070465789980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713499443340) (lf 14967046232) (lf 112713499443340) (lf 112713499443340)) (node (lf 136905775325369) (lf 16375513196) (lf 136905775325369) (lf 136905775325369)) (lf 98966985670684)))) (node (node (node (node (lf 1597573) (lf 107214463729704) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594852366) (lf 1080976068271767580) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583965201) (lf 122609640030288) (lf 7583965201) (lf 7583965201)) (node (lf 16846250203) (lf 7748479285549995622450) (lf 16846250203) (lf 16846250203))) (node (node (lf 42333143965709) (lf 927840490224205876) (lf 42333143965709) (lf 42333143965709)) (node (lf 1098981675520925844) (lf 95661806960684) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 120410684874907) (lf 6936804511016068513804) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293443) (lf 120959433048132) (lf 3293443) (lf 3293443))) (node (node (lf 12147925125) (lf 1080977171206242382) (lf 12147925125) (lf 12147925125)) (node (lf 33539064504365) (lf 1135006070465888308) (lf 33539064504365) (lf 33539064504365)) (node (lf 1974503) (lf 846758099175309332) (lf 1974503) (lf 1974503)) (lf 3195205)) (node (node (lf 1564827) (lf 963849490866372624) (lf 1564827) (lf 1564827)) (node (lf 1777863) (lf 963883575726997582) (lf 1777863) (lf 1777863)) (node (lf 68727597867109) (lf 14765457464) (lf 68727597867109) (lf 68727597867109)) (lf 3424633))) (node (node (node (lf 4630618117) (lf 138551552344104) (lf 4630618117) (lf 4630618117)) (node (lf 16107552912) (lf 113254932512808) (lf 16107552912) (lf 16107552912)) (node (lf 48933972369429) (lf 91268592222216) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153060609606975708) (lf 909828285167910968) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5301739535) (lf 963870386754863158) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925142) (lf 1116992771199516716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 990899679556829196) (lf 1827023) (lf 1827023)) (node (lf 3326229) (lf 990907380030652486) (lf 3326229) (lf 3326229))) (node (node (lf 10134659209) (lf 1135024766928781398) (lf 10134659209) (lf 10134659209)) (node (lf 139100906021045) (lf 9150566944242804670516) (lf 139100906021045) (lf 139100906021045)) (node (lf 15772246187) (lf 81371108868116) (lf 15772246187) (lf 15772246187)) (lf 3408207)) (node (node (lf 319523) (lf 1134986279256752144) (lf 319523) (lf 319523)) (node (lf 129206375243915) (lf 12818939916) (lf 129206375243915) (lf 129206375243915)) (node (lf 1135043461982863540) (lf 14765555780) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3539327))) (node (node (node (lf 13355901063) (lf 117660831105068) (lf 13355901063) (lf 13355901063)) (node (lf 6863008549520194945170) (lf 927841584031383592) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104419557713690646) (lf 9002812823478508863496) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2056431) (lf 7305793462074738245692) (lf 2056431) (lf 2056431))) (node (node (lf 10035389081661512712200) (lf 981886984287633466) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 11511308765289750364200) (lf 963882476215304236) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1990885) (lf 990910674673270796) (lf 1990885) (lf 1990885)) (node (lf 3244331) (lf 14764834896) (lf 3244331) (lf 3244331))) (node (node (lf 972878685320429716) (lf 1134986279256293392) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 96718788228421268288241696) (lf 1116992771199762486) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449731119) (lf 14765309990) (lf 7449731119) (lf 7449731119)) (lf 3359067)) (node (node (lf 1035927981531652258) (lf 113254932512796) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59928551710733) (lf 14966816828) (lf 59928551710733) (lf 59928551710733)) (node (lf 2039929) (lf 1802320) (lf 2039929) (lf 2039929)) (lf 107212048072720))) (node (node (node (lf 2885787659) (lf 927848737299611694) (lf 2885787659) (lf 2885787659)) (node (lf 11363464596172608782356) (lf 963882476215304232) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8120901717) (lf 9002677717688710758412) (lf 8120901717) (lf 8120901717)) (node (lf 8658034753) (lf 120958896406588) (lf 8658034753) (lf 8658034753))) (node (node (lf 12013707411) (lf 136350381572160) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393259) (lf 9150395804158429397038) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852564549) (lf 134150351650836) (lf 7852564549) (lf 7852564549)) (lf 3277113)) (node (node (lf 10477894764999764770828) (lf 1116971880478507024) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11953940565910645915652) (lf 1117005965339246656) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852679251) (lf 107764085456946) (lf 7852679251) (lf 7852679251)) (lf 3178861)) (node (node (lf 129205167055019) (lf 100061195714588) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535523139655) (lf 1826924) (lf 44535523139655) (lf 44535523139655)) (node (lf 136905641107641) (lf 7748515307749944885286) (lf 136905641107641) (lf 136905641107641)) (lf 10939269148))))) (node (node (node (node (node (lf 155653) (lf 10939432988) (lf 155653) (lf 155653)) (node (lf 1053944578863022218) (lf 1116994970222805020) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12322920481182758518798) (lf 1099000916034355242) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2056315) (lf 9002956955159259398182) (lf 2056315) (lf 2056315))) (node (node (lf 11476770955) (lf 981891932828155950) (lf 11476770955) (lf 11476770955)) (node (lf 134702859460787) (lf 1080977167783411752) (lf 134702859460787) (lf 134702859460787)) (node (lf 2040025) (lf 107761535320076) (lf 2040025) (lf 2040025)) (node (lf 17249050865) (lf 990900782826569796) (lf 17249050865) (lf 17249050865))) (node (node (lf 14161240211) (lf 112163272949836) (lf 14161240211) (lf 14161240211)) (node (lf 138001260044443) (lf 819754093865517108) (lf 138001260044443) (lf 138001260044443)) (node (lf 6912794663) (lf 7969741118750436147220) (lf 6912794663) (lf 6912794663)) (lf 3506491)) (node (node (lf 270363) (lf 8855247882485865283600) (lf 270363) (lf 270363)) (node (lf 56630687948871) (lf 138546787287104) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443662547) (lf 118759201898546) (lf 16443662547) (lf 16443662547)) (lf 3285391))) (node (node (node (lf 1204363) (lf 113260637044776) (lf 1204363) (lf 1204363)) (node (lf 11745419407) (lf 131948912214044) (lf 11745419407) (lf 11745419407)) (node (lf 102158438020455122562727954) (lf 1099000918718709842) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329366077) (lf 9002956961756329164850) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 81000834017453136196747268) (lf 1116991674574110772) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 93696104730989123407757334) (lf 837768490630152236) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 828739304498331660) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260681) (lf 945863681135755332) (lf 3260681) (lf 3260681))) (node (node (lf 5838659591) (lf 1135020368882270286) (lf 5838659591) (lf 5838659591)) (node (lf 68723570860061) (lf 9298077846437966217268) (lf 68723570860061) (lf 68723570860061)) (node (lf 2040049) (lf 9002857866071852417044) (lf 2040049) (lf 2040049)) (lf 3162439)) (node (node (lf 1564815) (lf 918813494458548240) (lf 1564815) (lf 1564815)) (node (lf 118760544960648) (lf 1080981565829988436) (lf 118760544960648) (lf 118760544960648)) (node (lf 68727329169461) (lf 111063291478076) (lf 68727329169461) (lf 68727329169461)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 107214597963820) (lf 13221601413) (lf 13221601413)) (node (lf 92487031319406406334308386) (lf 136347495268392) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48933972254741) (lf 107761266884616) (lf 48933972254741) (lf 48933972254741)) (node (lf 1056891) (lf 120958627741752) (lf 1056891) (lf 1056891))) (node (node (lf 13892722831) (lf 1116992774085738550) (lf 13892722831) (lf 13892722831)) (node (lf 31339772813353) (lf 1135009369000722476) (lf 31339772813353) (lf 31339772813353)) (node (lf 193522637144096) (lf 891789699281633292) (lf 193522637144096) (lf 193522637144096)) (node (lf 3522845) (lf 111057922818122) (lf 3522845) (lf 3522845))) (node (node (lf 10805747849) (lf 1135039058432458864) (lf 10805747849) (lf 10805747849)) (node (lf 16912982196) (lf 837769591886659638) (lf 16912982196) (lf 16912982196)) (node (lf 68726792233005) (lf 1098999265290518548) (lf 68726792233005) (lf 68726792233005)) (lf 3293521)) (node (node (lf 1466531) (lf 4295295004) (lf 1466531) (lf 1466531)) (node (lf 8634058124478226456770) (lf 14966489108) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8121147479) (lf 118760544075846) (lf 8121147479) (lf 8121147479)) (lf 89619861667856))) (node (node (node (lf 1188959098322862084) (lf 136350381572140) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1482805) (lf 102260219002920) (lf 1482805) (lf 1482805)) (node (lf 135804116164759) (lf 7748479262460251439112) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023615) (lf 882808888305942588) (lf 2023615) (lf 2023615))) (node (node (lf 1204243) (lf 1135014320964337722) (lf 1204243) (lf 1204243)) (node (lf 136351858475188) (lf 1080977167783411756) (lf 136351858475188) (lf 136351858475188)) (node (lf 1892547) (lf 97866467393556) (lf 1892547) (lf 1892547)) (node (lf 3440943) (lf 1098999269853921368) (lf 3440943) (lf 3440943))) (node (node (lf 3959660571) (lf 79169132494864) (lf 3959660571) (lf 3959660571)) (node (lf 581699) (lf 9150512904345811009594) (lf 581699) (lf 581699)) (node (lf 16040943823) (lf 107763548586026) (lf 16040943823) (lf 16040943823)) (lf 3408225)) (node (node (lf 1333096278779019272) (lf 136347495268380) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 12249124497688531337228) (lf 13557555274) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13872528070710259515448) (lf 14093746258) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1135014318145765392)))) (node (node (node (node (lf 155655) (lf 131952334995484) (lf 155655) (lf 155655)) (node (lf 59926403964941) (lf 5637668892) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071978770998018190) (lf 1004418178778546244) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255135803) (lf 828755797172748330) (lf 8255135803) (lf 8255135803))) (node (node (lf 11476885643) (lf 1135002774548742190) (lf 11476885643) (lf 11476885643)) (node (lf 134702591025301) (lf 136347495596072) (lf 134702591025301) (lf 134702591025301)) (node (lf 1558312547387064346) (lf 118756651761676) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3187075) (lf 7748542345840383574084) (lf 3187075) (lf 3187075))) (node (node (lf 46732801187861) (lf 1135019269370642508) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150619963546) (lf 9150422829054728552500) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892519) (lf 7231952420594004721684) (lf 1892519) (lf 1892519)) (lf 3408193)) (node (node (lf 1319067) (lf 9150404794865009737744) (lf 1319067) (lf 1319067)) (node (lf 12027736550504384708614) (lf 9150512914241415659596) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846315731) (lf 103366441533496) (lf 16846315731) (lf 16846315731)) (lf 3178869))) (node (node (node (lf 1597587) (lf 117658683621416) (lf 1597587) (lf 1597587)) (node (lf 131403384971407) (lf 1135043453861691420) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089990970954113218) (lf 81372987424776) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139105067245789) (lf 7453367412465659838520) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 918813498284261508) (lf 878304194132918326) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135802102669479) (lf 963869282075574316) (lf 135802102669479) (lf 135802102669479)) (node (lf 138553297944780) (lf 990895281510252556) (lf 138553297944780) (lf 138553297944780)) (node (lf 3244301) (lf 9002983993249698086980) (lf 3244301) (lf 3244301))) (node (node (lf 1499287) (lf 131952334995540) (lf 1499287) (lf 1499287)) (node (lf 35738221912093) (lf 9298086853637220974644) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315742763) (lf 990899680093700116) (lf 7315742763) (lf 7315742763)) (lf 3293511)) (node (node (lf 2214830097) (lf 7896134284241535614992) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385855918146) (lf 1135039055815114836) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 112434676543674628493180980) (lf 12617351228) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3441021))) (node (node (node (lf 2617319431) (lf 112161125400620) (lf 2617319431) (lf 2617319431)) (node (lf 102816619602099) (lf 98960341893160) (lf 102816619602099) (lf 102816619602099)) (node (lf 12544308436063486623764) (lf 115457848393736) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 14093889000144529899582) (lf 945857084065988664) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 13892706439) (lf 107214866481210) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136297) (lf 117653516058668) (lf 66524279136297) (lf 66524279136297)) (node (lf 876645) (lf 909804097791148044) (lf 876645) (lf 876645)) (node (lf 3490079) (lf 972888577434910794) (lf 3490079) (lf 3490079))) (node (node (lf 14563844233) (lf 79167790219280) (lf 14563844233) (lf 14563844233)) (node (lf 516151) (lf 927841584031465526) (lf 516151) (lf 516151)) (node (lf 110016824868412175078228012) (lf 103365233573926) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3277139)) (node (node (lf 56628540203047) (lf 136347495235612) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 12819185706) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130743) (lf 13556645962) (lf 16712130743) (lf 16712130743)) (lf 878301992559493136))) (node (node (node (lf 1188972292932182020) (lf 878300895061114926) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 33538661834773) (lf 5637668904) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798002144061571222) (lf 1098953083654373384) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105473) (lf 120958896177212) (lf 2105473) (lf 2105473))) (node (node (lf 5570207763) (lf 113262784528448) (lf 5570207763) (lf 5570207763)) (node (lf 67623924949035) (lf 131948912214060) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925283) (lf 108861583835156) (lf 1925283) (lf 1925283)) (lf 3227955)) (node (node (lf 14698111123) (lf 963849490866176016) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 927853678659469376) (lf 1630403) (lf 1630403)) (node (lf 16040714415) (lf 115460130095146) (lf 16040714415) (lf 16040714415)) (lf 3514795)) (node (node (lf 25841543503883) (lf 98960341893148) (lf 25841543503883) (lf 25841543503883)) (node (lf 121509793800333) (lf 14094426194) (lf 121509793800333) (lf 121509793800333)) (node (lf 13872528070710125068344) (lf 134154915053656) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 13086588956)))) (node (node (node (node (lf 1138821) (lf 138551552344092) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 927853678659469340) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 1004418179181199434) (lf 5436465169) (lf 5436465169)) (node (lf 16980598971) (lf 846770195682263082) (lf 16980598971) (lf 16980598971))) (node (node (lf 1155085) (lf 878304193998700596) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 1117024657037197352) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510733439131) (lf 7969741114352389636108) (lf 121510733439131) (lf 121510733439131)) (node (lf 3252619) (lf 9002920942854914785348) (lf 3252619) (lf 3252619))) (node (node (lf 83418980840616371454885892) (lf 963883583041880142) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738222026797) (lf 98961684168756) (lf 35738222026797) (lf 35738222026797)) (node (lf 16577781927) (lf 828743702544842772) (lf 16577781927) (lf 16577781927)) (lf 3522881)) (node (node (lf 1826977) (lf 918813493921579024) (lf 1826977) (lf 1826977)) (node (lf 8486466157489704943750) (lf 1135019264605585484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007157) (lf 12348686392) (lf 2007157) (lf 2007157)) (lf 3342709))) (node (node (node (lf 1409359877) (lf 131952334995496) (lf 1409359877) (lf 1409359877)) (node (lf 1966254) (lf 102258474057768) (lf 1966254) (lf 1966254)) (node (lf 8929206034056095482002) (lf 7748299118475156291592) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141304224719037) (lf 990899682509619256) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 112159850864772) (lf 927841589735833654) (lf 112159850864772) (lf 112159850864772)) (node (lf 135801968418967) (lf 100059853537324) (lf 135801968418967) (lf 135801968418967)) (node (lf 16913244364) (lf 882782498147827724) (lf 16913244364) (lf 16913244364)) (node (lf 3178773) (lf 945864778902536262) (lf 3178773) (lf 3178773))) (node (node (lf 12282159239) (lf 981902379597906006) (lf 12282159239) (lf 12282159239)) (node (lf 68723570810925) (lf 1116991671688134708) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040943787) (lf 945837291111841812) (lf 16040943787) (lf 16040943787)) (lf 3244363)) (node (node (lf 270353) (lf 963849490866536464) (lf 270353) (lf 270353)) (node (lf 129206509478091) (lf 9127321608) (lf 129206509478091) (lf 129206509478091)) (node (lf 139104933028021) (lf 13153992772) (lf 139104933028021) (lf 139104933028021)) (lf 3383707))) (node (node (node (lf 11208351879) (lf 10939433004) (lf 11208351879) (lf 11208351879)) (node (lf 133603213615283) (lf 1135006070465789992) (lf 133603213615283) (lf 133603213615283)) (node (lf 47834326425623) (lf 134149546344456) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105567) (lf 120958627971128) (lf 2105567) (lf 2105567))) (node (node (lf 44531361882121) (lf 102265520816186) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524816023593) (lf 138546787123244) (lf 66524816023593) (lf 66524816023593)) (node (lf 106994141370981130044981282) (lf 990907376138338316) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424553) (lf 1098993765584617552) (lf 3424553) (lf 3424553))) (node (node (lf 14564139145) (lf 79170474573840) (lf 14564139145) (lf 14564139145)) (node (lf 1564847) (lf 9150512902146787754038) (lf 1564847) (lf 1564847)) (node (lf 7584210991) (lf 11140726822) (lf 7584210991) (lf 7584210991)) (lf 3408215)) (node (node (lf 88859811084653856798556166) (lf 102258474057756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 12819300408) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781943) (lf 134153975529546) (lf 16577781943) (lf 16577781943)) (lf 918841536031588368))) (node (node (node (lf 1187977) (lf 107214061174830) (lf 1187977) (lf 1187977)) (node (lf 64325524332597) (lf 138546787123240) (lf 64325524332597) (lf 64325524332597)) (node (lf 5973401685) (lf 6936642381429482881036) (lf 5973401685) (lf 5973401685)) (node (lf 8658067521) (lf 9002956967253887303740) (lf 8658067521) (lf 8658067521))) (node (node (lf 5570453523) (lf 119859854393408) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648923) (lf 1135024762163740716) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876069) (lf 118757188632596) (lf 1876069) (lf 1876069)) (lf 3506485)) (node (node (lf 981886983751221386) (lf 79169132527632) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11953940565911115702338) (lf 113255335444544) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1974511) (lf 134151828045866) (lf 1974511) (lf 1974511)) (lf 3260771)) (node (node (lf 90068884532266470469812234) (lf 837769590141796380) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120960038027404) (lf 1802431) (lf 120960038027404) (lf 120960038027404)) (node (lf 17249018101) (lf 6789203551122010554406) (lf 17249018101) (lf 17249018101)) (lf 100066497314844)))) (node (node (node (node (lf 1138823) (lf 102265520603176) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594819598) (lf 1117004865827602460) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12396716465226540220432) (lf 134155384815696) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16846250171) (lf 846774593728774194) (lf 16846250171) (lf 16846250171))) (node (node (lf 42334217707533) (lf 107214463991860) (lf 42334217707533) (lf 42334217707533)) (node (lf 1499191) (lf 918829986595848236) (lf 1499191) (lf 1499191)) (node (lf 138003407855771) (lf 7231952416195958210572) (lf 138003407855771) (lf 138003407855771)) (node (lf 3350935) (lf 107759387934788) (lf 3350935) (lf 3350935))) (node (node (lf 98966046916740) (lf 1080977173353726030) (lf 98966046916740) (lf 98966046916740)) (node (lf 33539064504349) (lf 7600977391653600460852) (lf 33539064504349) (lf 33539064504349)) (node (lf 2040039) (lf 7748479269057321205780) (lf 2040039) (lf 2040039)) (lf 3227973)) (node (node (lf 1826971) (lf 981863889644290064) (lf 1826971) (lf 1826971)) (node (lf 1630345) (lf 1117005965339295822) (lf 1630345) (lf 1630345)) (node (lf 68727597867093) (lf 12348915768) (lf 68727597867093) (lf 68727597867093)) (lf 3449251))) (node (node (node (lf 4630683653) (lf 95668450738220) (lf 4630683653) (lf 4630683653)) (node (lf 1966224) (lf 5637505064) (lf 1966224) (lf 1966224)) (node (lf 64327135158341) (lf 93467615510536) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153060609606975676) (lf 990902981044551736) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 5301985295) (lf 963877534855512118) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651826838) (lf 102258876825644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8657772625) (lf 882782500026875916) (lf 8657772625) (lf 8657772625)) (node (lf 3375389) (lf 1098999268645961798) (lf 3375389) (lf 3375389))) (node (node (lf 12416376981) (lf 1080983768276009050) (lf 12416376981) (lf 12416376981)) (node (lf 12685099188) (lf 9150666023434607001652) (lf 12685099188) (lf 12685099188)) (node (lf 1126030764498567338) (lf 7969939277134040809492) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3457359)) (node (node (lf 352291) (lf 9150548910053085855760) (lf 352291) (lf 352291)) (node (lf 129207314800843) (lf 14966423564) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117027414004498612) (lf 13154222148) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 112163272884259))) (node (node (node (lf 13356032135) (lf 119857706909740) (lf 13356032135) (lf 13356032135)) (node (lf 8929061901273753084066) (lf 100061195714600) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804250415315) (lf 7231952413996934955016) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056415) (lf 882808886426894396) (lf 2056415) (lf 2056415))) (node (node (lf 9731956877) (lf 981891933633462330) (lf 9731956877) (lf 9731956877)) (node (lf 12416639157) (lf 1080976068271767596) (lf 12416639157) (lf 12416639157)) (node (lf 1876163) (lf 972854492574449676) (lf 1876163) (lf 1876163)) (node (lf 3309867) (lf 134155183489104) (lf 3309867) (lf 3309867))) (node (node (lf 972878684649324680) (lf 79167790317584) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11806492703664705601568) (lf 918836583665762362) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175194347) (lf 11140956198) (lf 16175194347) (lf 16175194347)) (lf 3391835)) (node (node (lf 1035923583015338118) (lf 5637505052) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162629) (lf 13153894463) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528440393785) (lf 884816) (lf 66528440393785) (lf 66528440393785)) (lf 963877532305375248))) (node (node (node (lf 5033271307) (lf 95668451049518) (lf 5033271307) (lf 5033271307)) (node (lf 103916265447603) (lf 981896874993221672) (lf 103916265447603) (lf 103916265447603)) (node (lf 1549304248486510676) (lf 91268860657676) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1056881) (lf 1098999267974873148) (lf 1056881) (lf 1056881))) (node (node (lf 14161191059) (lf 136352529055808) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393243) (lf 6863008546213539004462) (lf 138001394393243) (lf 138001394393243)) (node (lf 2007269) (lf 6789149498030877360148) (lf 2007269) (lf 2007269)) (lf 3326265)) (node (node (lf 10478020867438799962132) (lf 1134986279256424464) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 97926681115943859833552900) (lf 1135020364117164096) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852679219) (lf 108863597101106) (lf 7852679219) (lf 7852679219)) (lf 3195245)) (node (node (lf 129204361715851) (lf 1116992771199516700) (lf 129204361715851) (lf 129204361715851)) (node (lf 61028331806795) (lf 16376127604) (lf 61028331806795) (lf 61028331806795)) (node (lf 17249018041) (lf 7969876236634862157862) (lf 17249018041) (lf 17249018041)) (lf 13086752796))))) (node (node (node (node (node (lf 286725) (lf 13086916636) (lf 286725) (lf 286725)) (node (lf 8633913991695749628042) (lf 1135009369000722460) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998051014) (lf 860290894866645042) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8389615707) (lf 9002983976757023670310) (lf 8389615707) (lf 8389615707))) (node (node (lf 13624254603) (lf 1080959579020197934) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573461) (lf 1117005965339246632) (lf 134702322573461) (lf 134702322573461)) (node (lf 1794139) (lf 108861046964236) (lf 1794139) (lf 1794139)) (node (lf 17249018097) (lf 891820485607211076) (lf 17249018097) (lf 17249018097))) (node (node (lf 14161436819) (lf 963882483530252364) (lf 14161436819) (lf 14161436819)) (node (lf 7010609527555859234970) (lf 9150404814656219037748) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1958119) (lf 9002758786880050085908) (lf 1958119) (lf 1958119)) (lf 3522875)) (node (node (lf 270359) (lf 9150395787665754980368) (lf 270359) (lf 270359)) (node (lf 47834057990151) (lf 1135043453861691456) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443662515) (lf 14765408306) (lf 16443662515) (lf 16443662515)) (lf 3457393))) (node (node (node (lf 1335435) (lf 113262784528424) (lf 1335435) (lf 1335435)) (node (lf 16040452263) (lf 136347495596060) (lf 16040452263) (lf 16040452263)) (node (lf 133605361377491) (lf 1099000919121363032) (lf 133605361377491) (lf 133605361377491)) (node (lf 14020102025499227619436) (lf 846777890384609336) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 112709673787531) (lf 1116999922052169780) (lf 112709673787531) (lf 112709673787531)) (node (lf 101717107957927) (lf 98960341893164) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 9002839847275296391180) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 9002956971651933814852) (lf 3293449) (lf 3293449))) (node (node (lf 5838921751) (lf 117653516222499) (lf 5838921751) (lf 5838921751)) (node (lf 35738221977645) (lf 927840484922605620) (lf 35738221977645) (lf 35738221977645)) (node (lf 136355549855972) (lf 882786896194338836) (lf 136355549855972) (lf 136355549855972)) (lf 3211591)) (node (node (lf 1826959) (lf 8855355968876922372112) (lf 1826959) (lf 1826959)) (node (lf 1663051) (lf 1135024762163740756) (lf 1663051) (lf 1663051)) (node (lf 112434676557187077582389332) (lf 12617121852) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3375485))) (node (node (node (lf 13221666949) (lf 102265520603180) (lf 13221666949) (lf 13221666949)) (node (lf 92487031301390908245950482) (lf 138546786959400) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610133) (lf 108860778528776) (lf 64327403610133) (lf 64327403610133)) (node (lf 1056887) (lf 101162318168120) (lf 1056887) (lf 1056887))) (node (node (lf 11745222795) (lf 1135007172595253302) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136309) (lf 112155286831148) (lf 66524279136309) (lf 66524279136309)) (node (lf 193522637078560) (lf 909804095912099852) (lf 193522637078560) (lf 193522637078560)) (node (lf 3359007) (lf 1098989367538090058) (lf 3359007) (lf 3359007))) (node (node (lf 12416458901) (lf 1135039060579942512) (lf 12416458901) (lf 12416458901)) (node (lf 1564735) (lf 9150422830154240180278) (lf 1564735) (lf 1564735)) (node (lf 110016824881924623630630988) (lf 93469628776486) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3342673)) (node (node (lf 1368103) (lf 112155286634524) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 122605479264276) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147447) (lf 14765572166) (lf 8121147447) (lf 8121147447)) (lf 107212047712272))) (node (node (node (lf 9740061023700435124228) (lf 136352529055788) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538930286643) (lf 981886979388424232) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804116066455) (lf 7748515291257270468616) (lf 135804116066455) (lf 135804116066455)) (node (lf 1958111) (lf 9002893916859104002108) (lf 1958111) (lf 1958111))) (node (node (lf 1543675923) (lf 112161125400640) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 1117005965339246636) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 101165002326036) (lf 1892515) (lf 1892515)) (lf 3457327)) (node (node (lf 6107144219) (lf 918813493921382416) (lf 6107144219) (lf 6107144219)) (node (lf 614467) (lf 981886979388637242) (lf 614467) (lf 614467)) (node (lf 16040943791) (lf 108863060230186) (lf 16040943791) (lf 16040943791)) (lf 3440993)) (node (node (lf 162731479343112) (lf 138546786959388) (lf 162731479343112) (lf 162731479343112)) (node (lf 121509793849541) (lf 14966931530) (lf 121509793849541) (lf 121509793849541)) (node (lf 113643749955258445950812216) (lf 134154512400466) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 10939072540)))) (node (node (node (node (lf 155659) (lf 131954482479132) (lf 155659) (lf 155659)) (node (lf 59927477723149) (lf 131948912050204) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092016033906830) (lf 1099000917779185732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980599027) (lf 9002839863767970807850) (lf 16980599027) (lf 16980599027))) (node (node (lf 13624369291) (lf 1135014320159031342) (lf 13624369291) (lf 13624369291)) (node (lf 134702859460757) (lf 138546787287080) (lf 134702859460757) (lf 134702859460757)) (node (lf 1558312547386998810) (lf 14765096972) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3195139) (lf 7969903274725300846660) (lf 3195139) (lf 3195139))) (node (node (lf 10182836931262867980292) (lf 113260637093966) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9224227823600260169882) (lf 9297996781644673400884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911047) (lf 828743700665794580) (lf 16040911047) (lf 16040911047)) (lf 3440961)) (node (node (lf 1319063) (lf 837748699823554576) (lf 1319063) (lf 1319063)) (node (lf 14430101703) (lf 963882476215369804) (lf 14430101703) (lf 14430101703)) (node (lf 16846315699) (lf 107764488110136) (lf 16846315699) (lf 16846315699)) (lf 3228021))) (node (node (node (lf 7158066364012550996100) (lf 117660831105064) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959233624260750) (lf 95660598984744) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 981902380672499858) (lf 6567707497755597504520) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139105067245757) (lf 882806687403638840) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 918813498284261508) (lf 100066497396790) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135802102669463) (lf 1116991671687872556) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832845004) (lf 846753703007846412) (lf 14832845004) (lf 14832845004)) (node (lf 3326221) (lf 120959433277508) (lf 3326221) (lf 3326221))) (node (node (lf 1761431) (lf 131954482479188) (lf 1761431) (lf 1761431)) (node (lf 68723839311917) (lf 963869282075836468) (lf 68723839311917) (lf 68723839311917)) (node (lf 8255266891) (lf 9002893894868871446548) (lf 8255266891) (lf 8255266891)) (lf 3342663)) (node (node (lf 4362346525) (lf 8043708236831480463376) (lf 4362346525) (lf 4362346525)) (node (lf 99740291179273090748661770) (lf 1135043453861691476) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104933028083) (lf 134153036005436) (lf 139104933028083) (lf 139104933028083)) (lf 3506557))) (node (node (node (lf 4764803079) (lf 112163272884268) (lf 4764803079) (lf 4764803079)) (node (lf 100617462112403) (lf 918833285130780712) (lf 100617462112403) (lf 100617462112403)) (node (lf 12544308436063486509076) (lf 118756383326216) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2105595) (lf 9002956965054864048184) (lf 2105595) (lf 2105595))) (node (node (lf 13892968591) (lf 918841538850160698) (lf 13892968591) (lf 13892968591)) (node (lf 35737953542185) (lf 119852807749676) (lf 35737953542185) (lf 35737953542185)) (node (lf 876647) (lf 972854491232206860) (lf 876647) (lf 876647)) (node (lf 3522847) (lf 1098999268914397258) (lf 3522847) (lf 3522847))) (node (node (lf 14564139157) (lf 810727101253779472) (lf 14564139157) (lf 14564139157)) (node (lf 516143) (lf 100061195796534) (lf 516143) (lf 516143)) (node (lf 110016824881924623227781164) (lf 107763280150566) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3293523)) (node (node (lf 56628003266567) (lf 138546786926620) (lf 56628003266567) (lf 56628003266567)) (node (lf 1679437) (lf 14966669354) (lf 1679437) (lf 1679437)) (node (lf 16577880279) (lf 115462277578826) (lf 16577880279) (lf 16577880279)) (lf 837759150552727568))) (node (node (node (lf 9731907719) (lf 878301994572759086) (lf 9731907719) (lf 9731907719)) (node (lf 64325524299827) (lf 117653516058664) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798002144061472918) (lf 990907375869902856) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8658067577) (lf 103361341423676) (lf 8658067577) (lf 8658067577))) (node (node (lf 3422740499) (lf 10939433024) (lf 3422740499) (lf 3422740499)) (node (lf 94905178124558541550665754) (lf 136347495596076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 111060607123476) (lf 1990851) (lf 1990851)) (lf 3277107)) (node (node (lf 12550627467) (lf 981863889644093456) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 112155823800384) (lf 1663171) (lf 1663171)) (node (lf 1974385) (lf 118758665027626) (lf 1974385) (lf 1974385)) (lf 3539297)) (node (node (lf 32438613270539) (lf 98961684070428) (lf 32438613270539) (lf 32438613270539)) (node (lf 120960038027460) (lf 14966997074) (lf 120960038027460) (lf 120960038027460)) (node (lf 16712130805) (lf 1802348) (lf 16712130805) (lf 16712130805)) (lf 95668450738204)))) (node (node (node (node (lf 1204357) (lf 10939105320) (lf 1204357) (lf 1204357)) (node (lf 25841409253391) (lf 112155823800348) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965261) (lf 122609103372362) (lf 7583965261) (lf 7583965261)) (node (lf 16846315739) (lf 1098971775352045610) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944059559947) (lf 98966985769012) (lf 15944059559947) (lf 15944059559947)) (node (lf 1098979476296319124) (lf 1135043453861691432) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003542139083) (lf 6789167508031340363788) (lf 138003542139083) (lf 138003542139083)) (node (lf 3260675) (lf 945863679390908484) (lf 3260675) (lf 3260675))) (node (node (lf 10182981059645553156100) (lf 981897979403911246) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 35738222026781) (lf 1080962874132135988) (lf 35738222026781) (lf 35738222026781)) (node (lf 15503777959) (lf 9002839851673342902292) (lf 15503777959) (lf 15503777959)) (lf 3547567)) (node (node (lf 1269911) (lf 927820693310537744) (lf 1269911) (lf 1269911)) (node (lf 1630405) (lf 9150548943038434689100) (lf 1630405) (lf 1630405)) (node (lf 68727597867123) (lf 115461069619256) (lf 68727597867123) (lf 68727597867123)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 136350381572136) (lf 4630585349) (lf 4630585349)) (node (lf 16107552912) (lf 4295327784) (lf 16107552912) (lf 16107552912)) (node (lf 48933972369477) (lf 666607518889443336) (lf 48933972369477) (lf 48933972369477)) (node (lf 141304224522429) (lf 882806689282687032) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1171471) (lf 927848737836482614) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 918834384642424876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 7748515293456293724172) (lf 1827035) (lf 1827035)) (node (lf 3277077) (lf 972886377069412422) (lf 3277077) (lf 3277077))) (node (node (lf 14429642887) (lf 1080981571400237142) (lf 14429642887) (lf 14429642887)) (node (lf 68723570810909) (lf 1135006070466052148) (lf 68723570810909) (lf 68723570810909)) (node (lf 16846250187) (lf 972858889278717972) (lf 16846250187) (lf 16846250187)) (lf 3391821)) (node (node (lf 532513) (lf 981863889644453904) (lf 532513) (lf 532513)) (node (lf 113813212455051) (lf 12818907144) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104664461493) (lf 115461874925636) (lf 139104664461493) (lf 139104664461493)) (lf 3473791))) (node (node (node (lf 13355835527) (lf 13086916652) (lf 13355835527) (lf 13355835527)) (node (lf 102816619585683) (lf 100059853537320) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104419557713788998) (lf 7231925392399170682888) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2105535) (lf 1098999267706437688) (lf 2105535) (lf 2105535))) (node (node (lf 10035389081661512728588) (lf 107214866645050) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11511056563710617616424) (lf 927853678659469356) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1892581) (lf 945832894810177548) (lf 1892581) (lf 1892581)) (node (lf 3457321) (lf 118754504278096) (lf 3457321) (lf 3457321))) (node (node (lf 828750302433935496) (lf 981863889643995152) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11806208975238779568160) (lf 963870381587464246) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449960527) (lf 115459861659686) (lf 7449960527) (lf 7449960527)) (lf 3424599)) (node (node (lf 88859811120682653817520134) (lf 4295327772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551710789) (lf 14966784056) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577650871) (lf 14093533264) (lf 16577650871) (lf 16577650871)) (lf 927848735286345744))) (node (node (node (lf 1138699) (lf 918841538044854318) (lf 1138699) (lf 1138699)) (node (lf 64325255864341) (lf 927853678659469352) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526426882133) (lf 7231790286609372577804) (lf 66526426882133) (lf 66526426882133)) (node (lf 8658034801) (lf 990910677894496316) (lf 8658034801) (lf 8658034801))) (node (node (lf 10134659219) (lf 131952334995520) (lf 10134659219) (lf 10134659219)) (node (lf 138001394393267) (lf 1117012562409111596) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852630117) (lf 14765162516) (lf 7852630117) (lf 7852630117)) (lf 3359031)) (node (node (lf 33537050976269) (lf 918813493921415184) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953868503918561476612) (lf 963883575726948416) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 2105585) (lf 101167015591986) (lf 2105585) (lf 2105585)) (lf 3309923)) (node (node (lf 90068884532267569981440010) (lf 100059853537308) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120960037978252) (lf 1827036) (lf 120960037978252) (lf 120960037978252)) (node (lf 16712114393) (lf 9002839861568947552294) (lf 16712114393) (lf 16712114393)) (lf 102265520603164)))) (node (node (node (node (lf 1204359) (lf 107214866432040) (lf 1204359) (lf 1204359)) (node (lf 11745452199) (lf 113255335444508) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1004421478253002834) (lf 1728595) (lf 1728595)) (node (lf 16846119099) (lf 7748515314347014651954) (lf 16846119099) (lf 16846119099))) (node (node (lf 42334217805837) (lf 963877534721294388) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772796967) (lf 95663149137964) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407790235) (lf 828739302619283468) (lf 138003407790235) (lf 138003407790235)) (node (lf 3178761) (lf 1098986069003206724) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 1117005968225271886) (lf 1237015) (lf 1237015)) (node (lf 68723570860085) (lf 918833285667848244) (lf 68723570860085) (lf 68723570860085)) (node (lf 16712081637) (lf 7969840197942238478356) (lf 16712081637) (lf 16712081637)) (lf 3260741)) (node (node (lf 1237135) (lf 1116971880478670864) (lf 1237135) (lf 1237135)) (node (lf 1777861) (lf 9150548944137946316878) (lf 1777861) (lf 1777861)) (node (lf 68727597867061) (lf 134152767569976) (lf 68727597867061) (lf 68727597867061)) (lf 3473785))) (node (node (node (lf 9463472261) (lf 98966985670700) (lf 9463472261) (lf 9463472261)) (node (lf 1466419) (lf 117653515894824) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 97865662087176) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153060609606779068) (lf 909828287046959160) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 9731956875) (lf 981884785264377910) (lf 9731956875) (lf 9731956875)) (node (lf 9076653868811560468630) (lf 918836583665713196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973352481) (lf 9002893890470824935436) (lf 5973352481) (lf 5973352481)) (node (lf 3391773) (lf 945866977925791818) (lf 3391773) (lf 3391773))) (node (node (lf 14563860629) (lf 1080983770423492698) (lf 14563860629) (lf 14563860629)) (node (lf 138551150198964) (lf 9298276004821570879540) (lf 138551150198964) (lf 138551150198964)) (node (lf 68727060930637) (lf 990907376675209236) (lf 68727060930637) (lf 68727060930637)) (lf 3178833)) (node (node (lf 417827) (lf 9150566924451595370512) (lf 417827) (lf 417827)) (node (lf 120410416439435) (lf 122604942622732) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135041812513980596) (lf 134153572876356) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 13086916643))) (node (node (node (lf 7305658333200028598407) (lf 119859854393388) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929043885775664726162) (lf 1116992771199516712) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748119) (lf 7748461248061741924360) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056383) (lf 7748515319844572790844) (lf 2056383) (lf 2056383))) (node (node (lf 9731940489) (lf 1080966176089964602) (lf 9731940489) (lf 9731940489)) (node (lf 136901614297269) (lf 1117004865827602476) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876131) (lf 120955675181068) (lf 1876131) (lf 1876131)) (node (lf 3391789) (lf 134148204101712) (lf 3391789) (lf 3391789))) (node (node (lf 972878685320429704) (lf 810727101253877776) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11806492703664705568800) (lf 102260219052090) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175194343) (lf 134151559610406) (lf 16175194343) (lf 16175194343)) (lf 3490139)) (node (node (lf 1035927981061849222) (lf 117653515894812) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 13154902084) (lf 44535388872717) (lf 44535388872717)) (node (lf 70926621122617) (lf 16375513168) (lf 70926621122617) (lf 70926621122617)) (lf 981891930814890000))) (node (node (node (lf 5033517067) (lf 107214061338670) (lf 5033517067) (lf 5033517067)) (node (lf 101716973740181) (lf 1080976068271767592) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711885015) (lf 93467883945996) (lf 16711885015) (lf 16711885015)) (node (lf 8657969217) (lf 1098981670956924988) (lf 8657969217) (lf 8657969217))) (node (node (lf 12013723795) (lf 138549404860480) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 7527109347266800336942) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876165) (lf 7231871355800711905300) (lf 1876165) (lf 1876165)) (lf 3359035)) (node (node (lf 10478020867438799962124) (lf 810727102059282448) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13758931077) (lf 117653516222528) (lf 13758931077) (lf 13758931077)) (node (lf 7718199347) (lf 111062620389426) (lf 7718199347) (lf 7718199347)) (lf 3244397)) (node (node (lf 837765199679471754) (lf 102258876825628) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523139599) (lf 16376389748) (lf 44535523139599) (lf 44535523139599)) (node (lf 141303956054201) (lf 9002893904764476096550) (lf 141303956054201) (lf 141303956054201)) (lf 112163272884252))))))
set_option maxRecDepth 524288 in
private def p26328 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f52808c5ab06f6403e3908792a01b03ac7e04d079a06341a805c2210112080a804cfa10f25401e02a8dfd03b9401602e8517072937f606580c7005d0dee1b1837a9bf7139401181dc9a7b0d4c2e6812d057534a634084c49347105c4d14d059a0a10e422384431a5134ae18b8fd49a0b3414220843d1a55341669e84491d4110c61b8843099ff33fc6fe84491a0933fe223844319fd340e8028d03089237ea802c441087a33fa801c32d1fa940060d783171fff05940be4ffd88823a8a3aac6791fee10843ad875d0f6a1eac3b187551f32061c22c4ffb8cf211ec7f08ff983621dbc0be86c58e2e1b127eac1b71fa93fde0b4860d1feb10842464ff380ea3fc60dc81569fdf18541844fed83f60c227f5cfbb1b75157e6db839f1bc115762af855d09e53fa61a9812d056d3f9e0d88fe58cf23e642f18fe38ece1e6e3ce879a9fc306c42624fdf8a1a149a7eec2270aea08d2753c6eb0e3134be6978ead08763a9a7edcd451d6210fc7714fd98ca2196431d4fc186c600f40898f9d06f510c62c884309c0b3f045088a05062a2792683cd071c0a10fc6ff4fd79a4a39d421f8e668863041c2184c75995631d421f8ca89fab1a042628f5506b93f4e0b3842109153f461b7853b09e53f067e08ad3062e2b0a7e7c0431e213c960228f2486170d441854fcd831a065c0ab438187ce0e027e5c1950346055a7e4c0fd08653f1e329863e9f8b014c0ef4fc3896e12e421645118a2a14443354247837e091a7e0c321065a2d827dfc37101fa10c27dec61506153eee67b843f1bc53d263428f489f730dc421846a78ec21a9a7dbc1b902bd3a5609682bc9d133a2474a83fb1d3d3ed60e0850d03b50c361a8830c9f670d4430a830c9f6314ec04882048ad715ac2b384f288fb114c23e437786c60dda36cc20d0db13ebe29681bd00f63e240fa86ab8e9a1aaa7d6c12f08d93eae1a885830b0e0c3a7d4c03b1f493e9e0c6819702b13e9627c837c8db30f8c27c852d06c606f403d803b03ea1b641be47218ec21c827d1c18d032e057a7d0c7610d713e7e2bb85750cd53e7639186bb8e121aea669c51719a53e6e086817c9f3311ec2624f97883619f42aa8f958ed23e4e3c487870ae53e462aa834f0172086a7c7c67506b53e3633e841b098d3e2e1b183dd09f20de27c4c07b0efd3e1e27b86250a993e162be844701d6044c1238f838dd61ad27c0c0b50d0619aa7bfc5f10bfa19aa7bec44702251bae3d186ea9ef706e47bcc0c501c53dde6c781e31a9d3dd66de84f71b7d3a766ac81e31b3105860b08e9d09f63b7a0b0c4f709f23a7a0aec15d031e05827b9c10708690a8e1a682a29ee300dc1bc8f6f80ca3db6350871a9ea30d247a84f6b806e0de27b4c36d00ae033c1ca4f67810e0f1a4d1c41b0826268a7b2c70b0dc71ed437141a5832606940714ef58eca1afe3d586be8c1f04bc0af40b58c22183c27940b18162005405a41dd83820772762c0870791334e0e08ef4998f331c74e8cb51d15331e66383d907ae334a663cec507c6331a7b1c53707920f14013861709e53d8627e85f90a4d3d7e0b3848e996b0f6c1eb8cb4881712ec067840a9ebb021c1e54f5b99a23b6c1f18e9a9eb306dc7a88f57898e3d56389876b8eda1daa7a9c34d05923d460db835e9e9f06e40718159010e3d3602180f7005d3d2e1a8861d1e9315743354f478b22041c12f4f458a0a01441c64f438372038a350c7a50d413d0602780689e7f085406982369e7b18543354f3b8d0a18ea3bfc03307c2035405146958d2a1dfc2a44f398d1a1c6279bc03f01be02ba79ac52d041a1522799c3790a9a3cc638e8f2f8f2e1dfa795c6250b591b6679586d88d331a643c885ac9e5b175c09c82ba8e631cc4795c7a30e313ca60a2813b03513c9e27d803d08920df2792c3ed07013c8e22080ed02293c862eb813908d93c7e0d8818b098a1b1c3da87628d6f1e1435b4f1d8e621e8c3554f1b8bde17d43354f198bd61bdc3da87989e2f184c2524f11810a02aa2a7c1c31879152e1b78f1085571434155805903bd13362a784cd0a953c560a38f13827a06a2788c53b01220f22783c61d0611001e00380051e2103e6042821f040503de07c80f70351102e2b6840a8c87082c6b846418c82193c3214e7b838a0a1c73d40098012000c7834f118afa091a787c12d05ba055a786c4bb08151cb63b0872c9e171e8c398472586d60e02346c68d0e493c061b58f009e1314b42958d688e9b1e8c36c46918d221cca37ec12f03511a7634e86fc8e4f1a643a646ef8d321bba348c6910e4d3c1e29583ae9e0b153439887a30ef53c0e27e84ff1b7d3c0628083808ddb03ec08e46d18f461b4236dc6ed0f2e1b6a06dc0db1dff1da4358c7890d6104de0998137005d3bf609a8131005d3bee0958129005d3bd602e81de94bf12dc1d9840a8b831bfc3da87a686bb0d241ae45bb8b82136c2dd4a5794ae0b4416182cf14bd295e52b8b51058a29ca52bc2c705a6295a18dc31b16bd3bce4dc8479136939ee07d858704bd32b673d83e319593bc67788ef51de53be66ca8da704ce360277acef51b5d3bc6778827504ce362a77bc421120d3bd61358d789de73634778cd9f04de35da773c0451dcd3bbe021811c9ddb10dc69f4eeb86c611141bb4ee99dd23bac0198c729dd730b4774c035007230aa773c3e90701) (q (ReplayFast.packedGroup 6 0x59418b817ea07f0cc481f5073865a2aba838c0b901ad41be330822ea0db19cc263505d86624172835c16520d3182417846fd89721bf2833c67520cb0d7431587910e19418e3ab845aa0c3067c0ab448f8c1a0ea4247505f9dfa0af282ec1af2051416e30f84a8a053106c8145059825a0aea82bc0430159096630c816b04b20c3a35ec75b0d79415636287b0a0a705a430682f08d8305fc36080d6a0a305a4247504f96462cac2b0904d080e3e961c78fa4a09b0e9c1d98f851675412e0c8819f02b1412605b80c50436156c59550478a1a411602981dca087067c0ad50418a1a077281fc67506b940f60cc80e2a07701d47bd50398766102a81bc66108dd40d60d7902ca0672c64818c1b7205140b633f835ca05719ac2c085bc8dc307ac10d46b38d661c4a109c35d04261b8438850278d020d723d5c9f103620c443d5902aa02b3bd40bf47ab93e21eac4c39027164606c4188841508362cac59e8b190d020d7438986c3155e08cc04c80cf02fe406c80a502783620c4420c902a8f5727c4816834513e206c4813807503720c448178b19067a1a041ae901305ce1c4c38586c30dc640cc1188afb0f562cac0628f792036025481847ab94a6156c05e821d04360724583812d02b2042c0c18def0f563142819c1b1167a08d420980c31656038c2058095076640c680a817ea05f01d40dc81b109562cec59a816716321a041ae8fd520261c4c23a86c3167205f4097810b02b1409e4f89027205b06c4188902b963240a63408f5706b9409e03a8b2303722294208841716562cf425d80c50ac23de42068f0d010e0e6c1c8833d01660d440218f4f02ba04b417250258d620362811c16502fd404604380b29feb059c3038ff48f17131c3b5878aa00f156c10e4fed8a1a3f12360c6b10d813f9e0cf815e9fcb1e443b24faf87ee0fcc1d984b09f4b3e9459c4fa98eea1d8a7d2c4751669036e20d80db1f193a7674e8c4e9f3315842064f8f89f640427c4c38f08dd3e163038f5e9efb19cc2624f71820e16441304f6b8026007c08e4f638c5213dc3154f4f86de3d3a7acc04301553cce1b18f328eab17143aa4f5388f63f9274ac3531d293d260df8f849dd70d8c7b84d2f8382401a65ac47b1fcd1eee6828d2e8f7300d47be47b78cf23e623dac3491eb11ece1aa8fec8f5708347d747a987c63ea23d2c6111e910e061b783808f470d247c7479d86c63e923cbc3631ed51e261068f888edb1a047a9476187a632d23afc36f1ec503e60e180f886bf0d241af421b869e086a0fac1bd03e907de0de81f683e706f40f9438d86ca0e32152c34d0549075e0dd81d683ab06ec0ea41d38376074a10ec34f04390ebe1b383ae849706fc1254249837e0922122c1bf04890d6e1a4835a86b30d241ac435786920d5a1bcc36306f11c5e01e8eea86eb0d8c1ba437d86c60df2211c36908450e261b2838887170d941c546c98e2e1b2238ac7170e291c1e38b87068dd31c5c374418b8eda062a361c76d0d851c263b6875e8d671db435946af8e121aba354c7090d511bce38486f280231d8400847458ec21d123a7c7610e9d1e1e3c487868e7b1e2439e46e78f121b9a370c7890dc11b5e3c486d68ea31e743a847578f3a1d5a3c8c7ab0f511d763d5875c8e6f1eac39b47018f561c0236fc7ab0dbd1dd63da87748d371ed434d475b8f6a1d6a3a9c7b50ea51ce63da87388dff1ed437f46f78f6a1bda3c2c7850f211d663c287588df71e1437d47438f2e1d0a39ac7970e691ab63cb86ac8e831e943a047718f461dc2345c7a30d151d263d187488c9b1edc32647798f7619323bbc7b90c991dd63d9864c89ab1dd426a47738ee613523b8c77109a91b3e3bc84d48d9b1ddc26a418b8d9a062a365c6cb03151b26367818a8d8f1b240c5469b8d8e062a008c69b00211a5e34b80108d271a4c008468f8d1e0042345c68b00214086023872485df0d2c17742f186960bc21d8c36707610eb61b383ac884b0da42124eed888a3bb2805c1c3201534a60db8d289fdf0d447f74f17896e3c5a7e3c65b1f8d3f160e08fc49e4b0dac7924fad89723eb27e8c1c31fa13ef61a88fbc9f930dc47e4501f89fe36f27c6c1b51f1940763408f509ecf0dbc7b34f738b223dca7aec36f1eb93c9e1b18f269d8b0dbc7624f4586ca3d12783c3511e0d08be1aa822e881f12ec20741ff838607fa101c1c3040508060e182009dcf0dbc77344a1896e12821e6c36f07990f1e1b783c6878b0dbc1e2440989761022203c4bb080d103625d840c85730d4c15c42bd86a60af215fc353057d10b61b8842c861f0d44187430986a20c22183c351060d077e0e081de83b707040ed41e183820782102c1c30409096e0e2825a84bf071412f443586e210d2217c371085d11c625c847088df12e4237446d897211b215bc353056d0aee1a982ba84c70714131425d838a0972130c1c504c1081e0e18206872b0db41ca43c986de0f221e5c36f079510ce1b8843288d312e4234446b897211aa80dc56114bd12a625b84a8894b12dc25244a3896e128a253c4b7094d40161b690049a7b0b8469e4fc386e23f0a7d8c1c31f613c8625c8f209e8f07147a34f2d86a63cb2155c1c105553c060238f00a033363c2248d9ea02f10e4626501582ce2cea7cecf9d06f51ae63b086b902251b563ce86d48df31e7437c501388e6) (ReplayFast.packedGroup 6 0x16f417484d9218a2f3232bc2c106a216ec1a182908a9b436c5e8854d0cae0d443c7c26504ce0cf45ec465797862f2414f878f000a00345e48657176e078c868837a8f1f2f0c5e4829f17d21e3c5878bc9053e15f412386f10e420df41ee8bf88f1f2f2414f90d70caf0b0432b83530cca1e3c0a68bfd0c062fc42f08b5a961f2ff43c7c35106a62c145a78b45051e2f6418b89fa8a9b2f4407582691f81045685690dd17be2eec5f68b0f04ca1e3c5fe8287050a2f0c611843f17862f648538bcd17f214b410590e3007a0d441be87230e3a1aec79781150a9a0cc4867c32516bd430e39186bb02251e3e5fc90ad17da15ec86e8bbb161e09945ef843d0f1e433c5e1835106a6098c00b8025218616b43108f2b21d1430e3c987211e4e0f3c059478f97f213a48628bcd215a2fb421e852d0f1e001486a8bc305062f64312820b21ca1c84871837c8f1f13a48628bcd0a5a42b45f6843d0af609948708bc305062f64312820b0b5a43943c7874f1e5e10947c38487079e430a870c4e9215a2fb421e857b04ca43843c985ad0c4243aa870c57b21c143ae1a8862521d30d0c5ec4b0fa15a0d441a9825b163209740728587161e439e1a8833ca1c31c8487083cf1e4d43963c0854d21c70f745f450e1887e1d3c39084251e4e121c861c3d71eba2f92587cbfd17da2f7c5e18bd921862c3c5fc50c38cbe195c31e4b0f889200f41a882790c4a3cac5878b1b0f260c5c86150df8da2075286ecbdf21b713e45fc4c2381ca308a031c04d00c53cae220857b1e5543161a8835521891a4634883aea1b316147dc50d7806e2eda611c0ed06a20d4c85682630b0e308a86ac0eb01da2f448568beca1a73db41bd472d806e0dec7b680668d9b1cb436650d18e461aa403446c78df21b1a867c35106a6433607d8262a1970b245ad50c9892210b2863c449201943160428206a17b14ec0488206979342f45e450c39f420452860c531075d42fe211872b8e4e1caa85ec35306aa3ed285dd08f02f942e627f9020a16f12447ae50b580fe14c41d84b69862e0cc45b445018a023c92859c325157942c60d0819302ad42be2c285b8a15b0d441a990ab820e164413146db808a1c920fac003000a07d436d8248a1531ba43bc46cb8dce1b2a853c35106aa426a840c57d01d642041659008a14b15f40759081059a402608990090b55428e18b8b0ea14327b44f5831913e5426e04281fea11b013c1c6508b8afe03d42115081848e1ae43785075869618243ba458b8b1e162a839c6090c5541b635a8112a0d704bc0ac5063811602041f950519eda0dda827c1730c3e129257dc67315f5413605f80c1005d1ace359835e85df059430482ee9d870ea42088ec2a09306d420a908c8b93172409382a4a0670ce40f5906a9e9b02140e18f4ca05f06c40b39015a02a1312815cfb1038612a4046816d040a13ac0175027827211c2807c5c50bcd0406082810103513aae7668cdd07b23aaa4d9c419082226ca7f2c0cd0ac2426a7d2cb9d082a26e277fc99f1cf310545bd4ba1974210544df4e61824e1724831870e955f080c2b28aae9a3f15b4067840c8b4f13ec1bc900f0b4d1c06380870c84373d9410d4c01836e409a59fc60d20a12cf62c385bc9677059c7cd4b39817606b420a906c81af3bfc06b4b35807e02aa595c04d03ad2c8e29c8204930f261c0be473d8e7a1da258cc0fb04b52c3609c846e960f04bc2374afb898a3f9431449f18766193c32984a7894e066478649878d861c1236ec12f1f11004600886dc914f03142b0838f081922961a890808f5739e468f84491cc115162a28b1913e21eac8398daa8a8b2c644f89073114a2c8c453809516321a044c38b3d0a8a27c40d787ab21222bec0b181651f662c32529c32d2121229e45288a71645229658c89f120e61514452902f13e1261e8198987082e2c8a4c3cb190cfe15144f881af206612ac59d841302ce2cac4c3809520e642424c3d03b114915164f88b19035e1eac59f83310cea40fc38986c3130e2c8c5298b3d0a8a0254848907502c6059c5868b3b0c3e0c3457dc085114a40cc2088b2b046203742b08203155f14ec786454593e22c641988544914f2294819841120762caa2a2c7ab155e15144534a53930e2c8c20b9032930f27c458c81af167e40fc38586e30e261b0c3848331114a3f542398987167a2cd4258807508ea2ce40dc812f0c1e05640858183012a22943d5823115f62abc07182e50332412479081e903d6124c8454987a066104c59580c5209a3e9420448a5a056261c58c903308362cf434288a506aa0d4c28d8afb160e0b940ed8a5305920724600502b967e261c4f88b19035e40fc38987090ed640cc20d8415083234a48278b3c914f027c65748a5a0661eac45388a5082a2cac25d85610a36148405a902b0c7940ce4f88aaf20660cb458c509f89b213a42de509d8a8a39ba84dc39108194266342863ea12f13f42de50959f620fba836c0d70d621da483650719dfe41c2849c75d0ec942461ae817f211f1b0c389508d8176035a845c30d161941a60b2832520d141f62aa80b90ec61da437186b10f0e3e4483e80d6a113194432c863ea10f1abc3c150858b9e19aa841c3a90ab6100a840c6190616162e2c5866aa0ff156c10d507d841a15c283dc7130ed6132283cc03b014941de30e830ca0eb))) (q (q (ReplayFast.packedGroup 6 0x45de07d825ea2eb34a47aa9150a0f71a0483d9150a2e718347d4517195562bc42cf8aeea2df0094055516d820210d28b5c727099145a62e385eaa2cf00dc0338f6d0f2d45961f58ec4958b459419583131589459655e831f15a9458e1ee83e1190945866da83e31911457e2d285a315f145762be8f8e94eb29d419c89c4a2b703ac88a5159948e27041988a36968f2fd45a350a584ee4292840c27721013cce27c8f3280c7078c0314bbb8cde2eea377c4f70ddd1d5623c87549e9309c47a4515788864502898c1032261449e0da9126a2ab037c59a4b5186a22d42841c0bd2105123e0b4848ea05306d481441f3841a07ca8a9c32d20690bbe19282eea07f06bc81f47b38c3a1eca3d4c3630f5145463408358a29f03147cc514da29a453c47183171025453e18c83310fed453646588ff064a1fea8a5c1c11abe33842248d4ea29301148a3c3e92021451620a8a7683e701ec29681f2a28711141bd514189f60dea89fc491079544f607b811ca2770edc0648408961b175c58651398a0e142433551378b0e0a042de47958a1a1e525ddc47b17751cf6263873d080944d6330865b0b261572899c5330799015e02b81a8a26306740cd912f8b160982896c4bb018a06a288cc479223144ae73183d71cd1283e5078413141544a62b284f2a24f02e420d80d71f19294e0d8868114a51ed634087b4a24b021410251238c2a093419d830b032e0ada607cefb02ad303621d8447088a3034607512182ce446a88fc4751fee424c261511d836205f288dc1b102fd446633c900ea22f1dbc38a901c980b306483f8c04a22b15f4123511384e22f4a571c41115c54446229908aa21f0a0412f4a8988f22a22606cbf51819443624285bc95172a0c2098a8aa1cf439c5e2510b8ea61e62884cbc517fa2fba883c679205d44165e9826d17b5440e5fa8beea20300d47a050ff8c7a12c24d6c0e3135943f608581a3032a0562871c4b90976438a87dc2a705c92d0e37581bf0ee209242948b42a1f3053c5e250f78e3a3cbc2a34fcb82163f2a87ac085040543ce0a58bb8a1e30a9c12e50ef8d1a3d1206dc1b501b543b620a8ae8a1d70fec4d750e9896e40f2873c14f17ad43961448344a1c72f2c8028be2a1c306dc340835f1eaa34a24d6c3fb01aa26b286ec6d103ad436e23c8ba2984712e425b8c22a1af03ec13050d58b0e03ec1438260a18b12dc25750b787d63d9a4d7c0510a0a0e2a4d6c4b9096e12ec4d68421135d1d2e26287279fc617aa001c3d70a561d2c39387350e3e0ec4001879ca15b1c641ba5091896e0fb425746998d321c7a83fc4b709764196048853b07993e861f38fa0a07b18e425850278c4212c27e1c01d01553e8625b84bb078e0f1400a84d90e493e4e25c84b717c93e0e179833c9ee702f483f4f5183623e54263421b8d023d4405e855b04353cf6782835e9e5719f420d8f951f193c8e0268eea9e0b3e4c3884c2381fa10d25fec4b9096e2fb25fac5851f852fb607e842e97cb0dc47b94bd180ea08f25e6c61f02e60c323c6c4fb0f1a1e4c3758721000e0dea5e1c6750c0e41925ddc59d0f6e3f8c2f34bb786763ef25a8c6851e792d26075857d04e2044c7c18248968f04047dc4b45831a40f25a1c2e704092d0602881d4967b14343674b01987e09c46164afd89d20812559c3fb13552a6630984a093f313840ee49f58a760f2a3cac21f03b903ce03e83db014501e61b480f300f21a2a3c7c153028606a237dc2f304c11ae603e852b0d711bbe13c8f2b02ee1e4c7d08f228d9f0a9c0ef46b987b60eba32bc12f08d5177e32c86510bbb16dc31e45a98bae409a2a6c07d0a560f6c78283ae8a070a1c59e4425804a02ca1a3c1af0cf64242175c1af21210ba607a857f084907d6075810e822b1c543d040ef81de04545dd81f517a10b6e1f590b685af092437986ce83eb07d45ec42458cf60d7a0facbc906a20d4c1aa90a7179a0ba40fa8ab31532072451a41f584162fe20e7c331158903be08a8bdf01de2f545e890e7039e0d44144828b17860d0c5fe857d09f600f407582650c42074e2d686b90f25073e873828905162f0c2248bfc81df2eec2a681cf01de0d441a141cf81de2f445e4829f06a20d4c5ec90a7179a0ba40e740ef81de2f445e4829f05820d441a981d317b207d414985b5168e2d4418b89fc83eb099c5e4829f06a20d4c5808b03062a2a8a0e9c62121ce09940e9828f0b6a195a0e9c26501de2f445e4829f05822ff414b84fb0afa110c2d48bf10f2a1a740a682db0397078c5db40ef97a20d443c785db0cae2fe427c8bd117920a7c1b181cb17fa15f422185df0bba2fc40a68bb721ae01340f190a7179a14b40348bc9053e06ec34f86a50da21bac3b886fb03a6091c28182d701de09145e48217068e0d4c17582ed03d61ddc4e981af0315072e5fc89f917da15fc07a8437048e2fc45fa86f10dde1a9c0e585bb051e2f640fa82e9179a431426ac4d909d216e20fac35106a6073e5a08b49066227d20e5c4f906c62f240dd835106a60d5431c8bd9214e2f3429682e90416135457e81f5039e072c0a68069176d27e65fa858501fa10cc0218bf9092204745f2828f07ae2f644fc84ab161f13f42dc49f986a20d4c4fc8b4b062e2d0a32bcbd117920a7c160835106a62f0c21f844917da2ff45fa85850cae18e45ec82911602) (ReplayFast.packedGroup 6 0x373234bc0032251177601b8f8e800713fc00145b78b6e112421f8e4e8b6f38e42208e308007194c32d85b70c7608d42b680e101ba177419d8003074a157c908906b0512183a2afc6690cce007400f805b23ea06a4089c4ab02e9000e070924b0bba137c26e839b0006010c1449145027e029c90591ea800708d42b680e124960374001400d8af615f462c400389b616dc2ee833b09021364329865b0c76459489284df09ba13d413280d30cd2199c00183cf014e02a42558c0f1df6467413e81a902ea03940068c39188a3f04616400d873613d42af811319da00346754113806a3f040898d7b1a9e36cc6b286b7037e01341b3807f0d2d157e239855f235a49a2006c04f1dd5000e26c916509b613d413280d30cb61094257925b1f72121c51684a90f4200c40068c39000630fc8068c44800730c461a8c371866000c6174c3998d230c461a843d187131a66348449087e31c2634cc690882319a006c39b09ea49a4917837b0e461aa4032800d009e01347e08d00a45f407c6d98db11b6a0f4c9175269873611cc683804d00ca1a7c346855f19da33c4933d0eb19dd157e2af844924cb10fc6f3455f9e0611042af400380060ba2902c3dd2409109600b8424a4c715ec2d652619b6e33ac2208dbea4bf05cc5db525d851a056277ac1b11de9496e8a282dd025a3fc292bc5b724ad496632d86530c7a177492bc5b30ab948f618b923ca4ab0b8c3015253a49e3652928cfd5146d493e62581e31aa93d762b28f5d241949361448158a497089c11a5145829e04fc8a2422b845647f2924cefb02bd491e21b844318e1486e0e2921aa433164490c5245852218e414b524389f23dd2782c67f1e0a40d2920c4810c1d48fe23d8a16a47b05941755217835e485a91dc6e71ee52afe18b832d157d488e33d922306bd2d761908b5ca473006401380b2a33b19a4333919ca46f34fc21e8d2ca46b059c88e52338202164a918c67f06bd48be1fd8b88a45b06dc915c68109923d5460052298b6a180a8eec0a701523bf27decfef23ba3ef2913c18f033e038a8a2c157228a046c05951a38b8a115a734ce6907a2398a5b5c36d06d60e92516d1a304c52816516831906622812516ca2d062e2daa8e6c5951969081e33486670a6a081c8e68089035148962ce847b15f5488e08a85e8a443268419b897e83af01440eb431f863a0c7c509521f822a403a90ec1b70991189e3c88626a437468c017516b8cf2171423c916a8dbb120436e5219820e10ca90bc5c70596461a4adc6730e79253e4ad832b0662253a4adc95b0652262290ac1af0652461a909c39100bd468e334866701fe468a8e6c08d239948462878394a41f37cc67c82711b11483606284088e4f1c9c26251878cf6461a905c0c100bd462627c83dd23113806027804d1c01482619b8b86a39b14d41034135818204d402f45eda39a17b245dc67b06b61c3c3cd91690bd6171445d520786260ca41958a0696e32dc4209841716d9481627c916682f3423c0bc520386520cac51651458cd2199c4b4c083010206a24b3d14512ce25a2900c0450155259e2088966a3ff040c17a825aa3fb14d410151fb811a06a28fcc481160d47ae77d91eb005d47de12c833c977706c45dd51f58026007405951f391d2104447651cb8272472c15f51f1823e0afa8b9d1731fc147be0b38f1ea3db0dc482789408e4f17143934b3b86522cea8f5c11902ad094616e8250a3d306d420a84c8a3cf2f3425751e5867a18fa8f1c503057547868f089d1062e2a928f0c329062627528efc2bb057204d40ee51dd82de080a7cdc165063a3e6a8edc1c1038a0ae28eccfe30bd1475e83a8609064a1e9c31451298a0e149a4c3c2ef064a05944c345698ad244a28eac66f0b3a179a8e9c01b005202ca8e8c33713ad1bde37b8798a39f2b4c23c8acca39b0dc41b68468a39707141b8859109e5219e432886709e547261659168a38f04b41708fb684a3094482c51c584e23612323c60d02d212322f6c13708dd109e21384ae8bd317b432385e8a38719cc26051c18b3a18a28dfc1b112a146f62d1859f151d46ee0d891ba9deb3bd426151bb89861d9404f86bf22412e660448202964b2e642d18b24a0ab18a482a817ca37316942a251b788423b528dac679099146ce012801f01a146c61268f2ca35f04e415f5145883245127fccff9098d46b601b8ceaa237377c67882711b013bd677a911aa3570cc48ba51a9849a2eda350c197057d1a3e350868ea04706c419090229eaf1a047ab9150a34f0a5c1298342a34b0bfc0d451a3820606a2607c4df09ba303a8d0c17302d610ca8cfc13905792d062828b409e333c642e45181820646023d1c1af06621e8a8cec101086529fe2088a7e83070bcc14b4181830206140c145dd8cb6194c2ee519b821a3fea4c2cb29082a261237bc6f70b91466602c81de8df70a1437d51979b9633b41388d7ca32b020c05551939ee20afa8c8d1631b7a463e1ef8c9096f312ac31d4b7196e210445bc518d82e60c3a8c5c05d03b94626026916696032c0462a49b1936210444d3518786b6461608a85eaa30741ec5c04bbb8b8e2eea8c0c2f504c13f0e0098fc2a2ff377c1358d80a2f345e455d82c315a545f61eb8796a0f706dc83d47a1810602ca152c7990f421bdc38a82a5030e0d6a8bdc2f9040945e616382d11569)) (q (ReplayFast.packedGroup 6 0x11b295fc1b1098d2c0e1668b02a36b06d48da52bd825a46627cecf9d022146be2eb91aea577124490c52b9871e4a1295bc61d061d4a6694c9004a56b12640ba52b3842a07ca24bc537092e0f2a958c0910a76080a957d27508654ab624c84aea5571614954c491086546f613291bca54f39f42248e628547173415152a588ee17aa81ac317206942868509207063e27fa88ac3ed2041074637581bb0afa03ac3b8868b03a24452951c03d2185421625c9084a4fb162c1315009813e0baa4fcc57b01da4022490c22503b9119e2338394904f23b441382d512411e1e020927c81f3087c4fc80f88ae719dc38787110f361e1c2b985eaa543064c0d08158a4f3065c185526f8cea47ee0b382eaa2272f148898bfea25707fc04491faa0fb0b5480e4ed78aaa19f4036841b1f293b3633e806d083641f268ac49308591a5e68a843f1c6d16de2db8696964b49bc8dc8b249cdf23a4473802e9cd339a48958e6e9d830dac3b04d0181ea49e266fc3dd19bd33761078c80999f0f7c1f18ddc87ab0f546808ec107b6333a1eaced719ba0f54766529f89c21364293529d89ca1374293529b89ce137c29352658386499294ccf2119a54a2e2e682ba849f093c15b4e939d2636f2052c03902ee029266fc3731eb60f7c66f5131825a0d4c3358e95057e0b741819130a4ab16d492a4f5580da3d549185015836240520b8c17125154a5e2e591f8a52705cc82d843125254a560b992938c3e0c2a7c4c7b106bb1c541ae447f8b9611fc7c45291822a1792947c38f0dba1984203528b82da00ba92ac68324a9423e1dc928a86b7423c1ad528d880e1024330819f08e14a2e25583eea513184c254505b82e6416a30bc6170c3613ca943c5611e194a16062840ca50714242e784f28f271d0c394474f8e9e1e4a940c28302391cce3a08732a4ff02040438f0ca4fb03f4017527b806e43468688378a4f315fc1234495892a10cc21785cf160d01be0378fb6876314ac1d852778da22caa7a8c55308263d427abc1b71ead27d61a985cd0cd5147e04889f48a33147c28c84f29647174c23742fb85f62c8a4a4cceb04e235ea454c58b04b9167e2cf89331292168c454459fa37224c42cf889ca37316748dc52758b1a162433552738b9e19ac2c68470a4e310f46f14cf7889233da937cb95163e167c5c945c18a1a077a178c5c105e141a6337860920d2170431445838e861c722c0c5830b0219aa90fc1b30cf6487c1af526d835a0ce404c817ea00f18541874f1d83660c541ae4e538616042430f86190859392605e90069c671afc386835681b306cc06c46b39c92394c21e8e3285470b8474a40f381e63c7435c40d98d660362121c243054549ae28e926a80db19f4036526b8a4602d2325c38f1a3d15ce325857280db06d420d84c8800301b4000806aa4d3144c33551bda37a151454685a5152d49960e0822ea0df41bc15f519f83660d72854c34f0ab642a410e5193825a055a585c1b324452b062c2842c86370c6c5858aab06262b02585c327062a2c2a18dcacb06362c528c2d18506bd462e28d85210169455e09c8b0d1e42145c8c941178a3e146405a4111822e00140884f518cfa3d428a1c0ed01d6387a663c0352285018e01a80628ddf00e43774cbd806e455a128c5d104a12d4e2eb919e8a2f145c8c542d7837e0b5a5a5c56d0ac208d252cca5916a62d2c5b94b5385920b545a94b4b859a2d2a3b0ccc70ec232f264fd265193e0f741f08c9c993f327c1f18e2ea4cb391c71b83df1949496e33c84c4a4973cc41ba477d8a8e1d043be4e2d87a638b2919cc7f1b5943068608ddca45f2ae40e48a9ea3970fac8084e93990a08346b24d4195ae104c56e4c838daa1c3a63fcc7f19052afe5638abf13b132f665e83d507be3a4a65eccbd07a2333263fc20f041631fa641cd51190534168e58f20800701d400147bb8f76341422284371a8143be8778718a35b110465b514596de0cb450b4d1190ae0cb44784a85950a499467d4a85887a11246794a7f94fe105c6884a67950a37aa333d1451b39000e333800294bb0b2c52e478b82ce059453345718cfa1e2c2b8519d849a3fba8a2cd61041a3202703ccff1c0d4306644820d1ad5403656382c9156d3e3e51b8a45059628ca52cca8114d20b2c52c4f059b3a314c0f18d5c9aa308341078d62996732cc6154a859ade08346464a7f94fe2a12659c20d18791d863b083e107ba32ca688c41314ed34061f083d319951aae3c486ab03e531a68708aca98b301fc8604c3788763b8a618c447087234fa607cacb13ba0c5c56040038006303a617c1e31abd303e607823495db2bb42098ae097232e442098b88981f030c7a146699df63fc2001c0030ccf19a432d86670cc23e7a402c04d009e354234bcd0d1a2e10f4688455f85aa0b3455a450781da10fc7e04427806e4572001c003181e109c001865b0ca63c9431d44278ca6000c32d8c2f0006303c19d831100061a5c329865b0cc218ec28385270c0609f41448b6b074a109c05380a9095608d4329865b0c7615442b680c301c2157c618802b09e210cc402892d8f7634146f384371bd92016402890f11de24b4619c4131e0930c6334865b0cce198401792330ad5109e91c91f523a60e9411a865b0cc215b42b59211084e164a617c63d181f16d48944697890a1a5a516cddd07ae) (ReplayFast.packedGroup 6 0xa3c1438e1b1ce51eee00d802d1012191408e8d1d01b60dac21b84391d620a3c1438e1b1cc5191606d836b06e23bb4696843b1d45036e49888750c8a11d449788750c8a11d43dd809508e60dac1b683a500c201d406d87da9263149443a89310c89216e198926e8c8b043468e8645113e11cc65b885b117a3884194880890b71a0c2ed84731a7a0b842e6823f0c06202431c885a996f227c277802d06de0dc449d832b1c4222f469e82611673416c25846458f7611cc1b583711a3a24a4171882f167219142da85cd19620b2445e4b39812a24ec404833119722dac48a807516721f72658d2c5088610dc7274939832e056a498c47512611eee3dd893925d61eec23a890492730dac1b68371198224e466483db196232da660c36d06e2330468183d919ae114c6624cb188a632c2664c36b06da0dbc1b88d0892730f8c1eb893899830dac1b683711d4a114c743493986da0dbc1b88cc108a633223ddc47311e224a43dd823f08e611ec49c8d3d117a202470d810d1c4332e448a8b6b00ea1f74417841505923d5a70fc6bf0e1a300270dc311021a0cc4194893b113e16d417182929a171b0c91a47bb90ea1eec68588089a3b24a423d89389a2339d421b8e66926311e44984d0b8f7611d44034d0386da0dbc1b88ecb08a63aca3ddc7bb08f21eec43a847b1251261e207887e8f7721d43dd802d00360dc442d89871a06344468584370886386c68e8e75050e0472688c47306d60db4498810d074a149403a892f20521f6a4c3c4751a21216e4948939021a261c196885a930f04343408cb9122a342c4c3893502ce46942098525126d261e0d8836f06e2416c46c8165130e3fe449d841108aa241a685c36b06e210ec2228e5e9a133a342298e809a070dac1b683711cbe114c72d4cb986da0dbc65c920d0fb932e681492ed126d240685d919e90eb11cc47847bb8f760dac1b78ec110e923f646c905b126923d633a835891e7181c33a862891e30db41b8865691db026417547bb89de13741b888ed086e11143dd86390b7e0a3c1428d0a8f7723b42218437005a0dac00d83710f764a0471248ed805a0dac00d837111da1eec940836b06e2387c21c8e2091db13bc26e836b06e218e42df828f050a342421d8e1e91d306743354893912616a444f48cd85823fa2458c8f910fd226601c90808e630fec96087310d7121d61f989048ffb428c76c475d9d561d7474783db19711d761eb83e319951d4e29583d70a911cee12682b9056e196493c473989f245f234dc4f9041a152479887968c8b1a0c91441d78a0a075a2d2c6590c79100e46485a9127507861a6834f10dd04363fe81b103c204343b185a500ea2dac24288f10f6e23f2086c75b0ea604344808023003600b401485a5080a100c737845511ea23e443a88ed017a034c1a7807516d611cc24288f111fa23a433c842123463d4c3fe91ef06d60dc40c4812509160fec76984f7098731ac7758e9688ab12ac971440586da0dbc9064403879e1694086890111f221d41a7836f06e223b48f9855b017a191447a905b15f623343fe88f102c606340d8873b09861d9c3b187650ea21ce434d86bf080a100c7cd889925ba23cc22a8127116201d4787810b02f60f64225473b821a240457d819711e20db41b8847308ea4b7a322c3cf23e623b447c88750752420c39d87390eba1d8c3fe8f5f0c8a4afa57dc36f06e24a223ddc4730f75043608687fc81af06d406b84c6821b340c08688fd0cde23a447c8875069e0dbc1b881b115f613143b1876b0eee41d496a4d0391f221d41b6836f0aa2156c20388ec95f711e40f0d2dd11e504360d8867311f2008c1b584e506de0dc4478909320b623340b283250c12043444c92e111e611d42628afb0ec61d9437f86bf05de447411f810b0882112469e82e31c620784458829f1a05424e478837111ea3fd424188f29feb06c433984751fea424c26252ef86d60dbc8e98760a5db0db41b7920691f31ff420788ed0b4a08c47a888f8a5d70dac1b783f2a5d30ab40ef4ec186de3b02839c54120e51f363e685a90fb94b9e33c84c108f24b743ee52e59f2a13024a1c6790cfa250a761c36f124a2504761890ca5c70dbc1b88a98a5c30dc424148e986da0dc42e385c5116216a447945a58b4a23a4014836b00360dbc05787608b4b00a41b5801b06de02ac1f9410d821a169482a52df88d623ca96ec36d06e24b6e097848108d54b661929072a5af2dac242929c881f15b420752d5919a181c82d88f4881f0db41b780cf081d4b4e1b583711dc23aa421e8ee4a51736ac321c6431bdd481e2b08406a2c3093494548b9917216a4494418383060a6a851c33121413b66850920721453a668b191609bef0c649124df59bea33ec1378ce49beb09b413c8d8a8b07160c20e4cfd99fa37dc5a48df49a6f3a6476c84491a6d46960d88ff89a0b023c1e64949929236fa5d6c5d71a090ac615891a4944b28945c091ab17594b4624884b0a59f102c94c52cd87ba0f4c6d952cb820e3c8271dc3d71c7534962c284329a330224045853c878303241e047ab8f564b2c68c84431a494b2e22284471ccd4b261aa80c7011e06a2963c33716c52a4623d847515214b1671884391c714b0e04883f2a5830f7c01d8378849315f4124496192ca0b2c4b043c187823c32062c0c5250d120e09785cb0906)))) (q (q (ReplayFast.packedGroup 6 0x113c82d84ae889f104446943e5a5c6027c94e92ed05e2104448c83e507a24b7432243e5a5c64a7404f92ed08222464178836f06e23b2421083d9a5ba24521d4c36b06de0dc47488ec9087a3b3a1aec6790981027e04f836f1b9906161b5836f06e23a2c21e8ebe82ff0dbc763409f879e02e427280db06de0dc41ae905b0cf213043b486b1030a0ea457d88d3013e0f64364844e813f0dc41b7905b01721fe40d88afb02c6184c272867901b613043b287370d7e0dc41b7905b0ff20f3c011836b0036212481591d3013e32641f2820b02fd061627280b906e20dbc1ae905b0cf2036c17883cf09de13741b585b909422394302859d030a3a7a227d0490fa10d7694e92ed06b90ea6976929c86bb0d7448c80db021a214c662880286bb0ea41ae84e509d60bc41e7836b095e202c74d843d19690d761b883cf095e3b421a5c0b909ca0c448cd884906762102178c85709ca043433d837106de02e446b905b1256201c0f8c167065a40220e8c33910ad06161e883d70c4e470a073c2d5106502e605c84e501ce201c2ce866f0c1207443f68323244a18a40c282f083a302e427280e7100e05a447c87f103d61fb20b4c609036e37da036c0db081e1014976887f0fb624bc03685551f51039e05c8169102902e608684e502d202e40d880db0cf213143b78715062e454416a883a81730c94272866f0c1205a406d844f091e02e42cf889d0c521eb43cd85e705a2043205cc265036202e42278911091e0c94272866f08e2039c43f88f903a2154c2ab855906ba113c49788f90f7e0c94272866f0c1211c41e7816506c21ec43148f6325b2165c3b982311e5e1f6c476854883a30c94337860902ca0d2c3bc91d70d8a1c54383859b02fe23c43d1889905dd039e192860902ca0d2c1b5836f0ab61de43628d0902fd02e6227848f064a1394337860902ca0d2c1b0840f080a4bb443f87db125e06b405c85550f5e1de48eb86c50dd21c1c2cd817f11e23e4410e82ef00f600e407381f103a241b23d7c0db1e3d113e27784dd02d216e427283250b3a0b9c1b58371089e3f5c1a0866f064a18242ce86290f621c543d782c10f4604323d7c3250b3a19bc30486290f4e1bfc177823f052d113e27784dd02d216e40b2860909ca19bc192859d20d218a43d386ff05de1ebc36187ad0ea2036c0859055089e11340c081ad01ea036c3e5814d1bd91f2e01d807b037a0d841b68c551b96013c347c68f00c91b86946892488e305a4238860912522432238c16909ca24a448689050cde0c942ce86290f4e1ec437f8715207e23e443b9033109d05a6238816915f61154364c029003601d40598b4488e3139406d84710f8619e40da84c50ede1c54086907d0fd119161b5836f06e23a4475183a908422452247c4e506da0dc4364416989ca05a4247885f0cf2036c1b5836f0c8a24241f980951016059419090148c8b19e406d86e10fbe10640da8645099222143b788f90e2a3c72370c36d229e246408684110c1b0c54818448f82d21834247810c8c8b10640da91b5013a41c2247c0db1a521d8c3ad86e1091e4bb432247bba0fa20aa370c4e501b60db41b889050eaa241c2d487bb1165191627280db12221d543e5460d89ca036c1b5836f0c1a201c66087650d7e0fcc04a902310ad1836272875508e24b74404447181b619120b4c4e506da0dbc1b8894302d224bc49f8755126e16a446184710c1a23e4444855b251a2472306c0db059645d418a886288e30db41b88755126e16a446185c70696036c8b9880e82d3250c06d816908e224642078405102111c623886e30826154c30680db1f2a4872306c8f9110a02f4370885e88e3036c3b18fe1101505a64a184e501b605a423884050c1a154c2aa891110f61d5447c87cb916e1eee16590e08d9317142e388b88c1b250c0b484710c1a104c06d92e48c1b10141a584e501b624443aa88b70b8e45cc40144718c1a0d2c272836d06de0dc43ed87550fba1f342e384710eea1d8c9738413251a1f5a238c5530aaa1f5c20787ca82d305a4306834b09ca036c0da841b00da1d8c23885c5223e1b22238c47109c91b263ba85530aaa261c488447181b601b43b184710d92171c3ba85530aaa245420788808d9334cc795447181b601b43b78763036a0db41b88d311a661dd42e18471023e1b2405c80bb0f7534ce2a985550f7722dc20787ba9a63036c0368763036a171c3ba85530aaa34c447c82cb1ea934c61b6836f06e24a3443d4811910a3b5c3ef46459a560432275c36d06e217142e3864489430dbc1b884b509411396408810d09de137427584e51a620cb44334d3181b63f5268ecd290219342604a83f29a070dac1b88e9708923b5266bc36d06de0dc46998d3507f634c2664d1172439331619691ba998319e47f04cb98cf23f843b286bf0362059c883827302f5100e1b683710b8a100a65bc1b51d99228e19582d122a122561b783710c12181c44a905b1145224e1b683710b8a171c4494935a0fa0432498c2d5235524a61e792ee91e30c947ff48b786da0dc445b85a912291f361b683710f9921d633c80db06da0dc42f391190807171c20147bb86da0dc443785a91101191649a85a91181189e313876481b711cc478864501b60db41b88dc708a6378a322c9291012036c016836b00360dc468e8645023a1eec75184431dc6) (q (ReplayFast.packedGroup 6 0x1d4069809f01b60dc43b387630eae1d443cd875b08ae11642f5811f031204941608ff30916042c2258eeb18d60fec4134097803600a4036840501a6115404f80b909ca036c1b5837111ae1fe446e80ad11a619e47f092dd00ea1d9c3b188d90eae1d6c2e284571fa632d41c383fb0b42130a00dc4e5003600b406d86790f6e3f840da87c2805b139406d8cc1100d006e272876f0e2a006c3dd810c8037025c00d84210059025e04b84e4815b01b401484550172235c46e842125ba236200dc76f0e2a02e4272801b021a41f440f401b89ca006c04bc76f0e2a4b74086907d105d006e00d802d80da00a422a84e50ede1c5449a88328037025c056876701b61d5c27285c508b206243b1875b0916048c22485a10cf204940938187023e115c3b286bf0f3600b400d92a4805b036c1b88de080370e8c160809f09ca00b400d837102f6047408682d5030a49ec635418589ca043416a83fb0f8e01b41b6836f0836209c9768409118606648d4417b86da0dbc1b88d3519ae30d40ab8eeb03220354204817b1005048e2ca84e50cf2036c3ab85c508b2047c22b879b0ea20dac1b6836f06e23a84225810b1a060fec2f582c10746055c0c88409104d02b63b1875b01b61d9c3ab84e50b8a11640c4848d0c16122c29784570f360dac1b887db100e02b474b841b082a24bc9768910815b1efc27286790b8a01b4310809f01b60d8427d83750e321c7c78587710f0a0e142d685eb075e01f465c409781b61d9c27285c50cf21e6c2f1402980da027c05c84e501b600a41b0836b00360dbc1b888cf120a1ef482d92dd120e06142e281d10faa06d43db87670eae1d4422c87ff095e02b40c48123024a3a8c66a803b0132025c349868b06961ab438c8e7306f2029427d844c83a3027c03a80d309ca4b7448385c5030a19e41b8836f0172233c82d80db06d60db43ff84af19823aec7518c6f0ece013c775879b09f6178a0c2c09f120a3bdc178417f86de0dc447e406d875201b40bf818505ba07820c2c0db09ca07441ae87670f36061433c85e282ff05fc47c836d06e201b42d483a901b613940e8835d0ece1e6c0c28679113e403c16a881a82ff01b41d480db09ca074416b835d0ec619e40bf810d06920d3416081e107562254436855b0ee90eae272806d069a043416a80b91bf6207c12688cc869b043406d90e083c30db41b885a9017213942e185c511262364126905880db036c27281d100da0b5c1ae87670f3602e40f088ad0b8e4754166881e83c3036c27281d100da0b5c1ae87670f361dac33c817f06de0dc482d81e1069a171c8ea82cb059a23e41d587770c0e20ca1d5c55b103107861b8836f20b6036c27281d105ae0d743b28791030a19e446086070c52078447c832f10890786272867905ae036c0e8835d0c0e1dac0bf81e110de156c3bb85c525ba22f21d4c0db09ca074416b835d0ede1c54451810c85af061427280db03a201b41b8836f0172239482d894106ba1d9c3cd887509de13742dc836d05ae23242d491b712750b5e166883a830b139433c817f00da074405c80db06d60db41b783710b3a168c2d085990b3e2394201905b12820d743b3876b0eae06141d582d711920d341d4843d09123a0c200877687530dc41b780b911ca416c0e884b11da10b5e1b8836f11ca416c4a080db06c20db42d4824d1276108475a84591c460e1409182d685e3027c05c836f06e2233c82d890882ff074427784dd0b7202e41b7837102fe3b741788b3911a50bc61b6836f06e2102420381990cb612a4258417f80da074427280db06da0dbc2ce85a1030a2494207840525da101c44787e5128e154465b9127036a15342b8406d817213941b78371091e235c499905b0cde24ac30382f102fe01b4488417f86de07441b583a91d160ea40e880db09ca24cc1b8836f0172235c82d892b06ba1d8c303866f091e0bc43ba85590aae1efc04f836107b2074427784dd0b7205fa1d4c0db09ca0744499837106de02e446b905b12560d7433787630c0e123c17887750ab2155c27784dd0b720db420083a91d72139404f87bf06c20f662cd85970ee242b21d4c36b06da3a0a178c349069e22c20e8c09f0172139406d836b06de0dc4178890511ae24cc82d866f1256201c25883f1012a074481742f187b20ea405c84e506de0dc4258905b05e21fe21ecc4e50b3a0dc41b780b911ca416c25883a987ca0ea427784dd0b72027c272802906d60db41b78371089e0fec1ec859d087a112448689251a7e0fc49068f5887b313bc26e85b906e23b8c1f283a909de13742dc844f07f602e41b7837108e2234c82d83d888e30dac1b88fdb01b64b4c0a692ed25ad113e1b68371089e10f475d444f86da3af21ecc3d9084224621f2c3a909de13742dc84e506d60db41b7837107ca113c238859d23da3a8c742842107f61b8449d447186d63ac2227c4ef09ba16e405c84e506d623942ce8eb087cb13bc26e85b901720dac1b6836f06e20f9474484b120b6234c20292ed0fa2106c47043e5817213941b783710b3a2ce447243a987ca13bc26e85b909620ea21f2c0b909ca0dbc1b8905b11ca1fe42ce82f183624b7446c85c51ea5027e17883e509de13742dc929d013e4bb41e780b909ca0dac1b78371089e416c2568ec3075216741e88eb087cb4a7404f92ed079e02e41b7837107ca) (ReplayFast.packedGroup 6 0x7140e181811fde211c0b282eb038a070c0c08fef108e35e417680b70382353410b82190692210c42580b7069e07140e0868118021c4c385818b08061dd21a4c405016d0bbe17582ef038a070c0c08fef016e07ac3fb836d012a48e41a48c0111950d266d381c5038606047f787130d86448446d8613095618fc34289f111be104c46842ef838a070c0c08fef016e07ac3fb832d11950bae17581c5038606047f782ef10950bae0e281c303023fbc17588cb05df0e141e442eb85d60c841e442eb87920c543fd418185d6113c17780b703020d343fb418185d6113c20082ef016e070c0c088cb03d605948198e130e0a1c0c37f86c30dce1e9c93683490fa623dc22a83a883030bac227840105de02dc0e1903f0e261c2c36186e30dfe40cc1f28457041a31fc0c092391b560fb446a8da1088a3f5222bc44f1b59115622782ef0386006406291cb24650f96175844f016e070c7098f7311a23854175840105de009c0e180190a8231fc46f80ab239603121d4cf7311d50bae227840105de070c07383e508aa0bac45f87f5035e49bc6a88bc285d707140e1830708ae025405b8455080219d40b1844f03820bac1d487e688af0bbc22a84010cea07140e183090c0a113c63f90670c5606bc3d887e70e2a0b2447a445587ca22bc22781c11a9a02dc0e48820889f1004177832f06721fea200c2ef11fe1004196881288030bbc05b88390802072446383e5069a238a226c2a310cd112e05b821504650bbe17787ea884304b415f44038b8647c2177c403229a21a40e2884b108e19d481f860902ca1c4c385870d0d861bfc3c8911d05de18a408582710b2a0a6441f440f816e085411a440390d21fac20183311095100e05b8403080210160e4881688070f944214401838235321f8c1eb1a8d0f960e281c103860c2418386590d410d360e1834c87b307ac40e43c98386358a1d4c1c91a990db60e19232869b07ac6b142f183c6356211cc2dd03c307140e08fe8816f078405b834d04720bc420a87c4847308e41188825082620d21a6c0b703c2205c410834d0c1a20721a6c36d062240c2178c239104902de1d4834d0382070c0f082f10ac608bc05b81b507921a043da84c7249e1da4030902487930784178823103860d340138019109602ac86043a9869a07040e181e105e2158c1178199046207143e987c9036e0ea43f190070f9e0c5491585250fc211ec3ec43a984621f4c3e4832f20610d360f082f1069a14940e082310386158c117819f032206641d487e304621f4c0db87e105aa4074389876b0fb20eae23d8f7c87531f4c3f082d5203a1c4c361870f0daa06dc3e481c50386401c3e7831506ba0ea403081e687531f4c0ac810b20021f021a6c1c1038607841788563045e067c11c834c86df401c19e435d838a070423984811176461c2e182be869b105447581c503820d348d782b7057e244c16085cd123e11e490f82dd1136168c487434d91d606d445a876d0e261dac292891f0f6e243a178c34d06ba0bc4188923903864304818884a86bb078411c835d1206104c485435d83c208e420b841112350bc61a684ed03c208e401383c9047a0bc416080c324ca196c329836d09ce3d8431e8ddd06ba240c1d4890a86bb0d74430836f213a2512178c1c124a6037c1d0876105e1036605d80d88753027c473434d869a08f21c3c41520610d360f083a901ce0eac1c383d911ee1a0446f886103860d0c406834d24650f660f0838704720f641f288511096104c81843e583c2030c93285510472150447f89231866204a1ecc3d9070e36b21ecc0e706850eae1d484ab03c2030c932800301ce196c32991e48753078411c83a9012a0e1c1d588eb11ee3d443fd43ab8756203449e816714a621821d5c1e104723004818871308261b0c4009121122d0ea60f080c317a23d0a1c3c31106da0e1442587fb0642232a1c2c3850fd60c5c4234385862a0cb43fb4371836648c21b7c86111ee0c5446f436d838a070c18383090332196c932436b873e0fca1b0c319233d0d762a1853f10d10bc60e190c1109908e6067856d24c907863f7883d10e6400c1ae82f1110e20f40e190c10472104c0f0435d90fa11ec292888a85e30bc44398e1f0fde0254178883d2242220c073902310e10bc641e8873062a0cbc1938871111a0bc4435434d812a48f21a5c4f109be44321a4c67120e5039e0b980e685e307140e1833b1fdd0b5e1d984a683c340ec43c41d18ace08ba0c4c67922d1061e2be878d0b55061601e84fb2149027e0db84130aa6027a0bfc21f046905ee0439056824b11ec54441238836260a08fc01b0c32187428c400d801a316c2bf8c70821b0c9458d40e7838a070c30f830e81b712a42518613096902e605c832b065228a205ccb37066227ba056c9cb14da46ac547409f8cfe3cf204bcd911b260fec6ca406d8d023322016c2850b7d006e0168525003500b600d848517a22daa014ccb318a5008e210844c8037139433c80db021a006c247802d0ece1e6c2f582d51055006e0368097021a06dc96e84e50cf202e406d80231a521d9c3b2879b0d7e472400d817f101222f459d812d113e0cec126919d05ba1e5415b401b821a06dc27285c51ea613942e2806d0052115433c80db013e1d9c00d879b0bd6039c086409f81b6347200dc42109ca16842e2801b080a))) (q (q (ReplayFast.packedGroup 6 0x2fdc0a582a317c213fc88a42a397722ff45f78439006e32f438c87230e921aa488890e317c601343138065003a034c7ac419d8ad201a616086bf00d213f4160826517ee19740d1819d0cc619a487491db05760af42c390d50a06143401c830d0bee07ec151457f97de114c87140698d42185c07d806905a609945fb84b7096212bc08e8621079e00c40238bfd17de2ffc5f085ab087a169a034c26517ee12dc349857f0d422ff430b80fb17de2ffc8718629029a12bc08e8bb9079e00c4023804f17c201a421e90508c5315fc350861701f60b0413281a3032a19c230bc61717a515fe16081a30cc613f431485f70afe478c334462997ee0b0413281a30cc61b1415d85870d92042c31486390a311b2634982c10cc6068c36282bb17ee2fd413284b917e62fbc5e290e321d203ec2298bdb1dde2fec5de820f147d1b1616081a3032a19a40ad46938d260b0435fc62917ee43a4350cbff04ee2f12349c2c10cc6068c0e382bd0d260e7c334861717fa09945f78bff17a62f8413a80fb163210f45ed8eef05ce0bcc5de8bcf0db22fea349c2c10cc6068c0e382bd0cd2185c132819517a603ec338c11d0082057a334cbf71cf643a45e9826717b5191613890c68c570b347a0462997ae2f141398bda830f0a7c0c34627897212ec306461784d62ffa306c50b0729182e22986050e56422a304c03d1f3918162298f448bc72f2c5fd8be317c22ef45f78bf30f52114c87745c9896e12e48898be517dd16fe2bd857d0b4316845f745ad8a5614b45f3907f179d16ae2bc857b18462fba2d0cf9317a5167e9518f268b370b548654599944611e45134597882a2dd22bfc1a3032a0e8c0ab457180e200ba2b5c479175d15a68738bf28acb12e425b8bfd1f262b04889455d88f63f82151c2e10546143482281dd1ed605722accbad0a2e2c32275c26304be09f45e6413389d604cc235455787d602c2175c0b705d620da2aac4192061153e3098b788a9b08346f945418056208a29fc02b102d14be09b81588a3313f42df405780b6015a289c5230a3a00e2287c2ad0bb113ce6d782711af113c6066802e89df0cb481844eb88d22c342e7825e89cf0fa476284d91dcd1396366838a89bf00ac41044dd89ce1434285805f005d0bb6309863c854b19ec17682cb0b8e0a92262d04f22ca416a261c0a701c5130628792688037006c3c344ad8036185a253c01b250505c600d81708947006c93541178036045a250c01b20bd123e00d918a891b006c924448b803619a2244c01b2435119e00d925688af006c92c445580364772227c01b23d5113600d8568886b006c89a440f803641321f8c01b1e990d7600d856a8697006c697421d80361572108c01b1f0102d600d80b482fb006c77e413780363bea079c01b026d00be00d802e8073006c279402b889600ac00c80390592212a01cc01903c2084406980390056060418880b7109608743f58003035e0d5c387870b0df21b8c2e48e4910b24ae4428403983020c4405b833b01ce1fac434885d109606bc81f885b1786059c389870b0d861c24371817d1f0a392401c80f2842300ac00c8181062220fc162884b067a1fac07381af10ba0d5c1088712843b0d0c0c042118d860bbc42a41e1816e0724015c01903020c440e281c1108646bc42c81e105820b8442588650b8a1fac0d7821d230d00660c08311016e00ac225840f05820b8c144828b05ba0d2c04a80df003207241ae88c5115e19ec1ac870d0dbe084200cc027003202cc05b81c103860fc40e281c11a9233846af8c3b006a2d248a583ed1ab50d2e05b840f089600ac0e081c3086a07241a5443585ba0b8c1608181062202dc1ae88c5115e19ec1ac870b0dc63dcc81d88b4881f103c0e080b7086a07246a582c9059a149447d4435838a07047f4844b0056070c1ae8d4700ea11521aec181062202dc0f588ab08ae039c3fa88bf089e22ba015c0b7042a08cc0e281c100563fa40c08311016e070c1ae8075091207ac21a88ab115e0d1480390131f4510d605b81c103920b146a5435d838a07040158fe91122113444b434b98fa119c6ae402b83020c4405b8215038a070c160823504660cf41a2835101ce401c30a8197033a00ac44b87f3035e0d2c2ba8f7f06ba15121a5c18106220b043f981af06ae1c4c36188a1037248d4085807502b100ae0e181c5030202dc10a8233046a0cf41a29007033a06640cb861501ce0d440dc84f10056070400c85751efe0b9403a91af086a0d2c245445988b21bc2201c4f91dd50d2e0e28473073e053c1a58949150a100a245d13d02b112260e081c308aa351a238cc7d08cf08346a344598e8a107222bc18111560cec4634455838635840f1854e889f06bc42d820d1785113605b81c103920b246a544058afe092a201c18106223f54477419b833623a21b0c67506c1090e27c87308243048412142df85be4582200c68124390f9628984668793163468a406f825601ba127c131049d0f0619d919c875315941e043858036085405b8dfc86db3d74942434f85a248521a6c585168d0c7e2238c3686270c4c18f4349819a484a177c1af16750bb633d91c885d70724462421d838a07048d7885909e2137c27684e708f2113210cc525212d085e27c8546831730047b2821c83030bbc0c581c5038606047f783851095062e17787eb0362) (ReplayFast.packedGroup 6 0x47e1a8811f08f9114e22980ed0af642fc302471f95622744553893114611c1e6438dc9041a359a382cd71191e08346f7470382de1bfe0b5802e826304c408446fb83920b3478c46f98322418237ac353025a06a2378cbcd24311ba608c811b07091b9e0dc80c3035113ce2798ce88bdb129c2f646e19fa20fca36fd25d02bd1b661c2822e8dab016402a81a88d9b3fa45a984308d9309c48ad46c7a46e3512362c0cf1f311afe04681a880d3295c52585450596293202bc06900ad130603484c08d4301a4454469380d24b22338c069255d0ac603482b08cdf01a43c7466b80d244aa334c06924f9198e03491308cbb01a4939465580d244ba322c06912d118a603492748b0301a42c0462780d227d230bc0692279178e0348f288bbb01a489c45c980d23e7a2dfc06916a1162e034858a87e301a41f8410180d204022d6c069114916ae03487a48a2301a428845a780d23dfa108c069042116860348f1a8aff01a47a7456980d23d2a25cc0691e2912de0348f1281ef01a407b447d80d219aa0d4c0690351108e5488a8c86b719bc8e042ef835e0c5c1ad9000854706bc1948e3305dd0676034927522d9065616a847b21c1028e2de8bb70b7101a60ca819d06e62fac03480a3012a00ec1ce8bfb178a2f8c5fe847d04860a8c7c58be70bc61c6483f90470e9a4acc5e740a3814601a45e28195029a0a8e034819d221210dc5f940a3977a06742b48195073a108c5f5819d0146014c25b8be317ce0dd41fd87191e16316407c8bce814706541ce8bcb17c6108c5f5819d096e2f9c1ba8f3921d501a6034819d007a028c076843f054615fc12342a3833a2fac15183dd07a2305a151c069033a00f405180ed087e091e8618376814716840ca839d033a00f45f5837300d216ac2d384f91f161c6478580a3048e2fd46088c1507f614ac1d7800f074612e46068fc0848f028c0ce803d17d6169c7c587190b4216ac60c8c25048e0a8a051c19d007a2fac2d38f8b0e3a3cbc39186af0e321d3427c85a10b560e9c2119103180a2f0403d8f35041a07cc2b78f3f0145169e2d085a71851091e0758beb0b4206541ce8c1307f601a434686eb1e1643ac2688c030b5a091a2d3cbf51841134626984d10b4d16b614e8fec8b572fac0ce83dd07a215fc6148bf5182916860ce81210b41169e1d7800b071516862d0819d09f601a4283457f833a2fac1ef83dd08462efa25ccc2717ea307a25bcbeb033a0f745fd447d829a06521c4c5870df5069e4d981a3971a10544d4419d97c20e840cac1a70582068c0ca815f034e0b040d18195033a0e242ed8bb900d244242fb839f17fe2f842df843d0bb90e265dc839b17c60d940278389178a44241cf8be117d611f45ff84fd0a062f4c0df80f50ad200dc2b28bbd09720f3c5fd840306f2034c38c868b00ee3d6223ec03700d22fdc25b843d09f6450438f8785204e498a1c4c1a705823f2a0d3c1a707120e7c5f0438987122ef45dc81a717ae053c1cd8be3009e11f42b4c4f917f511f623e856581aa0f7c77544bba2ea2a9a1c4c38917d512e68628bf688fb2f1c034850718362fd47c98c1d024230221c4c38917ce108e5fb84b7097642da1c4cbf721222f845dc81a707120e6c5f18bfb07f60f4439c87190d1a3c2c8758c5917962f3c10f823287132fdc8488be1034e0e6c5fd80d317722f8c1e9804f0805069e5f98bb917ae069c1c48bf70cba068c32a8195096e0564144828d21fd0e26034854508f601a425c82bd88f22cba13dc3a50a16149a11fc4db0a4d069e2ed85f900d22fdc5ff85bf21fa2f145fe8bef087217745f09091057906760858156824313ec3224079882a29aa034c23f00d2053c034823f0c0201a41d18121222608fc13290fb179601e428281bb178a2ee401a81210b922ffc22085bf06d201a41cf8be109f616aa03cc06907362f8a034c1a3032a0e240ac826500d2067407d811d0026189c5f14069834606541c4815917e601e4085856502420c440d38069097212dc5ff8bef04f610e422986f51746342c5114389847e052c5e2856517de2fcc1ce838908a62f8a1c4c56517de10ec25c84bb17362fac20a8075136906760d38bd280f301e4090c23f034e17e427e913717a501e65ff807917b503c60298b3c80f316b430b8be104f22f140d38bd3047e067409087190d1a03c45e5850d054e3f1403c4121847e32f487940f184f206742d68079073a18145f14079977216b430b8be1006e10f413c8bc5034e2f4c07d8bb30af6159411f806904ca12e47778bbd0ad232f438c87230e3e1a343a486a90eb2169c8718bcb0afe013c23e82a7124e2d5c211838900f201942e380f1024202ec0da86c68c2f09e45e2823f00d22fdc848814b0ad210e415e45ad8aca2fba151cf93181509b6023811c847f01a45eb41a780d20994151826f04da2ffc5eb90f909fa2fdc5fa81a7032a2f145f7814b177208fc871838317d60e947d0911517ce2ef44d682bc847f08fc33181a3038e0afc2fc82e4854708fc15191050546042c11f8bf7096e40f488945ab86f61c643b885ad17f50a8e5ed8bc500d22f5c5fb90e917fe06741518bbd17fa2fbc21c814b177200cc15e8be1197a1c6439187490d52444487185a7809a019406a8bea857b2ee45de8bf7034e065425d90b907ce0e5c5f580e317ce2f8c06a8ab28547)) (q (ReplayFast.packedGroup 6 0x453c1d28ec5078e13a424884991bae1ddc21f84610e5a21c415792528e9335540268402871b14141c681d708a20a7443846ad81c2172434fc77700ae0f92348c0a7026d0c8e6238c4b187a30ec1918c488a6314c4191468fa1ba1a7a335c77d083915661a2834304fa20aa1b3cd4704163532191c07f07f61a44875420181be0036292800c82b704dc01780f702b50286434886b13fe0c8c5094069809e01346fc400d801a15dc2ba823101a6430403a81a5040201a40dc80e3018241041cd870701420e7c74940a18052013c14e80370142019416e86a90e463e2c1b382eb9dd60bac27d85811be50bae3d38eea814300a401b804f0436019c902869f0da2075c6ae4069840211cc00680750052430411880d31f6a0e6c383804f073e3a4c01b80650d521c8c7c58069231e3bac27d8d73192237cc104872b246501a68608029006e013c06980650d521c8c7c586a30d5a1a7c36881b901c6030405f92270cce3fc478280691ae632446ae884700f6333c10480a105d6075c90b84de8403003403a8b45244e15dc1188a6704023dec0dc8fb701c6056416e80c12082146c2908471072a0e9402381250032103c07d82bf0ff619642e8833d043248cc31e887288e3175c2ac856922ad0d9e1ef83dd1921086e333802903c611c47824201a44e06e47db80e302b20b9405f80c10232046c1448181005d01461a980390fba162c8ef400d84624ac406281e9038615dc2b780d304020d4c03a92270372038c33580890182402c2b4879509c213a42eb8395001a11cc1b5839f0ec2014410d8f0505820b740a782a9212e483c121d0e11621086e1218805080636d4004cdb3001236c2028ca691502086c16882c110de293a006c2312562031403a81b901c6402c27080c1040215dc91383530cd615a42eb839509d2136429487950ade034c0af8159074a0b741548047212e04747df872501ca0f3c0068deb1b9236246ae8df310fe3792006c00d1bb2313c6e88dc51c020022006c881001a20140288c871b8235f4019807d06ce06fc3474051801235fc6a98dd510fe373a004c3fb083a1cfc3a38f0b0d520024032400d989230ec6238c55001a0d9c0dd805107f614143a448819aaa36046e18ddf1bae21fe21c860a848731146248c4b1856090c623421b94d229dc10d8a4890fb148428d81c30aee15d43ca82ad003a20ec0ff47338a7211f235cc3fb0d721ccc20e420180ea2d140d285210a36070c2bb8575046206e410080e31076402c32c84e910e21204920906b05ca0a2413f830a90f7023401748799cfe399469181211c3921de43b820f0412383243bce2b041a382209cc3530272175c0d4830508f921d6034854505aa2c0a100c20109c214e423e82010cd613a409785d890e721a485048718a121762437c1b9108e3fc2436c1d9005d21ae18a832f140d21a6196833906422d8a433c6850c790cd62c0858b05310cce1938333066a284a432c58f0525218e3da8b6e90c319147ac485f8fba416242ec19f03221be41d1815a90b702348bd459f8892167a42cc53d007120ce1a288330685215e1cb91492419215630e86190a25214e2ee8f6090a3010c0ae46778cee17aa427c0a9014e122a426c4fb248637ca425c7df1a8921262d18cb4908f046c227484580861e82421c24d0685210604280b2907f09f414481088c0719843298602907b4b2c796483b86a211f4404c569101120e629e84a6905f196441747cd8f9a19aa419c27d061d20be29e87dc9057187c8c6482787e60fdc1dc84b0904719140594253814e00bc1a1816b04a5208602b8394903f18a47dc47ed876e3c32068c02501a1108e2c085bd09ae1762092c125084518c631887ec90371f7423e48199b3e35dc1388ce6902f1a0c31348158256017a03cc07912c9204e16e9058902311f428887dd03bd203e156847c82673d1c099480d9b7611246f8480b8d8e11247ed425384a60c3a404c6190071174e84285d30071201e67a91c51bd9200e4aa8999235626ea400c41516d91ffe51391ab175d1fee12c830f0c3a00e23fcc35509823da23fbc49120c91fd621f844919b11fce31487f182023ee23f7cc7718f610f463c47ed8c6e11f23f4cd1f20c91f9617c83428fc712d496883f28fc3112475447df888a111c75847dd8baa174401c47db842a02dc1aa81f905f204dc0d447d9840a13a413147d593461f523ebc53708f91f5620c89b08fa711f4187858b0bb11f46231842c8f9f0be419e47cd85f206a23e5d1f7005d1f262f985ff08f91f1e09f814903511f162a5876080ef01dc5a147c383021a14247863c8f83145497447bf8b6a1ef6341863c8b0713e41ee85830f2d1eee24285d88e2f1c5c197832d14511ebe01b804d0f5d1c5e5c283391419000638b8f6d0001048e0918b328eaf1d5c67844c5810a14ec7d884c507991ec653a832d065e273a3d7c06722ce1a7c26590de8f271e4c20e47ad89f637ca3d4c3d122ce1e9e27d90971be51e966d283fb1b451e3e0a881410c891e360a8814103511e1e13b8dae8f0b162c01c477981f600ba3bbc0e101ba06a23b9c199033e04223b4c3bb01251d9605a863a8e6312b43984759a2f22a8c55382cb0a891d5e13b8dde8e9313dc272474581e611aa39cc08f0116178a39bc58b04bd127e24f87318a6e0f3224ec49d03351cae2fc828b05c9) (ReplayFast.packedGroup 6 0x36046eb84f901ce1e5a079c3cf001a47d43ca40e79d4e340203fc39f04621e547da887d00dd0016290800d000a01140798005072e453c00684e700fe003428d8521000a01141d0839700c615bc06980f5041604d40738112826b082c1b38da50a62368a089c00d0a361484002804507420e5c03180e10aea0e7c09a8113014e04dc297848d24160a243e54113808a148439240f58226351a03fc00d0a361484002804507420e5c031839f1bb235ac5f485750aee082c6d380f5037a00e409a853707d2021c2e487a100fd06f600c883708f620a209ac5210a3600e429e848f0c3a0d0a07acbe90b161604314888081e70f3c39240638aee15d411881c3214e021487a909b09d220ec031877724161bfa03fc77700c703cc09a40058a36003404a80d30e5a001407780f500c2018c1e783dd07a636ec6b28d4f1b6603742ba8577041601340438da1092e172491c80b3084a47d4018804319d601fc1cd8db900ca1a9435b80bd071e04947bb81e11b7e4ab43bb81d5055e0cf4438866904ca18a48a187b8817b062c1ec407f810e02cc0219239092e172407085770aea146c8a783a51d8a062c10084e90eee0cf42308f0f10e1018e07a800d012a03bc002872d0ade034c031839b00fe35946a78db9041601346d080e7017a06f41fc841d0e8e1aa40e68dba83c31cac096857e839b472c0188064837b0034002809501de03d4031807f073636e46b2820b1b42039c05e83d91b76062e04383eb09320f1a073c095016e137c00c883703d619ec40e80e7039902f6062839b001a15dc2ba85210a3602f42e4883b07f902f607080610cb21a7c417853d032e129c0928f77249a0b9203fc06301a615bc006872d000a03d404a80ef0a42146c27c85830f2e0fe438e8f2f00fe021c0de852d0416151c05e862107b21cc40c584f901a60d0c1a281731ece02a4129804b1dd506f606981bc80ff1cb4069856f09f203d42c18005037a082c05e807f03173c8c1b340bd816e137c00c80bd0ab646240c5407f81a6146c290872d000a03d42b785750aee06f427c87970e3a3cbc78485470e323c2c3a685831e4619cc3108d5300fe0ffc85a860706860b9c41d81f70b8642a20dec4f91e46351a031c00d0e5a00148a782b51aca353c6d885311b66021c0f0800d056a1cb40028d651a9e36c42988db3010e082c6d0850501ea01841d28805229e034c2b785770aea025407785210a361cc42e4820106860cf431081bd1eea0a14147828b1af633ac7bb8d8f053e1a3c03141bd9a9e14141b2852d037a151c3bd868d0da21dc47a2857908a221c41c682dd1eed0ad63c980f48403021c10041139ad21df46b340f58e5a003408983dd01e9044e06f8c4481eb003404a80ef000a1cb42b780d301ea037c61e852d02260d8c15a871b0e8210741fc83d918a213b48b243d9810e148428d87310d590d8e27c82b50e3a3cbc2a3862118a20fac24c84b2856b3e2c01891cb18a1044e06f8c3d0416310c2968087056a025407785210a36453c1d28c470226078627681c5016e07841e681eb10562072089d14f01c215dc2ba80df010e15bc39885c90226080610083238eee11840ea413582fa21c2089c50509f20d8c0dd8343067a18842a3877b0f021a343b887211e8a15e47c58451006221c409a82dd089d03d627c800d056a025407780050a42146c78480df0aea15dc61e832304160e6c6218c4f022603d40f084df106e039c33d81cd906247ec3f340f585ce037c61e8c4900fe03141b181bb1076196434f853d05ea00e461f85790b0218a4626924701ea0dd438c874d0dd61dc40fb81cd0495044e00680df187a044c05b81e107b1044e04a80ef018a0f942bb85750a42146c08985c907fb123c1a141138cb21a7c29e8039094e0d0c2c083951fb2007c08991f487cb038400e80270c8a0d0c1f2848f0b910ad606f8c3a854315642584201832e05ac0b9920b005e02a47b341d58eee0c3c15a87d280d702a434840058e5a08c495892cd0e5a003485380850462426c9588201018a0b9c87a853909d214a40f4856f01a619343d3839b10d236e45ee8d4f1b66172434f816305f205ac17f8da11af600142658f7500d63ddc7d3828d1ddd01ae0358a6b065a2722035c3ff009a12fc0ea806b0da507560268b2b03aa0a843658f72800b353c02692b11b6621ac0f1800507fa19ac1978339141500162e18bdd073636e40e184bd080a00142a344058c4a188c19783390eea28443cc85e4800b1dec3c086eb0d4e01940188005006a00bc67583931f7e21c46db829d080921ae3d886210a8e1e04035c6a700d521a600690a70462426c95880c521ea14e4294856f01a613e42c187970e3a3cbc2a386730b92170c34f82f91e46354c6a683ff0c460cbc19c90a913d11e9e11892b10ade034c3c98db11a9e1df46d94793900a034c201464d84624ac406290f50a7213a4294909b214e07a42b780d3188a30ec5da8c4909f217242e1877d188e0e6c34f8c4f05f2310c3c983750e361c743a08f2f083a151c1fe86730c460cbc19c864d247627a23c9c437234231323bed0eb07f61e4a34fc0e10d3d1d263bb84610dea21c2396c00d01a6037c6258db51aaa13e401b804d0e920f3c1eb8dcd1bb6021c059804319e21cb41cd8dd91ede331a396c09501de021c24b85c91aaa01346da80df01a6))))) (q (q (q (ReplayFast.packedGroup 6 0xb9419e861506a204e40a7814308e61a141608231073e17242e185d10552425c31d82a309760fe42578949223605cc41583d107ba0f7c3bb92b1199908660e482a4834b2f2428840ef81e60b74001819d0272050c0aa81b908e61a1416080010a7e08c41cf85210a36123c0d2809501de11f48ba85c308090676242813981e60b04000853f033a0ff419e82e506a2185409c85c90b86175c1518fd90ba20862151c4ab061e12ec1519175159621244eb430f861e0a8c20ec47b07ff11e457542a395a6279457782a315ed0c3e556854508ee2aaa09cc0010a7e03cc0ce83fd05ca0cf430a83510b920aa41a885c90bae04b40dc80750a420564104830f225a1ddc09c902107490ff6000853f01e60674160828905160b7419d81b90d0a000429f823100ea146c24792a102b241ac2e4863b244e170c43880950b120ff402d83a507da0ffc8ba8405959a2ad45698a37153619e437d43ff87fe3d5c8e743ff897a0ffc23c8ae315b50ffe56989e5247a2b0a1fec075037241ac1188001229e0e5c4968aef15d62ae451e8a9f0cf211e437d419d85c6067419e43e989c213a42ec856882632d1407180490262103a0cec6870aea17c408f40f381e6149403a839f03390bae8708ab515a62b545658bbb13ad06760dc80010a7e06741bf834521ca0b740ac869101cd0676000853f0aea15dc290851b033a039c02287a110820d0c1fe8832833b04b417540f3868a0b040008231051201d429285750aee148428d80f308e606e4240814305ba069404a80dd01de1f342ac819d09623fac1f441a58aee15d414480010a7e01245a281a501c6103c41f8629085a21c40c5c4ad0b9103ce28d85210aee15d403a8289000214fc11883a5037241ac95082b502b203740c580f306860ff632c883a87f33f5456343e9a2ea2b2a190cb5f064228321f2c33313da0cbc4f943d9864227b21e9c315065a28021d7c2090f8d0e36181810304c50e2e18a832d13d50d8e42792271fe10bae0dc8fb721ca056215acb45034a3de441042b1a45a2dba157c3450686099e126881284a719ec91e424b88aa489a109c1dd0026084c36a422b8b0216e2109c7a1168908264228b4484031974591803883ef1ffc5c141ef94b60b2c53541ed972a02b45b78a1712622e4a0f5c4b107ed07861a881a8839b295c43a41bd8086185a0cbc9cd13860b2c4e2418b810a43d43e68aaf09c2016e02d812f072904e65a281a50272038a073d22705ca06e40ac80e701c504e602b900b09c20e5209ac12514cd044e61e820b188503ce0cb883281cf0464023840e81c348cc64882091ae503163818342817b325c1058c9a8167135c27185b880ff0f3424c83f680cf216c0d44019811e05c41e6400d90a21232000c525000100262218426800b110c8ae4001801a025400280010302137c1888681036e084a000c00d0002021c0028009073a314c11885171aba01341cb8dbd006e15dc2ba80dd073637ac5fc8ddd01a6006403383cf1bde02f424b83910b9215fc032812d0d5221c43918581197a37ca033c39d18a600dc07085770aea0e6c5fc856f01a60bac775806509f61a8c6f987430dbe10740cb83f907b1006606e8bf907360e741c7839307b2065c2bf4001800a00241ce800d18a608c428b8d5d009a03842bb8575072e36f46ee839b01a6374c000801900120e74002800d0462145c069839b1bba0e5c6de85750aee03846298d5d009a374c0008f0507a203145fc851b00ce0e54009801d0a5e0bac775828d0f59019e004839d000a00341cd80e101ba2fe41c9806720d6211437e4067814e02a403f400187a2314c01b8deb17f200048b3806719f213ec3548df30e4616041bb87a915220a34307407f805e03dc297405982e612ba004c005001a15bc069914f01be037411880e11bba2fe46298dc9009e00247da904100261b5402c8dd3031637ba02cc0f307f60a745fc841d0e7e1a343758f0b0716134462c84cf1ae60ebc84d82b1001e0b9c1258d888013001400680df17f2377407080dd229e148428d8009079e01646e980870ebe3b142e484e9016601141d28def03161d2202cc3cf0a420f4436d8dbc801300140068d5d1b9237742b780d30efa374c0438009008a0fa40594009801a0014069856f1bba37246ae877d1ba600241f58dee8013001400680df18a636f401b83a50462034c2b78ddd1b9235743be8dd3256235cc04381bb009e0d945fc85770aea453c290851b0ebe3b141e385c909da0804059804319f2002478280590932126c7f58de506ee03b438c868b03de07b457f405981ba19ba004c7af03d6298a002c005001208c428b4009800a071c5e481c1001a00241188fb52082004c00e801f00b2039c2ba85770eee451c03f40f59ad6082c6d3407f8a42146c03f40e7800a08c482080590026071c5e4800d0eee039c079c3cf0f41039e0068005001208c482090470096004c06980e720220fac62884031b75039e0068231208201640e38bc90eee15dc2ba801f003a146c7da81c10a4201fe417819b107612b40ba4009800a01fc002800d010a08ac07981c7179215bc06980df01ba08c42bb80e10f2a3ed484d92b10272012c36a829d10fa0ac417c8173033a039c07a811308060022089cc471892310461f8c4d07f6099c22c8d0081eb310c6d087a50b05039e6da8c4b1df2) (q (ReplayFast.packedGroup 6 0xb2c340901d0e261dac07e41cb866227020e4c001000e072c115852515a619e40e48359154e0b4c2ba89d703620c7455e85bf0b861d2a1b7c6790b4647642ae4359954e0c8e8e88ad48393072c000852515a608ac00383110a7e072456a832313ae12042478acd1596219c2e291cc86472b4c33c89d719821d9c3cd8323025a0b7403a8fb6839300040e5852515a619e41158007062208c40e489d703623df41928767157a1e6c191812d05ba1cec8238fb683932a6c29f8ad30cf206e403a8481159a2b2c2ce81c906a604b416e9193023604644eb840f064a3fd40d48abd02e62b3a0e4cad30b8a014455a85e703921bda191cad300a245a455a422b8002072c2928ad308f62b2a0e5c525039608ac1d542a38b02425a136c24d1f7908ae0e585250372001c18880010a7e08c403a822b091e219c2d9826d0736453c191812d05ba3c3c14382b7038e438469482d50ec61b8c151432380a24382136cbf10dbe1724096812f10e108ae0e5852506dd072e29281cb08e615dc0dc8001046201d4290851b045649041b1422b86460b920e5c4730a4a06e40038311000214fc03a81cb091e219c36f812f06c5072e03a8001000e14940dc823104560d640db82d508f20d7c13687130e164904453876b0dc6072a1d5c2cf21c10dbe000800706b20b5487041cb85ba072a167c2cf05aa15121acc9e506622be20e7c317039d0cae19889d085d7185443341cb86560bac0e5432b95422aec0e482a285d715741d589e684db277c1988af4845719ec33a8af884330cac19489e683972a7c570922f1c9103f62ae8a3c800f001c0008525148a28dc33d8c010e261dac51e855d1381030623d8a3c80c703f41364007800e08c400080d300c6149403a81b9039608640288209232604b48208fb7009603041cf83af079e310c6d084031b59086603180071b19082662181e31a99018e000853f046215d42bb85210a36018c0e38fb520822f24156801d003e03042e4883b095a06e40ba86f4826311242208e5e80c708ac28d85210aee15d403a8525000e00040698bd900c611cc1cf81b90286053c24082eb05ba04c43bb86630cb20aa42e8909710ce21e4104924312922c0488d83dd00d23baa098c51b0a42001c000853f0262172424784ad096236aa098c007000214fc2e18659055217443ee8131212e219c10488270fc62524656821885d715dc2ba82c1000e000429f82e5066a00e443885ab05d5039e33d835880c7001c03a822b0a4a00046d48063161a0d8a031c001074a453c28d85210aea14fc073804509ce018c1b791f907d3196441c436f80020d8a115c39b0a4a08c428d85210aee01d4003800117b236a411582dd064711c41b1422b800e15d42bb839b072e06e4000853f05ca0c8c1cd851b0a4208ac09e811b02321914017839306c70d8c20e847515e508ae83583630f561604115803910e216aa1b1c3ff15dd0c8e0dc9227168a038c0ac8057017e0c3e08d8119005d082638f854482730f741f08ca881df48b4563400781de00040038139146e28c42928a450cf60b441ac870f0e161e6c37180f303aa45a42f58a330b863a520eac1b9000211cc23c8a3f00ea183a079c001046203cc5174139800e03bc000853f046215bc2928075039606e40ea83cf06c60d14310830f244e038c7db80c108e6410478284cd02721e04390820905a60b54553430f8372037405486168413489c7db839f061d07560dc80ef000e01d40e58525000208c40ea812d23263edc104839f08e60ebc3bb80c12082494c7828e950b86458c10ccaa9158e2b7c1a789d883ab03bc0038075039615dc2ba8525000208c47da87591e0a086406e8345067a47d42df86150a1207541d78ff11f9a04bc19183e921e9075606e81b91f46057430783f103a90866929922719023edc1f08473153a2b1c56f8219156d0c3e6408f0524a60a9401d8f8a84970dbc1a241cb9792072c5ea40078a4a001c12583a10372000452280ef2482494423c8a3e849703bc0038075000215d451b853f0a36404c18740f3838e145c724914f147501462af8ad305922aea003c0ef000214fc00383a1073e03cc02842138a521a52028c007073e0e8429080ef02ba046c39240078a3614842bb857504ca03bc000853f046215bc069807507f20a74028852909d2084c1e7824b037249041b1828f05063efc15b90410096113c92185490ef61e0437586a70e42001c2018375189a10f462a400788aa01946df80071af511566338d0118ad113e6de8c530f5a3baa213c4f9249615221fec7810e421e5c620421387f20d4c03a851b01de08c40dc812d2326084c14182b687f301d407780010a7e08c47da83f9037203cc1b1839b027e046c08c920b081e130c22743f984623ed403a851b0aea149407780010a7e06e4920830f08e60e6c1fe833b091e109c905815710de082405f92531e0a06a45ef83dd07f1109e2bb8575034204fc09485c90cd221c4202c581052d0ff61cd81b904623ed4000853f07fa482c0ab886f0686082405f83510f8d0ff60dc92410a3614842bb8575000214fc0d0813f04560d0c14b83e90f090c3e0dc9241074a01bc7db815d00b60ad493f8846854b3ddc62e42a395423924573419da2ea40544eb41399faa2b4a079c06f03723edc0ae9227014e211a077c139090203cc000819d01de) (ReplayFast.packedGroup 6 0x8d427e827b044713f428d85770aea088a3c9c15d046600ac11a8fb702be08f40c8851b0a4215dc2ba8f05045e494c7e782232486159616281cd1d32046c08c8a59258600ba162c2a51902352c2b28c408447160401c8785061e16f20c3cab9058a2aaa004c15d0b8200ac2ed82351e0a0014777821b0446084440f8737248600246228c55187630fc92381868013078c0048d5f04d63522002c235051e001430183f1045d1e160fe822e830f09ac0c3477d854a3c14069925307ba3104201804d1a95001610d87490506001215ec2bd0a891dde4238395874a142c1ca8695081602441174775a00a1fe40e846ff8dfe25ea080c1010351033620680cd20811cee39d8d0d088e38e23b8d031158d109e7829253084e0a92385c5dd00710ad615a83a485e3313c6dc8deb0e16356402684f9006e0bc4868475f8ada1d7a2f7c5ef1bd51d7e067822e8eb341dc01c4757843e08ca35cc22f0465062e2ba85770002112c33884630315141e27c85068acb01342b243e19902494c78283e11882364c6c880d50d711d4625883ef01610e160fd8384898311f426085d886cf0d9c0f18112800b00142f08c2f18a91d2e070817f0e933c14104820f1856078c63e4747896a1bda3a1c233047a030c117400584ca05fc0048c2b188a315461f803b000900260f18f771a9200246af454d992615346ba4741806e019239fc20b1ac111ae119846b04791cee22184451a2d1cb671c8d0d16923862395c4fd0a4d1c86119823d01ba08ba05ec877017a329238fc71f1b39145e28b83a48e3f33746c6471ba33211ba37fc41515cd17d611191fc8bdf35bc1058da888d7030c0e842118bea17bc10844699e42334c234846b0a2a4662108c2110b02146234dc09922410bc61788c4e84c303fc130444d889a101a33bc41b12e112f6184830b03f21bfa1efc5c50ced0cde1ef8e64864b1a6c5b08325170d02e605c833716290d5668f823a846b0d54119c2350465123624684bc8dfb3ec420543198dfa0c648678b848da737ac3698c8c8e170f746ec44e7830207e4017817d09cd1bde7ad8cdf0ded1c062248dde8dfb2da418c46fb883210444cb46f79d5e0f8465d46e7950a4982372c439088e33ca1c2c38503a11b8e292823c8b2f165c4cc467783ca1b5c3cf86768dbf378467a84411bd91b4e1078da88d973774644820f1b4d1b1e3da8aca81c331fc07046b79bae10f46ef4235800208d2356c70120a51a966df8db9087236da351c4430872397a279cdf509e51a7e67484451b4119368c8864c8d37281450846958ada484228fc51f08151a465a592108d1f21ec0d44687a52a12c2335c415159119960b884a88cc712b425245a9a59e145a24ec661105d0f1e2088ae481ff03fc1e3445587de1034682427199de37541388d7e84bb11542d441e1a27e13a49544101893a0402081c10301fe078412e45338a6614dc2d3929e8c9b36d46678c888c7714cc3eb4623a1c22c5230cc9a3134e10545c5460f963a104c5904607930a106c209898084df09bc6c045e788222ca22ebcb2708262cca2eac339065a2c6a103c409080e347c0c8819f040d080681b82008ad315a4958435386a6206a2e9ce6d19a205dc69c459b9a3e132a2c8c24d24bd160e66d81771a8515fe19d868889b3138426c84e90dc115e62ea85d70fba0ed41ca45699a3e152a2afc29b10860a5a2aec3f30fee0fda11fc4e3047d0c665018a29063228322add0e1133110763ee841c8a2325e420a8ae0823f1a1c08f438b87c61442199c38b23c10866199821887170c9c1c544c3888e1f8205fc0bf09850616224818484ab186412a40f38b1e03ca29fc587221d14c61aa86e6871b163c1c644db8002112a1e5c49107ce13641e5802509b610ca0d2c1c7034914be0d689008a2314b434d44ed888227e2273c16b1ca5137e19688ec892b041424a44578302115a26bc8011329134620a806c899f2b7c4bb8adb15ae06d420a916a89970f3c3e243d187a20f7471d43d19c7e0f4472344bf971210544d244bd9d521f7c6964247807a091a213c3dd084d12ce6d98d4f1b6236d42988d64894333fc6ff43238002112c191449b8b362d3c1668b82892f0b7474a448d8886212a23bc7571b2911c67388e5d0892346a03fc07f07e50b4e23882d305a20b3c54042d394d20b4c5b94471949e0b3c5884461a412284222cc39b25310cde5c28337141911562c891a11ee1113e7df84a8883b476c250440f951a297453643ff87ae38f21fcce551c6a0f7472243c7820606a212ac25506110ebe50882cd13ed0eae0978b070cca08021acc64105da12ba086c10d16110c4e18992c6865713a429c887108f907260e48fac8647087442c4117822e219a18ecfdb10163ff43634101820219c216fc5d308f909b608b85a684632ac41958aa680b31a1419d861510ce18fc1408059176d08ae5628ab106322a9210cc2190645075695e81b90daa1b9c0ee41cb852e0cec13141c98cb2174a07ec2d3059e2b4a079c2f704b9008e04783c6800f148401c4001800208c40038311039228dc07e81b9039604b452389c1062e0ca451a8a310c2a09348d4826d05be0b747f4817309c229140ea91b101e641145208867147e1b9478785950ea2042c0118a3c81fb07240008007146e072c5238a330622270418b8329146a28c430a87bf148a))) (q (q (ReplayFast.packedGroup 6 0x3c1415284cd09f20ff2065ca05064901460288f8e813f11943f84093808e185a037c42308f900362b0800124fe3d62004c12f161a2c8c0ef4005826a080411e81b901c604d4065823d0012471c03785c110ae001491c809f046500160028135047a06e4053800d1f6e04bc4168009238e01bc2e0882908ea024a065c193040206e406580e2833f13ec2a640cb832605740378fb7025e183400491c70b82032c09a8005074a067c78086030e41067e0dc80a7001a20d43f38f511049057e1cb83f28197057c100815d032601bc0dc80ca832704d411e415f832606840af418b83b208ca09ac525001308040048233047a01bc7db812d025e170409a822f22521a4427f83a4826b002411e81b900de08d40ae820101970fc4071409385e23662004c19f0aea0804119822f0a1a0854000844b0aee08d4002815d1f46148400481d9019604d45228a37147e270423c85c5069e28c408d811904a2024c0178039010e34ac29e861d146904d60ae8235033e15d41008233045e14840008577042a0024065844b000a04940c540cb81962c32004c50d257a112c00285c119a6004c00f8fc3074a082409a8a45146e28cc51f82cb08f20022104c4690cba0eac219861b0a7a0ee4392419f8eae067a100c1911fcd075601c88710c7507264b08970833f0004225800502ba146c29082330442067c5228a37039204b474a8b5304f63f3c2e88a3f00be3f4423c839707aa1b8451c41c9948a19e4000895d036a28cc2e382cb06be1c3c3cd80c10bd5067e11982210a42146c000844b000a05747d18fcf033e04b474a8b5304f61bd432c85d10fba017c1a481ab1fa207ec1cb844f0dc2132c53e8a6314f2259c88f8a7a833f05740008fcf0466148428d844b0aea15dc11a8005033e068c0e481cd067a0d146cc81fb0c2a0b7c09241c982ba08d42bb85750002112c28d852104663f3c0cf81a306220884002811b0232075401c8629039204946ec82011f62102c03c42018622112c3ed81f9031e00bc1a480799faa01e20eac32b0f0a04bc017839300bd068e38f81cd0236046414986690b160e1401c419f8442148428d8001089615d42bb82230b0204ac02f8393065600e20c3c7490e3d01761418f82800b08d40ae8fa3000a3a740158233044a3f7410f850d042a075411e85210a4a15dc02e81d90316067c049800901fb0b3c07e8aa68127046c08c8251030e00bc01c872501260ea41e183a50ce24a620cfc15d00563a747ee85210a1a3d64043882f0b92123c25684b11bd1062e29085ef14ce3d64043882f0b92123c157405d8466085474e821f0b823f0c5338051001331847288e431c161aac6504005846a3e8c002850d03aa1b8c002850d1f4608d40ea823d00121484002850d257a3e8c11a81d51f86017400f801d002607041198fdd043e15dc0ec83a503160d8c392874508de1974100843307720fa20c5c15d0cce03840e6828f0a9a126c21c8705070202fc40f83e908dd02fe6b68c8b041a3792004c0050a1a3e8c11a81d50dc600142868fa3046a075411e80052082158c29085c10a1a4af40af81911f4608d40ea81c102ba1e540048397161a02fc1b1804701c21c940238187023a0cf412b87fa830f0464128802f0ed200e205fc5770a423d6488a8087004a20bc2e4905910760d8c777848f050602846d540098aee001428687952082158c29085c1257a057c0c88fa3046a07540e0815d074a002405f83630197143441e818b1e4102fe11a866701c2193405f82d3023604641288283005e00e47968093075214dc3ba40bf87e60fdc2bc8631055d00260e08f59010e02c41f7882f0b52172482c8493243100160ae802b04660014009801d003e04ac03780cb09ba3d6402f8349047a0e5c1c985210aee15d429292531e0a08bc26580091d2a3fa420e85d103f61b8486a81a309ae490c16a82c480133c14929802b046a0cac01c85810c52490c162849b0d4a1ddc0f19246800b0574119802b046a09ec0cf8525047a3edc0dc80c3025200140239227005e0fc405387431e02180a002c02b04f6067c292823d1f6e04bc119851d1f4602fc7828005013e40ec004900d0ec2152c23587430a26180c2d78fab0b620cfc0c3820908ea08ac566400980120a9204fcfb7025e030c0dc83950019002681d8c8107c62b7456b809f158d001629282330a4608f4061802b0a3a3c140dc8fb704f61df4002874306ce194c004400582ba08cc11e80c303723edc11a83f10e960014004868306890026094812f001102fe7db812f03720ad405f800c84f708cc0ae812d1d2a3fa47db815f0cc2174407d823d0322148411787dd0f0a07ec017811b21ad067e0ae8233046a09ec27f819f047a44a47db81b90186489c1f88742833f057413d8047072e13fc119802b046a15bc28d85770aea15940c7819f025e04dc111822f065602441f880390c520f843c9849a8acb05742ba85770a3600042b7827b072e08cc68f804709fe00ac11a815f0322088c1178fcf0aca057c0c8802b02ba0f840e68119005e126c3c28201103e1e4e3bb81e3202e31523bbcd5f0872355a2b2c54b20ca3ec47e883e70c52413a13dc793031e067c097827b02ba08f4119802b0efa1ddc0e6427b84f61e4c0cf818f02ba08cc01582350aea3c14117925324860fc42b2427b8f26067c0ae82330056) (ReplayFast.packedGroup 6 0x10866ca8ddf04ea369a207c1b5237d10166318c5d087a317a1eec2d5059a262a184c3090a890f4e63280d519550f463728de7087633ea1e1c96f0eaa258a1d7cd431dca1104770432b86560b92080c45f08ba04021d5c2a905ee11f2064c0c90819096e1a8825a872b00bc06487ec870b0b8c77742cb894e2c1a103d0bd040d062616586a4824f171c23c812708b6442c0c4405f80be00ba08ec6a31a2103467b5861701a204721bbc27f25290dbe01b803d18590d9e21882c305310d3e0a7829886932e4c23c8b8e86571f741784313a0f62c52186c7d50c310c269018460860f11a4287410d821a42843fe8312821b1ff408690a0860719e4339867d1761032606484f085e3108417242d1886e110c6f342cb9bc210f46f641f983f2369a163c1a9060609820bec17d057d0b0e3148fbe857337c49388dba854b120c79082e4840b04bc2368651040909c65e6921906120c1c2c691a084df4a9c690425f9da23b7421e8e9a843701b453642058cb2198416f403b807632220fcc26f1bbd040e081825e83df347c669875e83d71bc485541e38ad62e9a0eacda71bbe09e467840fd93260c5c4ac409781fa025a014c0290357121400241a3895a12a20d0c06d158d067e0cf80ef05a20b0c5ad4197832e1fba0cfc0ef169e0b1c5c141978fea46b465f41838306065a0c7c49b081d061e1e98b5d1411060e1d782d5059227f20bdc1ef150d04d611a87c681df151458a82cb1609025e51b8a4505a228c202fc13700bd02461a18283105501fe04486be80f316b43ac4067a18203ba018c01722dd00a62bb85750002112c2908005073608cc11a84731a3e00a47f48e95025a174432c87dd0a52019c8c980fb030e435c15c8385045e00c40218199061a0c441a2862100fe494403c90c080ff086c1ca83aa80cf0004225852100523a543ee8659000a1b347f4839b046608d42bb8575031a0644117853b0952019c1518f8310ce1d440f5859b05a610e2033c00500521b340c68e950cb2000422585210fba15d41198191045e14ec25481fb0f0a0e6c096805f029214a47f48473090215bc127802f006201fc1888343050a188402480b1012a0f3c04880671faa29c45398a6f0eaa2982048c36f03c60ea4782407f800a0e6c014812d0322017c000844b0a423a543ee857504661e14127802f02920124002839b005204b40c8805f0002112c2908e950fba15d41198785049e00bc01886cd031a1964117853b095207ec0a481ab0a52170c239856f012a02c43a8829b079e18842ca807f07560d9a03fc2f100ce3d4c4e6900314e5019e4e58a8d14ca094c5364029800a11cc11a8233073612042bb85750002112c2b780970306024409f8187039a0a8c0bd807f00ce00a41e88135069d019e195822100cd01fe0008091089615d4002839b046608d40c1813f030e07340bd85770546025c68f84730902148428d856f07ba068c78284cf06920dac294852d0d2607546b0807f0b5a08120c3c6e90232046c02f868f045d02460c18097000a0e6c1198d1f046a1204290851b0aee15d4000844b02ae1be4094822f103e166c19580390b02061c0e680490b6e04dc048836b1712269420a8d94830f08d42ba85770a42146c000844b000a120411986f9045e0cac01c858b0809060e04b8005073608cc68f8473046a1204290851b0aee15d4000844b031a063c0c8814900be08bc19580390b02162c31481090306073402485b7005e07e4048833d06360dac0c38ef10975060e2ba8577046a148428d8001089600142408233032208bc19580390b1616040a48296812f08d40028001033e113c0cf8005073608cc68f8473046a1204290851b0aee15d4000844b02ae1be4094822f103e0cac04284c50072449409b85810b160b9c0c18031039a16dc67e872d03420ddc38c868d0c46465c04b89ae833f00141cd82331a3e11cc11a84810a42146c2bb85750002112c2b7818d03220524117832b007244942c0858b0c5216b40c184c5068a073431085b70786188c1528f050a5609c2014c0291d261c1c10d80371e821aa4391819f06f1113e09f88608873327c5928d9e886703ec32a41e383c616da05fce930a9a10f405f41e39872078c68344279f7216da211c94d082a276a089c11318a509ee432827a87530ea43ce441d929e48844a843ffa14e1ccc89243fd8a9e41921f1c41514750a562c5858105290f866548e11041a39921eec71f146e25742688a3a87ab39541ff8e34857307ec1a987dd06020ae21e1d0e114d904d609a91b907850f4672c8e0f1c72318c1c58ca687873c14213852d1ac10eae7828f3306dd0bc6782925305e20dba1d4cf31042d0e56782925307ba0dba0c3c6cb030e259a1b7cf7718890c6634b8e4c854b3c14152925307ba0c6401b8c4086cf29147a98a3c869f29145188a3d06de27021a4c427026a46e46cf43259b3a1cfc6c643199e0a0a9492982f189f243dc7c541cb83960a6a162c19900bd0af665886b2856b18a421642af8b022c3a104c2091de5032e18c847b019509ee14990cd0535095e37d84d682f70f3c0bd4251961a1c6a0bdc1a102f6327a115c2d50b2d088e1048201882a080423d8475173d082623d8475137908067d2841508f22e6a0ecc54508f60af20d0c3d11c6e38b471741938002112c1a8883b0cb20c8c2c58308826b)) (q (ReplayFast.packedGroup 6 0x18dc34440a7895e1bda048c42901b5008e0118760800701d4001408d9a1e38bc21f8e4080df1bf40f74069a372457c558400380d204fc2548003214e03740dc83f10eae0e6c9054069890212142548003038602341cd884f0ad206e40ab81292326429c06e806900de0a6c148834d0b0e098c82d8003000205fc25480850bea4a142578dab0562494c5b883c7065a060c6cd406f80d212a400180850386023424580450736213c2b481b902ae04a47e69193214e037400081cd047e1fc484b845b084e036c0f840698952000c04282fb011a06e48c985f5214e0004034823f253e21c4892857f08f901a60dc808d000612a404281c3091601141cd82fb109e3f348c985f5214e03742398001068a01bc11f929f0fe221c43188068811b000c25480850bea0e6c94281b901ba429c3378091073e02b40538f0f011a044c0a1800102fe482c11982650582070c239823f253e0d3c4389125161e0c1425e80ff0152040c8708b708207377474d8ed10a0e34e2053c1b90952000c85380dd0cde13ec04285f501220e7c056814305820e6c9428473000208fc94f823302fe029c17287f1212e449490586510cb2131482d84f309ce18f425880a9043239a412140ada14e1f3c42d8f0f09c213a43f885d9214e02143f280ad084a040a037c63500dd044e1a6829882070be43188fb1153205d207fc6330c5a066a056c2f90c624252053c4fb05e1024685385f30bfe1f2418283fe8007121400140379bba36d42018c4a8007000c01b813f0952010c0dc851d037212a406e8037029e03fc1cd813f014e024411c88470316482a048c037037212a406e839f029e03fc08c8043027e029c26e83cf01de0e6c240809508e600040698235046608fc94d85270f8e347c7df8871108e058c025920b1fba040c0488293071a066c33680ad02260144576816b080902b620980ac8123058c1e780ef01a60c4404883ef08da066c3368413188205ae7758d8e8207058c000823f10e20f3c069810305260e340cd866d02d6044c0288d9482d7104c713410382c60c4404883ef08da066c33684131b2903fe11a81bc81df21347ba4037806e12a41cf8473090a0e6c0018fcd0372464c00080ff03020a6c13a884f020612d425780ef1f660bb413c865308e24a1428f41038c82086413780ee81ff06e40ab812f025604a4858919301ba000411f929b0b8208cc3f881030396213c3af84b5063a063c1fc825e80d3000478b831d06da0f140cf83d504bd00de25480dd08e6050c3008481073e0e6c11a866f006e000e000823f09fa425c2dc8fdf000500de1198d1f02d6058c0dc80dd046a000411f87f10c8a4a6c94f82c1012a034c01b82dd053203fc1c684eb1a0a01a425784b1079e02a4001863d005e3f7c336804b09ea02b408986e70002034c576819c822713d40898eeb203e082c6b2419d8d8e044c7758db4815b06740898eeb1b4101a6320831d07de02b40fb81ed0976190c73440378372037411a87f105820b9401b806921f613cc373862280d308cc0dc82350c8a03740008743241641bc24482610152479a01bc2331a3e0b040008641063a02b40fb8a25043212ec089803721f613cc2eb8312806f034c6d680690a8600da0b5c1b901ba08d4000823f0fe208cc68f816b04ca0b7413e828b10e209540e38fdf1fba170402591f503ca18c415041e589ea0c44000929f0582034c18e8455090e1564310821b06060ba41f281e50dae1c4460082fe85d313d47818db71af6498c3a782e886070004069918307b215cc6da80e707ca0f7c5bf421b9516086a12ac2331a3e0c440b180950002000c15083031bb505ae1198001047e037406982e5212e05ac19e9181015205cc83784af1fbe0c746dd8c511b8e13d412a430386063f5480a8a0e84bf2e4412f4413a02a060a158ca7f1bb5097e12f82b085ff2dd42098b8085632b648a282b08007000400187428207464c7e681030495097612e8f2c812318c404884b082d7085405b816a811b023407f82ff0fb112a60dc84a88a47089c40744fb811a0bfc57e826084ab013c1f242319e0e095210cc219046105e68a981af02f100de6d08c43006e41443a043e58e8200dc869423187ca08c217ac55f0689008e24c802282d705ac172416f89f61a620b5c33d05f205ac0b782f510da41ba28fc60f082e179a28ec2351045095612a80388953038c0618232878f350420b83c6858b12a41628664886720ec2194517a08e145a289c5770c75132633984c8866f43844ca413982720cdc657450f8cf24612197d0ed12f904ce586813286272aac59b8b15065e0c4a1f2c5d507c913c61c7844c89cb2034675425b84b61cda26bc95f082a2942268cb27082a260a16fc23505bd05a64b9897512fa05a44bd44cf93f628345118e610ed912ee56589dd12622bc2208c411083226aa24fc60d0749123611787730db111be239848c818f031c3c2422d8a6a08b2236c08f093d11ae0e2877888d30d443e94465835a1b02230c36509c90fa633083e888bf15b41c8839488b709d48bb8ef087230e440644315862a280a0c3c187157d10e628f875e87b301b45c1427986662c241ec8aa683e327bc5558b33163e2c54598867f03e108b61168b9881df03bc311427584f209ce139878719d109ce13a827319f509e66c68d9f04f2339a21bc0730ae1) (ReplayFast.packedGroup 6 0x17e489b80331f8e0f54146823901510f5601b83af8d0a083a11cd1f906c500ce01980e0823b0bcc08e41778e3e05dc02d420d875e08e46188cfa835f31cc1068ce2835b016c0d781ad12e90b5e2b082d6846b08d43c6421b846a086a1e9c2350f1d0f2e11a8738813f08d404f407f846a01fa0acc23502b105ae11a816a80db08d4036411d846a0472049c235012503fe11a80fe878f08d429143ab846a0eaa1e2c2350865040611a8100858708d41614367846a0d9a102c2350409034611a80d0872708d442942b5846a0ad2157c235055d080611a8200852b08d414a4211846a08421c8c235103d0e3611a863a866b08d419a415b846a056a1c2c2350c610dde11a86d480af08d402b436d846a19c21b0c2350cd10d6611a865486a308d4322434f846a18a21a6c2350b010cce11a8616863f08d42f14313846a1772183c2350b910c1611a858a860708d42d542ff846a169a176c23509710ba611a84b681ef08d407b42d1846a11f20d4c23503510b1e11a87f2839f059c52940a1846a2042025c0a100b6073c02542bf8cb22022158c28903b60ac40a382e50f9e1bd2158c235051201b408942ab846a01fc0ad42a38886111467d41cd9a3e08ca071cd1f25620732066c5611a3e033206ec2350f2a087c00e80e301b9083e11a82a283a7089c82041a587ce074a03ec3db00f905be01e844902dd02962238035034901f6107852b00fa3e1c84380a4854312c41fa413182623f5a14cc3c912590a4e0d782448523130c2378ee483cf320c0f3416f82de4502019cfb125624a543f4400b81aa00cc35486af00ca002c3bf427980063c42137c3fb0a561182136ccf1006a312a0f0c3ed016100b62c386390059074e1e58725002a005c0f041a581d615f40e94027804e06920bfc23502fd062611a8188804313e43a940138042004a130c65f04c106f633081bc80ab015449040c78ace031a0dbc1b70006103a108c4fd0421098e28a8306840317dc15740d381a6080203cc18100f1004e009839084c3163c163425f846a218212cd28f0dba0ed429084a684ab000c4ae424380720ee4191424187a639aa0bbce29194605dc6894239863e0eba116c39f0009086e2898532841713fc79242038aba152a0fbc5d300b507c672b8e4b087a38d20f7c23d03db08cc2b1822e826704cc21841e58a4a044a0edc22104650736203822d0811072e0008a428387177c3ee41a580720d7406340e38cb219440d280e2837b1944154825a837319ec16a9184822f06042da8116833f16d43418358833b000c058419b834e095c16a896683230644821418f84ee167a0c5c2dd1f8906260a48003089d05fe0a3813d10c105e632885a4825b0604096416b8c6618b42da85dd0a4d0566319862d0b021c2a095c67b0bc9047e36c8236819317ec89b409f813e06a2054c0a900b501b6000844b0be209b408f833e80b72774001894d00b6032420d89e280b7000c4a681b500b611cc23d847513ca277c94b812f08fe0e0c4ed80bb00da279c4ad85530a4a278a036c4830b9604ac3f5868309464954313847d13a23d1c4e9835113ae2754199833d0482301a02dc9d700b6274c001894d036a01b44f384c90ede1c543b689c080b7000c4a681b500da279c264876f0e2a05ac4f285cd02b2016a0b5c9d7000625340da806d13ce13243b7871520fa2702036c9d702f22704200806d0ec60b543ad816b13c905e64e089d313ae0b24036416b9a7a04ac40b86150c2627744ea89e124323fdc24189de82b3275c001894d13ce08641b0826713a9032600080c9084504ae0ac89e3025614944f24159800625342a88f2a825727744eb81951381032609581590192278c20d8003129905660ac89d907ce0e7c4ee8003129a106c4f1852513ca11ec6f4412b881608ca064c0010846032424289e50902277c2e2867908e600044a681b524b61d9c3cd84731fca146c1cd83a30bd61b1416081dd005103262b08001129a06d40ac89d90a4a27940b5839d2276101c1d383b3076a27842b08001129a06d43f585250a3614844f2803902d601cc1ce80c90bda103436289df173211e412c925b13aa04ac3b1416b8cf20e94002838f0582277c23c872682b3105c20c89e30002253206ec0dd08f904b625187bc82571d6c59f41278b3a47647be411d88fa0aa43504113800608f2081c28906ed038e15681da81bb14e410140c3893a0afa054c5831ced01d61f6864080df19248ea405ba45a275a025d0b315a9010e2fb8037847e425a001c23500ea000c11981b9000a030c071805b037a0b7400080f7070a08fc10a80b7008604f4322802f09ba4a7c01c84ff074a0e4c7df8383009614c40b1851d08be0f3c144828d02160b0404a806f024e02a401b8a8b05fe03742cc832d02f10376267832d1b5100de069803681530d8c5768dd880df03740c4406b823a36a202dc233042a02dc00181b902b2016c27f810280b7000411981b90006001410a80b70186038c0ac806b055604b4095906b074a0e0c285869500b63d8403784390c3e169c11f87f1098224b48278005058202a40898157024e105c5c99145171e11e46d4412796b22e940938baa82af0d8c6344113800a0b046d388630d8e37646ee85990a860cb45c04103a44e01ac36d40ff8a3218b42d040dd85a21a9206dca2d1b6902b60c187b48153)))) (q (q (ReplayFast.packedGroup 6 0x436406f84fd073a2c3413d802c867b072c196c6bb022210fc22283a31bc10ca635d8111065210fc22481cb1bcd0ca622283f0862f29e416a8b9285fb2a0c16a8b9c82d726e44cc82d512d5008e01186f6808713f4021816b044d0a9e2f48fe30f6d09ae1e98b3484d3000c069820884cf11ec23a8a2a849b14942428bd1000902ae0a2813b0082000c1a880aa849730b42248c54844f17dc05983928397120421840f3844e03cc3ab824b067a08f417e857700da0f1c17240f3854e03cc1968fb483870a9c079832c836345fc6ca419f903209ac1344051838601440cf8a390956291c51e819f1472016c0d8800312ba106c1f18a430766481c1c78a3f08ea3df43b78715207e28da0cfc419082e072c4ae40518386016c51b90310f6a0c5c18883dd012e28d42558591033e01420e1c2550962016c1948a431f1a1dbc38a8387062228dc1b89035012e28d430a8f970f7e28bc0288267049a1ecc0e14387836240b451b4329947a12bc2588a37065240c47ea847b0a4a0e1a194ca3700b60c441948317146228d430a87bf036a11ec87082c100a208cc891821f07810e361cb92da82ff000c0bf4355867a0d541a241c584fe03ec0de81c482fb12740be41f983f20762034c5bb00d239f21b0c4e910e20e321aacfd90b7d064e508899f01322b4a0acc001016216fc2ef86152132219c342800108960fac1898159046607ec0c943398ac20e5215fc65106c107fe32782be811302240ff4013803e004a17bc00108650b1e001844a8487136c12140a7879e029a0e2c1c5078905b601a84ec812305b404841c38302070a0acc4fd02b108c60c0823081ff03fc84b410182020b1a04fc589013d09de1a2834305ee0a5a12dc25b05660c82135c26b04ee339216bc29709ae46f4134ccfb1b1609a440c41c18382138c0ef84e90b0e217a0dac9cd080e2a5c522833914e60d540da8001150215544b841b5880e2a5c4e681b505ae2a4a203ca45080e2a544e680030cee108a203c00112e22734522840715021064211c4ef14e5101e0008971139a291404c84071526073c5394407800225c44e68a450132101c54390490d621c443428613095618fc1888c0114e5101e0008971139a291404c8a730466073c81c8a92870f00044b88415150e20dc12c8124836b059c340800112e206d419884231faa14bc2238a8c85af00044b882d7152e0cc48188fd5082a2a1c2b083b3080e0e3c09242d7800225c4255861321320b5c1888387150d0d5654a8a9714e6273482e800312e10c361aa830c88df0214900446d87460d7a07ac0f51bb911866cc844519cd117e356835688b711ec4c940078a36001a22bc73b1b3111562ba8038807700ec6da445387960c3a149c5c30525113e00085250336488c0d341a9a0c6023c0d44411882212fa226c7130e12191a219c5630ac246ca213c5f7161d1096568800112e9108e33a8f8911e501a60349170882704ec155440f876a1132051c0a3181d0c5603880730e0502761b18349013a0822108c50d0382084418a41af835e33e2202c44708a50c8616882f706b1028e051832087bb1ec48ac41c983920f74202408180060e7c1d080451e2248047e1800501020b742e081ee881b167477242079a3e081a204c0311e221b620c2cd811b6a377c0c28cf0880b25c44cf82c91319100e1d0822c880312043dd43ff860e08fa093c47b024d0ebe1d784b487073b6c3128edc86bf00141cf8028825f04bc504838321c104be097835f14310e0e50483830226149450e435f88ea285a097ca0906be2874292812e86bf28241c185db06be120458385c3247e000c4a981b30a1d0d7e50e867b0006254c0d9835f0e261dac1c78a15247e47a21c1c2d5138d04be50d92970706000c4a9812f07fe11fc50a43ff883606cc33f80bb0aa61cf20c6c18d12710d261a4847b08ea2e5a0f5c081063d00b601681ea87f333d41f8c4491bd90e56000844b07290ebe80d84b0852b0ebc2dd427b810a2cd208bc11702ba1f0c22b827b0a121a1414a84fd030201cc038802f050f009c119427b88ae0fc208bc11702f2219c175849704f5045e08b8457030213f42d983f12112056428482871fd217640c080050cb20e74038814525b60c3c24a8d19013d0fc63428181091e0b42142c587050a16f20ffc22103fd0d86159851503be007c1b0435d86ba08da10ec001089608721aec215016e0d721ecc13d027604fc002437786ee077a04bc1e5012d0a4623782911a850f568d38344858749fc79b403989fa0d3401c42bb869e0b0c7e4845d09260b42130c65904c20aea1c9c4fd0bee149a196d0fb044e0bfa18ac3d50b7506e60d981b884471a7c6d441fd87360e7c06683a3005102a61e5801a8147303c1968314806717e427f9137072e0dfc2ca83a1058200cc31c84ab07ce18b4319818106260e4c0009207015216cc233828d00720c8c16885c307b21b4c36583f108f616cc7d380a3046607f41118efe87e30b041f28fa50526165a1f2c955082a287a1edc1b71ea50a4e33d92910525088e87087b5203a088c5d087130e8a1c2420f864716ca10544c943d9851a16cc00091370b2a0b0402d8fa701460f641ed8cb507bf144436343db9c0a2b9c20a8da687b325e465a897a847319ac4ba40338bf213fc1cb8033051600de01b80a98aea0f52019d08907ea) (q (ReplayFast.packedGroup 6 0x322203dccf1014a3602008c07b002207ca059c09521821b2c6258233029605540ed823505f2216c7d8840b074200cc26584d9012204a2057c2a319d6111c6df406f80de0d6a04dc0030896033c155875e812334dc0fa8e9f088e349a047c9490546201a046c53b03a1016607a90f50d95011602280ae80732d541648b7a806f05ac20a808c806b00d40198402806b016401c80030066002c01a808f006e0464048811704790246001844b0b6600cc00584fd0a1a3f7c05a8517043e0014191807108a500de02c80370069023e01c828f006a18d4317831300b20324395403580b2000c225803480b300cc126403983ca002c019815d00e60e741d080710322000c22584fd006a016404781130aee15d428d8f99091e0d3401c82951fa20c1c143802f1e22093c26584d910e204a452c809108c212bc71a408f8066002c0ae807107420e7402c8003032213f40479129045e08ea047c0330016057403883a1073a0164033c19103d901660058003089600d4019815d09fa14347ef85c103a608443ca8009038203340e580b507820c0c19182bf248a016403383f707764552033c0b10cce066c860405986c637a2019c0330225010e1338598806700cc001844b008500ce03385b30006112c2338281051613f428d80070302023c02c823102b200cc26c408f8bf2146c03385b305ba000c2258007060617641458181051a0b0427e8595011e02f44cf8a1116c2059406184af16e602cc20c809b16f602ec70284648187165427e800b058217e4033828b051a16cc001844b000e146c16e83030bb2023c05e8b83030200cc7028222817b000c2ca84fd058217e4033828b051a16cc22580070a360b7418185d9011e06dc2e18181018612bc12c83db0b2e02f2019c00b0a0200ca061c1b70606170c22584ab0166095c05ec6790bca3f8c263408f8606170c0c080030896023c25580b3017a06dc05140bd834e1ed2059c3bd09e1023e2e18003089612bc12c808f0366028c80e87130ed634a438486810f6a2e847d2841514422d94177843b0c8d028e09581150489023e870808f052625540ca894a811f03f44dc8993137e33a4600843b089901fe68c807f05d2023c06140678bf2146c001844b213e072a021c5f9006b13f405984d50396149a005c00300ce17dc27e839f00160e6c01a90af01c6157402183ef095600c46924043873e002c001844b006a161429d8007047900d61cd839f0016019c01a804307de0fdc01ec0e3098900d628d8003089600d427481ca806b146c1cf800b0746000c22580670bee13f4003821d1fa213641f780ff0b720c0c3ab8fcf04260d7a005c00300160e4c113850903ad002e1cd83a30006112c03385f709fa146c2ba857703960a54157834d081e0c0c308908f0a7a0eec10b802900aa120420082b5078205d400583f7030202541888feb1b36376c1f28fa50b2e00d4142400b8bee15d414a8577055e019c001844b0a36072c84786110a7a0eec1d1821700520154181834d08020f040ba8481056a170c3108265073613f420785290ade0f3c239859507d618e401e8c41017a002c1ef403d832605ac051803d048233a41f080ed048d064e1158c751faa0f6c0c9422b87b63812046c2fd16e900d61158fa48017339c01a8319011a13347998783001632720bac135023205d2142c78b068d085e2fb85750aee0abc001844b0a36072c181834d052a0e8c0a7821382a63c3c20042018a6e15dc18382b306c1075e225823d091e0c1a033c00300ce0e7c058864c80cf000c0eb806707361654186847303fa095c0db844e83af075c033839b00060c320ebc067073617dc239859500020b040e681a7066e2c2c12b4181a1120c0a033c5f707460e6c27e820100ce06046ee828509f2084c13683790e461c743548f2f042e493c2868fdf039615bc294854903ae03d210bcc4b1b86440467841d789f20de439186a90e321b443ab924f1aaa06d46258dc30c56075a109c2851bba019c0c082010bee0e8c1cd84fd0a06084c0c486ca842713e427e8c4b042e1e5c2868fdf0e3a072c2b78212850b0e7c6da40679bba08042fb83a307360e7c27e82851fbe1d5c000831108e602c40334285850a36d427c8217a49e312c6e18d551b021e5c282829f24ee1c62100cddd1b2a150410080431bb508061cf856f0aea15dc28d80390a5236d427c814f074609b41bc871d1e5e085c310820082b30cec0ac422586760baa107c3ab1e8d06fe0df8d8083eb0a8c69b41cb8aee11520c1c35921e2009417d81ee82532dbc0f28003062e060c208812921c1060e0f2831710c504a61a481118c9608ca087c2250dea0dda06fc129021103262ba820e807b2b2c57782d51479003e35d8111007a07d4007843f1b0600f435d81f50222111408780e5001e11246c58d870b0a43646c2845d01bd00b61638006801f1aec007810b022200b40e58fba805b003c0e5800f005a0ca401e86bb021e0394088843f019214fc6cb85f7030503261b9832d008613f40648028865b161c15980df8086109c3168306801f1aec088843f088a37840168329007a1aec08780e5001e04446928487088a37a49558dd1189e37ac27c83d707623c2c38c8796805b0ca401e86bb021e03940078111088a1abc196833d1bd24aac01680df06e632343ae907881bf1b4c1c48a66805b) (ReplayFast.packedGroup 6 0x44be803b012a2b5434087b501ae0b0404b80bb0536003457440219bb60c448188051000215bc1198ad5084a008433980950aae035c20580bb159102ce1c18e6c812707f40024051846600d4000844b00a2123c79d40518042000405980210aea00d43428621000215bc0288031016200442a7809306da036435b83748183000413540b3879e02c2056c757218100ee1198021804214941b98011036a0e7c6ec8125018200841cb839f161a0dcc0088525000232243658311015900863268525006a00843e180b308e60e6c68f803b0d0a146c000844b0a421d942b183850b8636d409480d12182377c10f844908da0ac467840d1947225dc56381b915bd00ee342862102c200ec6da856f079e032c1bc90c101b102ce01080350f8618840b0803b1b6a15bc05990c101a20f3c1bc80d98e3a3cbc2668ddc81a30c443268770816700843428001006a1f0c2b182210166132c0658db5089604a40fa82b1000a010403881450825032e1fe83f281671a14110821f0a42146c29285630002112c68f8f0d073a3f447d8853b000a0c14112832a804300d401080b30196001416086c71b6a37642218dde8197008401a8161007636d410a8c89019603641bd87190e9a034206ccc89006a03642bb85630ade112421e8c4b01d63b6c69d82bb1da503ae1c58d6a81b315bc76f8c6d0716385a065c39b1a3e11cc05980210aee148428d80350ac6087c2cd835f058206841f9855d0d8e3f448328fb10dce0c148729294816700842bb80350ac6000486086cb1bbe087c110835f056203f46da804f99e204846c040218aee148428d80350ac600042258c8900c2032c01090c10d9602cc10f82211b2a01c403980c5063e013c0c28305004d00861d18dd9006a058401d8db5073a19341bc871d1e5e1c64346874d1a3e085464480d1043e36d42b78ddd1b86355401086051b9a080c6eb40d19bba07cc6b540cb8a4a06d433c864d0a4a06d41ce8d1f0746018401a8161007636d410a800119120de438c86d1019643040598ddf043e36542f08e0316823ada065cddf1476257451b8dd90bc20362056c0cb013202b44e240cba062259205ecc3901aa065a05bc26508ee06c421080fb04b502d6541841512d50296188810d03fe0c2a048c003028e0342047c1a90799014e1e886de805704c46744007800e0554015404d925a0994099808e8057000c01582a3073a381c286904701e2062c029808f009900ae25080f1011e0e74250802b00a70a44029850d0f823fb48238251053215dc1e3402b800600ac67f850d208e062c026cd1f0c0e0242015cdff1d5a014c28687c11fda062c12882e103b1001e37380af016a0554052800700561c04678402b82aa0dbc0268f8b0e321a341cd86010055013667c84491be500ae015804d0892499c676404d9b9643ac6ea402b809a37c40158dca809b112467b8ced00571244282908d08a210b41e4858907fd001e0578155014a013407786e7037636fc2728dbd073618040158db11b6a1414003929f047e02f4228908d0e5e1ca437986af0e6a02dc16d92a909224aec64280e5004a25246bd8789079a09246b282e7040d02de6d992cd0a560fec13783ad0afa121c90c8d7a800f36c42828db51b7a06ec0e385750aee0d3c00380b708ba02f621890c91af636cc2be826e816f36d46de8307043614e496684b2816b406467340af815e0fe46dc40a584963112049c373006a058203fc42f041901ee2f081b480c7369c3128dde80bb03d47e786ca808f0a0c02386ec80ab000c225805c802336d4008840309fe01ec144806300aa00ac02e85f100fe000c049828900ba0bfc42a84a30681024e019865b0aea164c1ae407f8be217f414480fb000602d4190823704520a2417682e123fd0176144803309fe011c172800300fe03ec0de805d016a44a408f407f851204f40a3804705e20cac32c866100fe0d147ec83810126076c0be405588061434144804700aa051c199407d80aa0cca03dc0111b6a01ec031839f08063764019804700fa05e47d686ed025a07e203ec07b0432369a03dc39f080637646d3803304fe0b8c6ed81130f861a1c06540119b6a0e84008407787a64552027c3d5005d00466da80bd046636d40528dd70022013c678826d0226158c2bb806d0256083c7b8404f806a377c678804f088e045a027c0a51bae00446d3831b04e2087c62580a51bae00446ee80351bbe369c31281d509ee13fc10a80b703f6013c03d832b0c023762027c107060206f41838112802302946eb80351bbe3774678826d010232240088da70d9601f46e681a503ed004613e8d8101d606fc01a8081191209946ee8ddf09ee312c10a83971b860d9402780111ad61d5c6aa850500ee1ad43dc8116814b00d46ef8c4b1bba33c41368215083e0da40768441022a0e5c6e1804f014a03fc13e8081037e360464480111ad61d5c6aa860b022d02966ef80a51b4d03fe62580351bbe056407f812a82b3377427b85db02d904ae6c080351bbe0b9414e8f49022f0e7c6ec40ff806a03fc6ef4115806a377c67882652236075407fc1c31aaa0e7c1cb8dd9080a370a07ec30504fa0bcc0c1811c80ef03ac2be80770d15038e000808101e503260008035218203d404081e106a9030e01a8dde817b0e7c0ae40b58aea15dc19040a599e2375c3778ddb0416))) (q (q (ReplayFast.packedGroup 6 0x4a1c1d3815d0ac200cc05781e300860ebc38b806b14be026c34d86bd1f09026e86d8ba880d7067437b8348808315dc182403da4fe4552006c5770ac20054006803d000a0e740e6403d85120ac411980f30ebd00362b0801500260f64006800500820e740a28233019a026a006c00d07b2158401a87c3002a004c007814704660444362840b019e0e5c34980f7025a08641c88faf027201ac094402b8ac200ac1a78305002608cc362840b072e0e6c1ce83b700920ce40288fa7021100ae290802d02da0ed40af402380620fcc0d48049046600c41f986850a9e158c3628385056a032c1e6836105520ab424640038aea15dc00587c30902054c00a839f0736148428d86010582003c239802301660c1c2e1803d09d20ee40b682432526076c001804b020200aa01ec521005a02ec19a82e4804715d42bb82c1056a008c18e83f7007a0fba04bc0030b860c1a01ec03d2516055a011c7c30961005e0c1811502d206142ce8b0b024500560a781fd014e0624292814d073e053c014850d00163dac0ef81dd0736043c00a825d02e62fb400b802305a604a425781f0802f3dac1cd814d073e053c014850d03be002c0c4814903ba043c12e801502e62fb409f819904c21494007847307e60fdc83284b1060e219c2e18311002e199c0b08185230e05a200bc037017e025a00ac39f029a053c014850d0312052403e8f6b03ba043c00b801502160fcc95a83f6821f0524087410b829e05240a6839f005214347b581dd021e0e7c0c485250216003c0b18023025204bc0c38ffb01d5029e0a781fd09020624292814d073e00a4286800b001e11cc08c811b069604d40b180a702ea008c09941378b120c1a099c12f01d6042c09b818701ae04cc33d852e82eb04d40a4813f07e60fdc0d4849902e9029e0b9822517da12c405383f7057204a203ec50d00f9017616384368007000c02e403b800600ea022c003008900860018020830b000c37f40a5858e02920c1c003065d02d600180b483030b1c33140fd800603f201bc003006d05f600183de81e7000c079417b80060b5a02fc2c700bd05c6001845a82df0b1c229416d858e103a0b5c00308dd0276001809c82d3000c11c4167858e0c520b2c003081102a616380a882c3000c0d6415b80063e920acc00307c904de001819a8267000c19b4131800607ba096c2c7061d04ae1638764824b000c2084123800605a2090c2c70589047e00184d6822f000c26841158006144207fc2c7059503ee00183c281eb0b1c10240f180060722077c2c7034503b6001841c80330b1c00c40eb8006069a074c00312cd038e0018fc281b7000c2cb40d9858e0d4a06bc00304ad034616382de818b0b1c06240c9858e1cc2061c2c702b50306001812281770b1c3ee40b78006200a00dc2c7003502ce16384ac81630b1c0b840ad858e10d2050c00312fd00be163802e812b000c4b6408d8006263a042c003136d01ee001899080eb000c104406d8006255a033c003133d018e00189be80b3000c4ce4051858e04da000c0010896123a027c16716cd00c611980510a4a1484000804f0896123c34280b109560fb41f580311f86158c01a836d05a20164031846d0eae14f4050406380020624239856305a2170c018836d01620fac205800f07da0b04373805d816a3e942cb81b90ab5016620585250a42003c0008fc3012a112c24f8005040a0fa4160817f03f624b41f283df1f4a165c12981cf16cd0146290851b0002013c225848f01620fac0188fc30d0a00fc13d832309d208cc2b180a10db1013e000844b091e00d479d404596fa10544d0403b965a10544c4403982f600e416682d5169900864cd841516ed0046342854e801f00ec0108001006a013c07a805d010a07540078373008a020400883ed00ea02cc52a400f80420004027805d00a209b401d803503aa15bc6da800f1bba377c6d38cf10c4a11246ed816f09a615ec1d48dd705b6036a007c021009e03d402c822100a200d4007800100ba15dc2ba80dd0a520234031405980a2008402780350002017407a8059256214a4031c0db01de36d4136856f06f21c747978ddd00c6151a028c03b0182003a027c03b001e0304007803b02fe08cc01a800104da377c678804f01c614346da80ef08923f0c05881df0d9e0f3c14e837d0e321bac3648d80809f013c007823300a215d4117803b02fe36d41cf904a809f003c2ba80350aee0004225804f04fa01b417282a907560c1c247833e80a3003c01d85770aea00d400081db01fa11bc6da804f801e00ec0bf804f1bbd003e028800f1b2a0d7c01a8ddf07463764292807a80a3003c0108001015a02540288311006a15d42bb850d0eae377c05b92bd1b2a030c0588cf1079e07940da80c90bc236d40778dd90892063c30480e901ad0146010875701e9003e0108051006a15d42bb8067016e143405d90c1012a377c6ca83110022000495e8fc30162077c1e7829d018633c4793818f0e4603a434e800f01a2001406bc4731de9034601080351bbe0e8c6ec85e109de0b62061c18904be05140024067804202ec860801106e60004014803f232a019c0f58f5880cf02ec008837300520e8c03340bb80220dcc0008757005209ec01d405180421b2c07a801106e60004119821f04f600a2010c0510042369c06186251bb901460108051006a) (ReplayFast.packedGroup 6 0x4c2005c01100060004002803100660034004814f1f92002c1fb84b10f860a247b580128023000c000802d00620014004821b06060a82005c0010062001401980031f920e341bf814f028e1494006826310e2015416e87c306660244258822104324a2c0344003800200b400285250a361484018800901660ee418383f306d60dfc1cb83a1000604f400582630241002e28d80050a42000410e857700060714018804305624a540a38009005a0ee41f9839707ea02cc183836b092a022404f400380620024000802d07720fcc1d0839706fe148428d80b3060e170c021836b000a00cc0088577043a06dc292904b1f4e00541198033058207ec1a180270852041c1b384f30a8a01340ec850e80030014018800d001213a4000814b074201c40a0807302a20fcc00c81a9046a00a41e6842b05ee010406f400189d2001401880330582149428d8521001e003400080b30022000c005837f072e03fc00d85770aea03641a782e5002a0a2408181990162205401d8363002d006e00280330002004400185210016146c05980311f4e04dc00ac0b3094a0f9c077400b800a00cc0008011000613a401882c10a4a1484007800d00120fcc1fb83a50fc6126407a849f00ae051c0358269003d000e002803105821494007800d000500062748005006200340048001073e050c0a9808f07e500062748031000a00cc2928521001200541fa83f309620e5c34280010f8603fc00d801d0016011c14480ad01b20b9200ec6850aea0d3c002803300a5006e00282c1001e003406d90e1001a003c2928268802b13a400280310066146c290800d079a007400a8685000204ac1f3849f0aea034200ac005001a34141e6808b05da0094832803100660b04290800909620fdc382839702fa03fc03f400588060012005cbed1f92173c8fc40058a4a00c4007800d00120fcc1fb800508e60e8c23680150902002c7e68021006a12ac248801a806b001423983a308da00c400a848100163f3401085750aee00241fb8525001e003425882b5000216dc04b40218aea15dc018800907ee0fcc292851b0a42003c0068037007200d4258906500021f0c18380d906220acc95b8021056a02f2010c525001a003c01b803f00423f540334021801e003416a8021011a1d5402c403f836a03ec04a403581660ee406c401b8b6e007a002c03100120fdc1f985250a3614842bb8575000a0e74038807300360c1495d802d1fa2195c10083bb026211ac42e401b846600c4002807300e20e7401a800907e6149400d8145027602a41e5816f00fa0adc32b80c30072088433382bd02ad006e01a8525001e003414b819f023e012c22b801a80731494007800d01e2105401c4011802200c201dc0090eae0382018c525001a003c09280eb01d2065406b402781ba08cc013805e8053018402e4013854a127a004c5250012004c007851b0a420e8c014800d007e00c42ba80350aee09e401d818d04ea0a6c03c804d023e04341678d8c807702ac0094009805200c400980090a3600fc2ba80350aee455413c8083015609dc17a8469068500a603b80138a4a00340078029058200c40ce8013000711cc00184810622007c0db803b024e45d4033403ba2ea011200fc15b016a056406d80b7037217144988ba68027067401d851b0a42003401883a500b63e9c825801f08b2004c1f78181010e44cc83286b880270fac009401f80760034018806f0962124c040849f003e04dc7dc4081806200ec03784b1092602041d2406f833a00ec1d2851b0a4200341f78087019201bc040c463060d01be071849e807706741f6802900660e7c2928081072e0b94586800d001e00c4037801b0a8a00ec0ec840c80df00a42928081073e06dc1cb82e5161a003400782c1006201bc05c80ed0612034c2d182a680df0fb4014839f0a4a02041cb82e5161a0034007803104d20d1473b405b82fe00a60d5802901260014018800f0136003402d402981c605ac07c802880b711cc02d818302d206143d183310e1e1c343cd879100de045204dc031000a06240718093064a026c04e85c1005102761058d9a813700d417a409381c600140c48031045a0034014800f006a17042af82f504e6047c025c2cf0095019e73c806680eb06dc0c28169022a0914389876b0f6d01ae019892c80c3022c11a404d8226012e00780a1082a106c589800d162d010e0598242807b0f8c12a402f84fa0472015c06105820034015801b01b604540ad80b5064e079c073402b85820134003811e8037045c00680c0802703bc25840098902148428d8525001a003c201800500e601c41ce800925b647e458680ff0cc200d41198165018e017400d8105020e0f540bd87e3052e02940bb87ab093500360068111007900360068561002600c43428001060e08cc01a8fd902f21b1420580cf073a0e6c1cb80931f4e00ac3e0804908721d7c1df849101fa0144084802e807b00f4021800d0096412c1d78de880970e6c0e64043801a010c1ce885d1f31010e03985610026055411980cf046a059c062804b1b5100f60e68561008600f403583991f5d01ae02185250ac20b0c0358747069101ae1cc81cc808711cc006904b250e14940359149008602741d78c8e808711cc006904b250e01ac8a4852500ea0d8c1f380430132323a035c52506c601d4239800d2096)) (q (ReplayFast.packedGroup 4 0x6a402e80e50066000401684d902960f3c003854d1d26167c0d7400780060e84002814b00660b04007800d02fa001c01e4003800a000c018800b09620024290851b00020fd47e8870505821494007800d00e9002e0058009000a004c774839f1f4e412c1cb803106fe004432c85770a42000410e802d0066149428d800f001a188409587c307ce0c4419181e9005e1d5c119802703f6037c20f80150032005c61f8c2d0036111c5a480db02b2056c08a809904a5006e002803318a9006600885c3000600140db82c10a4a00640b8801d06ae006c38984470e12028c3238062803b1494007800d08f6019a00dc3570e261b0c38490010c8e01b200cc003000a06dc160800f001a036c03d845f0109005e28d8005006615dc290812b000200b400886590062004c1f38323046607ec1cf83970016002477486210eae00540018525001e003406a8c9318e6111c06d815902b6045433d8253009e137a00acc4f002a00040168529000a00cc01883cf0ade37ac2a384f71bd90056700800f00121dec3c0868d0d4e019406a8ccb192a43ac6614013801600440018001005a00c400483f307ee0eec258804900a200541d287d10025005600280330f8600c400483f70a4a0e6c24081530045004e00280310012000401684d900160044292904b04c6) (ReplayFast.packedGroup 1 0x113000a00cc292800f00060e8c1ce814b07420004132802a8003000c1d08005028200c400483f302a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26328 : (runProg 6 (evenMask 217) (s26328,get4 s26328 0) p26328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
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
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h18 h46 h48 h76 h78 h82 h84 h86 h88 h96 h100 h104 h106 h116 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s26328 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4158 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1071 u86 86),(R Z5129 u78 78),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1989,Z6246,Z1989,Z1989⟩,⟨(R u116 Z3117 116),Z7365,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z221 65),Z4348,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1318,(R Z5283 u84 84),Z1318,Z1318⟩,⟨(R u100 (R u76 Z2277 76) 100),(R (R Z6905 u18 18) u82 82),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7733,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4552 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1491,Z5509,Z1491,Z1491⟩,⟨(R u113 Z2575 113),Z7059,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3591⟩,⟨⟨(R Z696 u46 46),Z4818,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R Z1763 u106 106),(R (R Z5735 u96 96) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2940 113),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4210 u84 84) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1158 88),(R Z5170 u78 78),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2084,(R Z6668 u118 118),Z2084,Z2084⟩,⟨Z3177,Z7596,Z3177,Z3177⟩⟩,⟨⟨Z269,Z4402,Z269,Z269⟩,⟨Z1355,(R Z5325 u86 86),Z1355,Z1355⟩,⟨Z2342,Z6977,Z2342,Z2342⟩,⟨Z3352,Z7754,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z524 15),Z4644,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1508,Z5556,Z1508,Z1508⟩,⟨(R u116 (R u100 Z2685 100) 116),(R Z7124 u46 46),(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,Z3639⟩,⟨⟨(R u79 Z752 79),(R Z4858 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5830,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2979,(R (R Z7238 u18 18) u82 82),Z2979,Z2979⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4260 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1236,(R (R Z5203 u84 84) u86 86),Z1236,Z1236⟩,⟨Z2146,(R (R Z6752 u18 18) u82 82),Z2146,Z2146⟩,⟨(R Z3228 u118 118),(R Z7667 u104 104),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z331 79),Z4452,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1394,(R (R Z5356 u86 86) u106 106),Z1394,Z1394⟩,⟨(R u48 (R (R Z2475 u46 46) u47 47) 48),Z7001,(R u48 (R (R Z2475 u46 46) u47 47) 48),(R u48 (R (R Z2475 u46 46) u47 47) 48)⟩,⟨Z3455,(R Z7798 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u76 Z599 76),Z4708,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5587 u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2768,Z7162,Z2768,Z2768⟩,Z3690⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5057 u78 78) u84 84) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1913,Z6100,Z1913,Z1913⟩,⟨(R Z3017 u106 106),(R (R Z7257 u18 18) u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4302 u86 86),Z141,Z141⟩,⟨Z1286,(R (R Z5247 u84 84) u96 96),Z1286,Z1286⟩,⟨Z2225,Z6824,Z2225,Z2225⟩,⟨(R u127 Z3257 127),Z7692,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4504,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u76 Z1430 76),(R (R Z5390 u86 86) u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2530 113),(R (R Z7037 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3531,(R Z7833 u46 46),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z617 76),(R Z4771 u84 84),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1659,(R Z5661 u96 96),Z1659,Z1659⟩,⟨(R u127 Z2840 127),(R (R Z7190 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3756⟩,⟨⟨Z969,(R (R Z5083 u78 78) u86 86),Z969,Z969⟩,⟨Z1940,(R (R Z6196 u18 18) u82 82),Z1940,Z1940⟩,⟨Z3087,(R (R Z7278 u18 18) u82 82),Z3087,Z3087⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4168 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1084,(R (R Z5139 u78 78) u96 96),Z1084,Z1084⟩,⟨(R Z2025 u104 104),(R Z6424 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3128 63),Z7423,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4360,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1326,(R (R Z5292 u84 84) u106 106),Z1326,Z1326⟩,⟨Z2312,(R (R (R Z6910 u18 18) u82 82) u104 104),Z2312,Z2312⟩,⟨(R (R Z3316 u96 96) u112 112),Z7740,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨Z455,Z4604,Z455,Z455⟩,⟨Z1495,(R Z5521 u96 96),Z1495,Z1495⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7097,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3613⟩,⟨⟨(R u15 Z731 15),Z4825,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1787 u36 36),(R Z5789 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2952 113),(R (R (R Z7225 u18 18) u82 82) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4226 u84 84) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1165 88),(R (R Z5177 u78 78) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2122,(R Z6712 u118 118),Z2122,Z2122⟩,⟨(R Z3200 u46 46),(R Z7639 u46 46),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z286,Z4420,Z286,Z286⟩,⟨Z1371,(R Z5331 u86 86),Z1371,Z1371⟩,⟨Z2347,Z6982,Z2347,Z2347⟩,⟨Z3359,(R Z7759 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4652 u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1512,Z5563,Z1512,Z1512⟩,⟨Z2700,Z7131,Z2700,Z2700⟩,Z3645⟩,⟨⟨(R u79 Z757 79),Z4874,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1873,(R Z5845 u106 106),Z1873,Z1873⟩,⟨Z2987,(R (R Z7243 u18 18) u82 82),Z2987,Z2987⟩,Z3874⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4268 u86 86),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1260,(R Z5213 u84 84),Z1260,Z1260⟩,⟨Z2156,(R (R Z6756 u18 18) u82 82),Z2156,Z2156⟩,⟨(R u63 Z3237 63),Z7673,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4468,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1399,(R (R Z5365 u86 86) u96 96),Z1399,Z1399⟩,⟨(R u48 (R Z2479 u47 47) 48),Z7010,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3463,(R Z7804 u46 46),Z3463,Z3463⟩⟩,⟨⟨(R u76 Z604 76),Z4732,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5597,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2776,(R (R Z7175 u18 18) u82 82),Z2776,Z2776⟩,Z3697⟩,⟨⟨Z922,(R (R Z5065 u78 78) u84 84),Z922,Z922⟩,⟨Z1920,(R (R Z6170 u18 18) u82 82),Z1920,Z1920⟩,⟨(R u63 Z3037 63),(R (R (R Z7263 u18 18) u82 82) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4310 u86 86),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1291,(R (R Z5259 u84 84) u96 96),Z1291,Z1291⟩,⟨Z2236,Z6847,Z2236,Z2236⟩,⟨(R u127 Z3261 127),(R Z7708 u46 46),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4520 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1452,(R Z5396 u86 86),Z1452,Z1452⟩,⟨(R u113 Z2534 113),(R (R Z7042 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3543⟩,⟨⟨(R u15 Z634 15),(R Z4776 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5692 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2849 127),(R (R Z7194 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3761⟩,⟨⟨Z1023,(R (R Z5091 u78 78) u96 96),Z1023,Z1023⟩,⟨Z1957,(R (R (R Z6206 u18 18) u82 82) u104 104),Z1957,Z1957⟩,⟨(R Z3095 u52 52),(R (R (R Z7283 u18 18) u46 46) u82 82),(R Z3095 u52 52),(R Z3095 u52 52)⟩,(R (R Z4124 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4184 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z5146 u78 78) u96 96),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u48 Z2032 48),Z6580,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u127 Z3152 127),Z7434,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4370,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1335 u82 82),(R Z5301 u84 84),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2326,(R (R (R Z6915 u18 18) u82 82) u118 118),Z2326,Z2326⟩,⟨Z3320,(R Z7744 u46 46),Z3320,Z3320⟩⟩,⟨⟨(R Z482 u12 12),(R Z4624 u106 106),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1500,(R Z5533 u96 96),Z1500,Z1500⟩,⟨(R u113 Z2633 113),Z7112,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3617⟩,⟨⟨(R u79 Z744 79),(R Z4842 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1798 100),(R Z5799 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2958 113),(R (R Z7229 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3847⟩⟩,⟨⟨⟨Z35,(R Z4234 u84 84),Z35,Z35⟩,⟨(R u88 Z1218 88),(R (R Z5194 u84 84) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2133 u106 106),Z6738,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3213,Z7646,Z3213,Z3213⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4428 u96 96),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1381,(R Z5339 u86 86),Z1381,Z1381⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6992,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨Z3395,(R Z7765 u46 46),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z550 79),(R Z4668 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1516,(R Z5567 u106 106),Z1516,Z1516⟩,⟨(R u49 Z2719 49),Z7139,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3661⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4880,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1896,Z5872,Z1896,Z1896⟩,⟨Z2995,(R (R Z7248 u18 18) u82 82),Z2995,Z2995⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4282 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1265,(R Z5227 u84 84),Z1265,Z1265⟩,⟨Z2189,(R (R (R Z6760 u18 18) u46 46) u82 82),Z2189,Z2189⟩,⟨(R u127 Z3249 127),(R Z7680 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z349,Z4482,Z349,Z349⟩,⟨Z1407,(R (R Z5370 u86 86) u96 96),Z1407,Z1407⟩,⟨(R u49 Z2515 49),(R (R Z7018 u46 46) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3498,(R (R Z7819 u46 46) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4757 u78 78) u96 96),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5606 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2806,(R (R Z7179 u18 18) u82 82),Z2806,Z2806⟩,Z3710⟩,⟨⟨Z937,(R (R Z5074 u78 78) u86 86),Z937,Z937⟩,⟨Z1925,(R (R Z6182 u18 18) u82 82),Z1925,Z1925⟩,⟨(R u127 Z3057 127),(R (R Z7267 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4004⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4322,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1298,(R (R Z5263 u84 84) u96 96),Z1298,Z1298⟩,⟨Z2241,Z6873,Z2241,Z2241⟩,⟨(R u63 Z3266 63),(R Z7717 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4528 u96 96) u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1471,(R (R Z5402 u86 86) u106 106),Z1471,Z1471⟩,⟨(R u113 Z2538 113),(R (R (R Z7046 u18 18) u82 82) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3560⟩,⟨⟨(R u79 Z659 79),(R Z4782 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5722 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2883 u24 24),(R (R (R Z7198 u18 18) u46 46) u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3765⟩,⟨⟨Z1038,(R Z5113 u78 78),Z1038,Z1038⟩,⟨(R Z1972 u104 104),(R (R Z6214 u18 18) u82 82),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u116 Z3106 116),(R (R (R Z7289 u18 18) u46 46) u82 82),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4132 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4196 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1142,(R Z5159 u78 78),Z1142,Z1142⟩,⟨(R u48 Z2045 48),Z6628,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u127 Z3163 127),Z7568,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z261,(R Z4380 u96 96),Z261,Z261⟩,⟨(R Z1339 u82 82),(R Z5315 u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2330,Z6936,Z2330,Z2330⟩,⟨Z3324,(R Z7749 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z488 76),Z4632,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1504,(R Z5540 u96 96),Z1504,Z1504⟩,⟨(R u116 Z2678 116),Z7118,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3632⟩,⟨⟨(R u79 Z748 79),(R (R Z4852 u96 96) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1848 100),Z5816,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2968,(R (R Z7233 u18 18) u82 82),Z2968,Z2968⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4250 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5199 u84 84) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2139,Z6747,Z2139,Z2139⟩,⟨Z3222,Z7651,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z308 15),(R Z4444 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1389,(R (R Z5345 u86 86) u106 106),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6996,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3418,(R Z7781 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z557 79),Z4688,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1520,Z5575,Z1520,Z1520⟩,⟨(R u113 Z2744 113),(R (R Z7154 u46 46) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3680⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4887 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1905,(R (R Z5964 u18 18) u82 82),Z1905,Z1905⟩,⟨(R Z3012 u106 106),(R (R Z7252 u18 18) u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4290 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1280,(R Z5238 u84 84),Z1280,Z1280⟩,⟨(R Z2212 u47 47),Z6812,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3253 127),(R Z7687 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4492,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1417 u12 12),(R (R Z5383 u86 86) u106 106),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R u113 Z2526 113),Z7026,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3517,(R Z7826 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z613 76),(R Z4766 u78 78),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1628 u24 24),(R Z5635 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 Z2823 63),(R (R Z7183 u18 18) u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3729⟩,⟨⟨Z960,(R (R Z5079 u78 78) u86 86),Z960,Z960⟩,⟨Z1931,(R (R Z6190 u18 18) u82 82),Z1931,Z1931⟩,⟨Z3068,(R (R (R Z7273 u18 18) u82 82) u104 104),Z3068,Z3068⟩,(R Z4022 u106 106)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4338,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1307,(R (R Z5278 u84 84) u106 106),Z1307,Z1307⟩,⟨(R u48 Z2248 48),Z6895,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7726,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4544 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1481,(R Z5417 u86 86),Z1481,Z1481⟩,⟨(R u49 Z2547 49),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3575⟩,⟨⟨Z692,(R (R Z4792 u86 86) u106 106),Z692,Z692⟩,⟨(R Z1735 u36 36),(R Z5729 u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2912,(R (R Z7216 u18 18) u82 82),Z2912,Z2912⟩,Z3774⟩,⟨⟨Z1063,(R Z5118 u78 78),Z1063,Z1063⟩,⟨Z1977,(R (R (R Z6226 u18 18) u82 82) u118 118),Z1977,Z1977⟩,⟨(R u116 Z3112 116),Z7344,(R u116 Z3112 116),(R u116 Z3112 116)⟩,(R Z4144 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4160 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1072 u86 86),(R (R Z5131 u78 78) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2001 u47 47),Z6292,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z3120,(R Z7378 u104 104),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z225 65),Z4350,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1320,(R (R Z5285 u84 84) u106 106),Z1320,Z1320⟩,⟨(R u76 Z2278 76),(R (R Z6906 u18 18) u82 82),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3291 127),(R Z7734 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4590,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1492,(R Z5510 u96 96),Z1492,Z1492⟩,⟨(R u49 Z2607 49),Z7062,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3594⟩,⟨⟨(R Z697 u46 46),(R Z4819 u106 106),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1765,(R (R Z5736 u96 96) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2943 113),(R (R Z7221 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4218 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1159 88),(R (R Z5172 u78 78) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2107,Z6670,Z2107,Z2107⟩,⟨Z3186,(R Z7612 u104 104),Z3186,Z3186⟩⟩,⟨⟨Z270,Z4404,Z270,Z270⟩,⟨Z1364,(R Z5327 u86 86),Z1364,Z1364⟩,⟨Z2343,(R Z6978 u46 46),Z2343,Z2343⟩,⟨Z3353,(R Z7755 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z525 15),Z4646,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1509,Z5557,Z1509,Z1509⟩,⟨(R u116 (R u100 Z2687 100) 116),(R Z7126 u118 118),(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,Z3641⟩,⟨⟨(R u79 Z753 79),Z4868,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5838 u106 106),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2981,(R (R Z7239 u18 18) u82 82),Z2981,Z2981⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4262 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1238,(R (R Z5205 u84 84) u86 86),Z1238,Z1238⟩,⟨Z2150,(R (R Z6753 u18 18) u82 82),Z2150,Z2150⟩,⟨(R Z3229 u118 118),(R Z7668 u104 104),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z334 79),Z4460,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1395,(R Z5361 u86 86),Z1395,Z1395⟩,⟨(R u48 (R (R Z2476 u46 46) u47 47) 48),Z7004,(R u48 (R (R Z2476 u46 46) u47 47) 48),(R u48 (R (R Z2476 u46 46) u47 47) 48)⟩,⟨Z3456,(R (R Z7799 u46 46) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z601 76),Z4724,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z5589,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2769,(R Z7163 u46 46),Z2769,Z2769⟩,Z3691⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5060 u78 78) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1917,(R (R Z6102 u18 18) u82 82),Z1917,Z1917⟩,⟨Z3018,(R (R (R Z7258 u18 18) u82 82) u104 104),Z3018,Z3018⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4304 u86 86),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1287,(R Z5249 u84 84),Z1287,Z1287⟩,⟨Z2229,Z6828,Z2229,Z2229⟩,⟨(R u127 Z3258 127),(R Z7693 u46 46),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4510,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u76 Z1436 76),(R Z5391 u86 86),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2531 113),(R (R Z7038 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3536,(R Z7839 u46 46),Z3536,Z3536⟩⟩,⟨⟨Z618,(R Z4772 u84 84),Z618,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5662 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2841 127),(R (R Z7191 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3758⟩,⟨⟨Z978,(R (R Z5085 u78 78) u86 86),Z978,Z978⟩,⟨Z1943,(R (R Z6200 u18 18) u82 82),Z1943,Z1943⟩,⟨(R Z3092 u52 52),(R (R (R Z7279 u18 18) u46 46) u82 82),(R Z3092 u52 52),(R Z3092 u52 52)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4172 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1085,(R (R Z5140 u78 78) u96 96),Z1085,Z1085⟩,⟨(R Z2027 u104 104),Z6448,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3136 63),Z7429,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4362,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1327,(R (R Z5295 u84 84) u106 106),Z1327,Z1327⟩,⟨(R (R Z2317 u46 46) u47 47),(R (R Z6911 u18 18) u82 82),(R (R Z2317 u46 46) u47 47),(R (R Z2317 u46 46) u47 47)⟩,⟨Z3317,(R Z7741 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z459,Z4610,Z459,Z459⟩,⟨Z1496,(R Z5525 u106 106),Z1496,Z1496⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7101,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3614⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4827 u96 96),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1788 u36 36),Z5793,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2953 113),(R (R Z7226 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4228 u84 84) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1168,(R Z5181 u78 78),Z1168,Z1168⟩,⟨Z2128,(R (R Z6714 u18 18) u82 82),Z2128,Z2128⟩,⟨(R Z3201 u46 46),(R Z7641 u118 118),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4422,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1375,(R (R Z5333 u86 86) u106 106),Z1375,Z1375⟩,⟨Z2382,Z6986,Z2382,Z2382⟩,⟨Z3372,(R Z7761 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4656 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1513,Z5564,Z1513,Z1513⟩,⟨(R u49 Z2706 49),Z7132,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3647⟩,⟨⟨Z758,(R Z4876 u106 106),Z758,Z758⟩,⟨Z1885,(R Z5850 u106 106),Z1885,Z1885⟩,⟨Z2989,(R (R (R Z7244 u18 18) u46 46) u82 82),Z2989,Z2989⟩,Z3875⟩⟩,⟨⟨⟨Z88,(R (R Z4270 u86 86) u96 96),Z88,Z88⟩,⟨Z1261,(R Z5222 u84 84),Z1261,Z1261⟩,⟨(R Z2158 u46 46),(R (R (R Z6757 u18 18) u82 82) u104 104),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u63 Z3241 63),(R Z7674 u46 46),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4470 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1401,(R (R (R Z5366 u86 86) u96 96) u106 106),Z1401,Z1401⟩,⟨(R u49 Z2509 49),Z7011,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3464,(R Z7806 u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4751 u78 78) u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5599 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2777,(R (R Z7176 u18 18) u82 82),Z2777,Z2777⟩,Z3701⟩,⟨⟨Z924,(R (R (R Z5066 u78 78) u84 84) u106 106),Z924,Z924⟩,⟨Z1922,(R (R Z6172 u18 18) u82 82),Z1922,Z1922⟩,⟨(R u127 Z3050 127),(R (R Z7264 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3992⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4314,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1292,(R (R Z5260 u84 84) u96 96),Z1292,Z1292⟩,⟨Z2237,(R Z6863 u104 104),Z2237,Z2237⟩,⟨(R u127 Z3263 127),(R Z7712 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4522 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1464,(R (R Z5397 u86 86) u106 106),Z1464,Z1464⟩,⟨(R u113 Z2535 113),(R (R Z7043 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3553⟩,⟨⟨(R u79 Z656 79),(R (R Z4777 u84 84) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5707,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2850 127),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3762⟩,⟨⟨Z1025,(R Z5103 u78 78),Z1025,Z1025⟩,⟨Z1959,(R (R (R Z6208 u18 18) u82 82) u104 104),Z1959,Z1959⟩,⟨(R Z3096 u52 52),(R (R (R Z7285 u18 18) u82 82) u118 118),(R Z3096 u52 52),(R Z3096 u52 52)⟩,(R (R Z4126 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4186 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5147 u78 78) u96 96),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u48 Z2038 48),Z6600,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u127 Z3153 127),(R Z7440 u46 46),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z244,Z4372,Z244,Z244⟩,⟨(R Z1336 u82 82),(R Z5305 u84 84),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2327,(R (R Z6916 u18 18) u82 82),Z2327,Z2327⟩,⟨Z3321,(R Z7746 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R Z483 u12 12),Z4626,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1501,(R Z5534 u96 96),Z1501,Z1501⟩,⟨(R u113 Z2634 113),(R Z7114 u46 46),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3618⟩,⟨⟨(R u79 Z745 79),Z4847,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1800 100),(R Z5800 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2961,(R (R Z7230 u18 18) u82 82),Z2961,Z2961⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4236 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5195 u84 84) u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2134 u106 106),Z6740,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3215,Z7647,Z3215,Z3215⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4436,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1382,(R Z5340 u86 86),Z1382,Z1382⟩,⟨(R (R Z2398 u78 78) u112 112),Z6993,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3397,(R Z7774 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z551 79),(R Z4672 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1517,(R Z5569 u106 106),Z1517,Z1517⟩,⟨(R u113 Z2738 113),Z7146,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3663⟩,⟨⟨(R u15 Z766 15),Z4881,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1899,(R (R Z5886 u18 18) u82 82),Z1899,Z1899⟩,⟨Z2998,(R (R Z7249 u18 18) u82 82),Z2998,Z2998⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4284 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1267,(R Z5233 u84 84),Z1267,Z1267⟩,⟨Z2191,(R (R (R Z6762 u18 18) u82 82) u118 118),Z2191,Z2191⟩,⟨(R u127 Z3250 127),Z7681,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z353,Z4484,Z353,Z353⟩,⟨Z1409,(R (R Z5371 u86 86) u96 96),Z1409,Z1409⟩,⟨(R u49 Z2518 49),(R (R Z7020 u104 104) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3505,(R (R Z7821 u104 104) u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z610 76),(R Z4759 u78 78),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5623,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2814 63),(R (R Z7180 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3716⟩,⟨⟨Z938,(R (R Z5075 u78 78) u86 86),Z938,Z938⟩,⟨Z1927,(R (R Z6184 u18 18) u82 82),Z1927,Z1927⟩,⟨(R u127 Z3061 127),(R (R (R Z7270 u18 18) u82 82) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4326 u96 96),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1300,(R (R Z5266 u84 84) u96 96),Z1300,Z1300⟩,⟨Z2242,(R (R Z6884 u18 18) u82 82),Z2242,Z2242⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7719 u46 46),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4532 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1478,(R Z5406 u86 86),Z1478,Z1478⟩,⟨(R u113 Z2540 113),(R (R Z7047 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3561⟩,⟨⟨(R u79 Z660 79),(R Z4787 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,(R Z5723 u96 96),Z1712,Z1712⟩,⟨(R (R Z2884 u24 24) u52 52),(R (R (R Z7200 u18 18) u82 82) u118 118),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,Z3769⟩,⟨⟨Z1046,(R Z5114 u78 78),Z1046,Z1046⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z6216 u18 18) u82 82),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z3107,(R (R (R Z7292 u18 18) u82 82) u118 118),Z3107,Z3107⟩,(R Z4134 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4200 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1153 u24 24),(R Z5162 u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u48 Z2050 48),(R Z6632 u104 104),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 Z3164 127),Z7582,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z262,Z4390,Z262,Z262⟩,⟨(R Z1340 u82 82),(R (R Z5316 u86 86) u96 96),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2339,Z6971,Z2339,Z2339⟩,⟨Z3325,(R (R Z7750 u46 46) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z499 76),Z4638,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1505,(R Z5541 u96 96),Z1505,Z1505⟩,⟨(R u116 (R u100 Z2679 100) 116),(R Z7121 u104 104),(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,Z3633⟩,⟨⟨(R u79 Z749 79),(R Z4853 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5817 u106 106),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2976,(R (R (R Z7234 u18 18) u46 46) u82 82),Z2976,Z2976⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4252 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5200 u84 84) u86 86),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2140,(R (R Z6748 u18 18) u82 82),Z2140,Z2140⟩,⟨(R Z3224 u118 118),(R Z7660 u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z309 15),Z4446,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1390,(R Z5350 u86 86),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6997 u46 46),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3420,(R Z7783 u46 46),Z3420,Z3420⟩⟩,⟨⟨(R u76 Z593 76),Z4692,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1533,Z5579,Z1533,Z1533⟩,⟨(R u113 Z2745 113),(R (R Z7156 u104 104) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3682⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4888 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1907,(R (R Z6034 u18 18) u82 82),Z1907,Z1907⟩,⟨(R Z3014 u106 106),(R (R (R Z7253 u18 18) u46 46) u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4292 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1282,(R Z5239 u84 84),Z1282,Z1282⟩,⟨(R Z2214 u47 47),Z6817,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3254 127),Z7688,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4494,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1418 u12 12),(R Z5384 u86 86),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u113 Z2527 113),(R Z7027 u46 46),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3521,(R (R (R Z7828 u46 46) u104 104) u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z614 76),(R Z4767 u78 78),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1629,(R Z5636 u106 106),Z1629,Z1629⟩,⟨(R u63 Z2826 63),(R (R (R Z7184 u18 18) u46 46) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3733⟩,⟨⟨(R Z965 u84 84),(R (R Z5080 u78 78) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1934,(R (R Z6192 u18 18) u82 82),Z1934,Z1934⟩,⟨Z3071,(R (R (R (R Z7274 u18 18) u46 46) u82 82) u104 104),Z3071,Z3071⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4340,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1309 u18 18),(R Z5279 u84 84),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u48 Z2254 48),Z6900,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u63 Z3271 63),(R (R Z7728 u46 46) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4546 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1482,Z5429,Z1482,Z1482⟩,⟨(R u49 Z2549 49),(R (R Z7052 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3585⟩,⟨⟨(R Z693 u46 46),(R Z4797 u86 86),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1736 u36 36),(R Z5730 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2920 49),(R (R Z7217 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3810⟩,⟨⟨Z1064,(R (R Z5120 u78 78) u106 106),Z1064,Z1064⟩,⟨Z1978,(R (R (R Z6228 u18 18) u82 82) u118 118),Z1978,Z1978⟩,⟨Z3113,Z7356,Z3113,Z3113⟩,(R (R Z4146 u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4162 u78 78) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1074 u86 86),(R Z5136 u78 78),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2002 u47 47),Z6348,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z3124,Z7387,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z226 65),Z4352,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1321,(R Z5289 u84 84),Z1321,Z1321⟩,⟨(R u100 (R u76 Z2288 76) 100),(R (R Z6907 u18 18) u82 82),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u127 Z3292 127),(R Z7737 u46 46),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4596 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1493,(R Z5514 u106 106),Z1493,Z1493⟩,⟨(R u49 Z2610 49),Z7063,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3595⟩,⟨⟨(R u15 Z726 15),Z4823,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1782,(R (R Z5737 u96 96) u106 106),Z1782,Z1782⟩,⟨(R u113 Z2946 113),(R (R Z7222 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4222 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1161 88),(R (R Z5175 u78 78) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2108,Z6672,Z2108,Z2108⟩,⟨Z3195,Z7622,Z3195,Z3195⟩⟩,⟨⟨Z272,Z4414,Z272,Z272⟩,⟨Z1366,(R Z5328 u86 86),Z1366,Z1366⟩,⟨Z2344,(R Z6980 u118 118),Z2344,Z2344⟩,⟨Z3355,(R Z7757 u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z530 15),Z4648,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1510,Z5558,Z1510,Z1510⟩,⟨(R u116 (R u100 Z2690 100) 116),Z7127,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,Z3642⟩,⟨⟨(R u79 Z754 79),(R Z4869 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5840 u106 106),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2984,(R (R Z7240 u18 18) u82 82),Z2984,Z2984⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4264 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1257,(R (R Z5206 u84 84) u86 86),Z1257,Z1257⟩,⟨Z2151,(R (R Z6754 u18 18) u82 82),Z2151,Z2151⟩,⟨(R u63 Z3232 63),(R (R Z7669 u46 46) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4462,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1396,(R Z5362 u86 86),Z1396,Z1396⟩,⟨(R u48 (R (R Z2477 u46 46) u47 47) 48),(R Z7007 u118 118),(R u48 (R (R Z2477 u46 46) u47 47) 48),(R u48 (R (R Z2477 u46 46) u47 47) 48)⟩,⟨Z3458,(R (R Z7801 u104 104) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z602 76),Z4726,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z5591 u106 106),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2773,(R Z7169 u46 46),Z2773,Z2773⟩,Z3694⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5062 u78 78) u84 84) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1918,(R (R Z6104 u18 18) u82 82),Z1918,Z1918⟩,⟨(R u63 Z3024 63),(R (R Z7260 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4306 u86 86),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1288,(R (R Z5251 u84 84) u106 106),Z1288,Z1288⟩,⟨Z2231,Z6833,Z2231,Z2231⟩,⟨(R u127 Z3259 127),(R Z7695 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z406,Z4512,Z406,Z406⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5394 u86 86),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2532 113),(R (R Z7040 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3539,(R Z7845 u46 46),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4773 u84 84) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5685,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2846 127),(R (R Z7192 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3759⟩,⟨⟨(R (R Z995 u24 24) u52 52),(R (R Z5086 u78 78) u86 86),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R Z1950 u46 46),(R (R Z6202 u18 18) u82 82),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z3093 u52 52),(R (R (R Z7281 u18 18) u82 82) u118 118),(R Z3093 u52 52),(R Z3093 u52 52)⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4178 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1086,(R (R (R Z5141 u78 78) u96 96) u106 106),Z1086,Z1086⟩,⟨(R Z2028 u104 104),Z6548,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3140 63),(R Z7432 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4366,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1330,(R (R Z5296 u84 84) u106 106),Z1330,Z1330⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z6912 u18 18) u82 82),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3318,Z7742,Z3318,Z3318⟩⟩,⟨⟨Z478,Z4620,Z478,Z478⟩,⟨Z1497,Z5530,Z1497,Z1497⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7108,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3615⟩,⟨⟨(R u79 Z742 79),Z4836,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1789 u36 36),Z5794,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2955 113),(R (R Z7227 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4230 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1171,(R Z5192 u78 78),Z1171,Z1171⟩,⟨(R Z2130 u106 106),(R (R Z6731 u18 18) u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3209,Z7644,Z3209,Z3209⟩⟩,⟨⟨(R Z295 u78 78),Z4424,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1376,(R Z5334 u86 86),Z1376,Z1376⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6988 u46 46),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3375,Z7762,Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4662 u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1514,Z5565,Z1514,Z1514⟩,⟨(R u49 Z2707 49),(R Z7133 u46 46),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3649⟩,⟨⟨(R u15 Z760 15),Z4877,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1892,(R Z5851 u106 106),Z1892,Z1892⟩,⟨Z2990,(R (R (R Z7246 u18 18) u82 82) u118 118),Z2990,Z2990⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4278 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1262,(R (R Z5224 u84 84) u96 96),Z1262,Z1262⟩,⟨(R Z2159 u46 46),(R (R Z6758 u18 18) u82 82),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7676 u118 118),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4472 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1403,(R (R Z5367 u86 86) u96 96),Z1403,Z1403⟩,⟨(R u49 Z2510 49),(R Z7014 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3465,(R Z7810 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4752 u78 78) u86 86),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5600 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2778,(R (R Z7177 u18 18) u82 82),Z2778,Z2778⟩,Z3703⟩,⟨⟨Z935,(R (R Z5071 u78 78) u84 84),Z935,Z935⟩,⟨Z1923,(R (R Z6174 u18 18) u82 82),Z1923,Z1923⟩,⟨(R u127 Z3051 127),(R (R (R Z7265 u18 18) u82 82) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4000⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4316,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1294,(R (R (R Z5261 u84 84) u96 96) u106 106),Z1294,Z1294⟩,⟨Z2238,(R Z6868 u104 104),Z2238,Z2238⟩,⟨Z3264,(R (R Z7714 u46 46) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u1 Z415 1),(R Z4524 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1465,(R (R Z5400 u86 86) u106 106),Z1465,Z1465⟩,⟨(R u113 Z2536 113),(R (R Z7044 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3557⟩,⟨⟨(R u79 Z657 79),(R Z4778 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5717 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2852 127),(R (R Z7196 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3763⟩,⟨⟨Z1026,(R (R Z5104 u78 78) u96 96),Z1026,Z1026⟩,⟨Z1968,(R (R Z6210 u18 18) u82 82),Z1968,Z1968⟩,⟨(R Z3097 u52 52),(R (R Z7286 u18 18) u82 82),(R Z3097 u52 52),(R Z3097 u52 52)⟩,(R (R Z4128 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4188 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,(R Z5157 u78 78),Z1129,Z1129⟩,⟨(R u48 Z2039 48),Z6608,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u127 Z3154 127),(R Z7442 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z247,Z4376,Z247,Z247⟩,⟨Z1337,(R Z5310 u84 84),Z1337,Z1337⟩,⟨Z2328,Z6927,Z2328,Z2328⟩,⟨Z3322,Z7747,Z3322,Z3322⟩⟩,⟨⟨Z484,Z4628,Z484,Z484⟩,⟨Z1502,(R (R Z5535 u96 96) u106 106),Z1502,Z1502⟩,⟨(R u113 Z2635 113),(R Z7116 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3619⟩,⟨⟨(R u79 Z746 79),(R Z4850 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1817,(R Z5801 u106 106),Z1817,Z1817⟩,⟨Z2965,(R (R (R Z7231 u18 18) u82 82) u104 104),Z2965,Z2965⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4242 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5196 u84 84) u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2135,Z6742,Z2135,Z2135⟩,⟨Z3216,(R Z7648 u46 46),Z3216,Z3216⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4438,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1383,(R (R Z5341 u86 86) u96 96),Z1383,Z1383⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z6994 u104 104),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3412,(R Z7776 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z555 79),Z4676,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1518,(R Z5570 u106 106),Z1518,Z1518⟩,⟨(R u113 Z2739 113),(R Z7152 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3665⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4883 u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1900,(R (R Z5961 u18 18) u82 82),Z1900,Z1900⟩,⟨Z3004,(R (R (R Z7250 u18 18) u82 82) u104 104),Z3004,Z3004⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4286 u86 86) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1268,(R Z5234 u84 84),Z1268,Z1268⟩,⟨Z2204,(R (R Z6763 u18 18) u82 82),Z2204,Z2204⟩,⟨(R u127 Z3251 127),(R (R Z7683 u46 46) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z366,(R Z4486 u106 106),Z366,Z366⟩,⟨Z1412,(R (R Z5372 u86 86) u96 96),Z1412,Z1412⟩,⟨(R u49 Z2524 49),(R Z7023 u46 46),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3510,(R Z7822 u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4761 u78 78) u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5630,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2815 63),(R (R (R Z7181 u18 18) u82 82) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3718⟩,⟨⟨Z940,(R (R Z5076 u78 78) u86 86),Z940,Z940⟩,⟨Z1928,(R (R Z6186 u18 18) u82 82),Z1928,Z1928⟩,⟨(R u127 Z3062 127),(R (R Z7271 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4016⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4328 u96 96),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1301,(R (R Z5267 u84 84) u96 96),Z1301,Z1301⟩,⟨(R u48 Z2243 48),Z6890,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 Z3268 63),Z7722,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4536 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1479,(R Z5407 u86 86),Z1479,Z1479⟩,⟨Z2541,(R (R Z7048 u18 18) u82 82),Z2541,Z2541⟩,Z3569⟩,⟨⟨(R Z669 u78 78),(R (R Z4788 u86 86) u96 96),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z1733 u36 36),(R (R Z5725 u96 96) u106 106),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u116 (R u88 Z2892 88) 116),(R (R Z7201 u18 18) u82 82),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,Z3771⟩,⟨⟨Z1048,(R Z5115 u78 78),Z1048,Z1048⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R (R Z6218 u18 18) u46 46) u82 82),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u116 Z3108 116),Z7320,(R u116 Z3108 116),(R u116 Z3108 116)⟩,(R Z4138 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4206 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1154 u24 24),(R Z5163 u78 78),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2053 u36 36),(R Z6652 u104 104),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u127 Z3165 127),(R Z7586 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z263,(R Z4396 u106 106),Z263,Z263⟩,⟨Z1341,(R Z5318 u86 86),Z1341,Z1341⟩,⟨Z2340,Z6972,Z2340,Z2340⟩,⟨Z3328,(R (R Z7752 u104 104) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4640,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1506,Z5551,Z1506,Z1506⟩,⟨(R u116 (R u100 Z2681 100) 116),Z7122,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,Z3635⟩,⟨⟨(R u79 Z750 79),(R Z4854 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5821 u106 106),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2977,(R (R (R Z7236 u18 18) u82 82) u118 118),Z2977,Z2977⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4254 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R (R Z5201 u84 84) u86 86) u106 106),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2144,(R (R Z6749 u18 18) u82 82),Z2144,Z2144⟩,⟨(R Z3225 u118 118),(R Z7663 u46 46),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z320 15),Z4448,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1392,(R (R Z5352 u86 86) u96 96),Z1392,Z1392⟩,⟨(R u48 Z2471 48),(R Z6999 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3451,(R Z7793 u46 46),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z594 76),Z4698,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),Z5584,(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R Z2750 u118 118),Z7158,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3684⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4892,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,(R (R Z6036 u18 18) u82 82),Z1911,Z1911⟩,⟨(R Z3015 u106 106),(R (R (R Z7255 u18 18) u82 82) u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3938⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4294 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1283,(R (R Z5240 u84 84) u106 106),Z1283,Z1283⟩,⟨Z2218,Z6819,Z2218,Z2218⟩,⟨(R u127 Z3255 127),(R Z7690 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4496,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u76 Z1423 76),(R Z5387 u86 86),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2528 113),(R Z7029 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3524,(R (R Z7829 u46 46) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4768 u84 84) u86 86),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R Z1630 u24 24),(R Z5654 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2834 127),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3735⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5081 u78 78) u86 86) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1936,(R (R Z6193 u18 18) u82 82),Z1936,Z1936⟩,⟨Z3075,(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),Z3075,Z3075⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4342 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1315,(R Z5280 u84 84),Z1315,Z1315⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z6901 u18 18) u82 82),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7729 u46 46),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4548 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1483,Z5431,Z1483,Z1483⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7056,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3587⟩,⟨⟨(R Z694 u46 46),(R Z4798 u86 86),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1737,(R Z5731 u96 96),Z1737,Z1737⟩,⟨(R u49 Z2921 49),(R (R Z7218 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3811⟩,⟨⟨Z1065,(R Z5125 u78 78),Z1065,Z1065⟩,⟨Z1980,(R (R Z6230 u18 18) u82 82),Z1980,Z1980⟩,⟨(R u116 Z3115 116),Z7357,(R u116 Z3115 116),(R u116 Z3115 116)⟩,(R (R Z4148 u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4164 u78 78) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1075,(R Z5137 u78 78),Z1075,Z1075⟩,⟨(R Z2024 u104 104),Z6406,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3127 63),Z7391,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4358,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1324,(R Z5290 u84 84),Z1324,Z1324⟩,⟨Z2295,(R (R Z6908 u18 18) u82 82),Z2295,Z2295⟩,⟨(R u127 Z3295 127),(R Z7739 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4600,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1494,Z5519,Z1494,Z1494⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7067,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3596⟩,⟨⟨(R u15 Z727 15),Z4824,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1783,(R Z5752 u96 96),Z1783,Z1783⟩,⟨(R u113 Z2947 113),(R (R (R Z7223 u18 18) u46 46) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4224 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1162 88),(R (R Z5176 u78 78) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2121,Z6688,Z2121,Z2121⟩,⟨(R Z3198 u46 46),(R Z7636 u104 104),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z277,Z4416,Z277,Z277⟩,⟨Z1369,(R (R Z5329 u86 86) u96 96),Z1369,Z1369⟩,⟨Z2345,Z6981,Z2345,Z2345⟩,⟨Z3357,Z7758,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z531 15),(R Z4649 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1511,(R Z5559 u106 106),Z1511,Z1511⟩,⟨(R u116 (R Z2695 u84 84) 116),(R Z7130 u104 104),(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩,Z3644⟩,⟨⟨(R u79 Z755 79),Z4873,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1871,(R Z5842 u106 106),Z1871,Z1871⟩,⟨Z2986,(R (R (R Z7241 u18 18) u82 82) u104 104),Z2986,Z2986⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4266 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1259,(R (R Z5207 u84 84) u86 86),Z1259,Z1259⟩,⟨Z2152,(R (R Z6755 u18 18) u82 82),Z2152,Z2152⟩,⟨(R u63 Z3233 63),(R (R Z7671 u104 104) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4466,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1398,(R (R Z5364 u86 86) u96 96),Z1398,Z1398⟩,⟨(R u48 (R (R Z2478 u46 46) u47 47) 48),(R Z7009 u104 104),(R u48 (R (R Z2478 u46 46) u47 47) 48),(R u48 (R (R Z2478 u46 46) u47 47) 48)⟩,⟨Z3460,(R Z7802 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u76 Z603 76),Z4728,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1553,Z5596,Z1553,Z1553⟩,⟨Z2774,(R (R Z7173 u18 18) u82 82),Z2774,Z2774⟩,Z3696⟩,⟨⟨Z917,(R (R Z5064 u78 78) u84 84),Z917,Z917⟩,⟨Z1919,(R Z6144 u104 104),Z1919,Z1919⟩,⟨(R u63 Z3025 63),(R (R (R Z7261 u18 18) u46 46) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z3984 u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4308 u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1289,(R Z5253 u84 84),Z1289,Z1289⟩,⟨Z2235,Z6842,Z2235,Z2235⟩,⟨(R u127 Z3260 127),Z7696,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4518 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1447,(R Z5395 u86 86),Z1447,Z1447⟩,⟨(R u113 Z2533 113),(R (R Z7041 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3540⟩,⟨⟨(R u15 Z622 15),(R Z4775 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5688 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2847 127),(R (R Z7193 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3760⟩,⟨⟨(R (R (R Z996 u18 18) u24 24) u52 52),(R (R Z5087 u78 78) u86 86),(R (R (R Z996 u18 18) u24 24) u52 52),(R (R (R Z996 u18 18) u24 24) u52 52)⟩,⟨Z1955,(R (R Z6204 u18 18) u82 82),Z1955,Z1955⟩,⟨Z3094,(R (R Z7282 u18 18) u82 82),Z3094,Z3094⟩,(R (R Z4122 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4180 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1096,(R (R Z5145 u78 78) u96 96),Z1096,Z1096⟩,⟨Z2029,Z6568,Z2029,Z2029⟩,⟨(R u127 Z3151 127),Z7433,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4368,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1333,(R (R Z5297 u84 84) u106 106),Z1333,Z1333⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R (R Z6913 u18 18) u46 46) u82 82),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3319,Z7743,Z3319,Z3319⟩⟩,⟨⟨(R Z480 u12 12),(R Z4622 u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1499,Z5531,Z1499,Z1499⟩,⟨(R u113 Z2632 113),(R Z7111 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3616⟩,⟨⟨(R u79 Z743 79),(R Z4838 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1796 100),(R Z5796 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2956 113),(R (R Z7228 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4232 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1181,(R (R Z5193 u84 84) u86 86),Z1181,Z1181⟩,⟨(R Z2131 u106 106),Z6735,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3210,(R Z7645 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R Z296 u86 86),(R Z4426 u96 96),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1377,(R Z5338 u86 86),Z1377,Z1377⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z6990 u118 118),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3380,(R (R Z7764 u46 46) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4664 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1515,(R Z5566 u106 106),Z1515,Z1515⟩,⟨(R u49 Z2717 49),Z7136,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3651⟩,⟨⟨(R u15 Z761 15),Z4878,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1894,(R Z5852 u106 106),Z1894,Z1894⟩,⟨Z2992,(R (R Z7247 u18 18) u82 82),Z2992,Z2992⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4280 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1264,(R Z5226 u84 84),Z1264,Z1264⟩,⟨(R Z2162 u46 46),(R (R Z6759 u18 18) u82 82),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u127 Z3248 127),Z7677,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4480,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1405,(R (R Z5368 u86 86) u96 96),Z1405,Z1405⟩,⟨(R u49 Z2514 49),(R Z7017 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3467,(R Z7814 u46 46),Z3467,Z3467⟩⟩,⟨⟨(R u76 Z607 76),(R Z4754 u78 78),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5601 u96 96) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2779,(R (R Z7178 u18 18) u82 82),Z2779,Z2779⟩,Z3704⟩,⟨⟨Z936,(R (R Z5072 u78 78) u84 84),Z936,Z936⟩,⟨Z1924,(R (R Z6176 u18 18) u82 82),Z1924,Z1924⟩,⟨(R u127 Z3056 127),(R (R Z7266 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4002⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4320,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1295,(R (R Z5262 u84 84) u96 96),Z1295,Z1295⟩,⟨Z2240,(R Z6870 u46 46),Z2240,Z2240⟩,⟨(R u63 Z3265 63),(R (R Z7716 u104 104) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4526 u96 96) u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1470,(R (R Z5401 u86 86) u106 106),Z1470,Z1470⟩,⟨(R u113 Z2537 113),(R (R Z7045 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3559⟩,⟨⟨(R u79 Z658 79),(R Z4779 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5718 u96 96) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2859,(R (R Z7197 u18 18) u82 82),Z2859,Z2859⟩,Z3764⟩,⟨⟨Z1031,(R (R Z5108 u78 78) u106 106),Z1031,Z1031⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z6212 u18 18) u82 82),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u116 Z3099 116),(R (R (R (R Z7288 u18 18) u46 46) u82 82) u118 118),(R u116 Z3099 116),(R u116 Z3099 116)⟩,(R Z4130 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4190 u84 84) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1141,(R (R Z5158 u78 78) u106 106),Z1141,Z1141⟩,⟨(R u48 Z2044 48),(R Z6624 u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u127 Z3162 127),(R Z7473 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z249,(R Z4378 u96 96),Z249,Z249⟩,⟨(R Z1338 u82 82),(R Z5312 u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2329,Z6934,Z2329,Z2329⟩,⟨Z3323,(R Z7748 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R Z485 u12 12),Z4630,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1503,(R Z5539 u96 96),Z1503,Z1503⟩,⟨(R u113 Z2636 113),Z7117,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3620⟩,⟨⟨(R u79 Z747 79),(R Z4851 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5805,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2966,(R (R Z7232 u18 18) u82 82),Z2966,Z2966⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4246 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2138,(R Z6746 u118 118),Z2138,Z2138⟩,⟨Z3219,(R Z7650 u118 118),Z3219,Z3219⟩⟩,⟨⟨Z300,Z4440,Z300,Z300⟩,⟨Z1388,(R Z5343 u86 86),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6995,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3417,(R Z7777 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z556 79),Z4684,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1519,(R Z5571 u106 106),Z1519,Z1519⟩,⟨(R u113 Z2743 113),(R Z7153 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3672⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4884 u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1901,(R (R Z5962 u18 18) u82 82),Z1901,Z1901⟩,⟨Z3009,(R (R Z7251 u18 18) u82 82),Z3009,Z3009⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4288 u86 86) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1273,(R (R Z5236 u84 84) u96 96),Z1273,Z1273⟩,⟨(R Z2210 u47 47),Z6808,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3252 127),(R Z7684 u46 46),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4488 u106 106),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1415 u12 12),(R Z5382 u86 86),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u113 Z2525 113),(R Z7025 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3512,(R (R Z7825 u104 104) u118 118),Z3512,Z3512⟩⟩,⟨⟨(R u76 Z612 76),(R Z4763 u78 78),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1627 u24 24),(R Z5632 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2820 63),(R (R Z7182 u18 18) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3719⟩,⟨⟨Z941,(R (R (R Z5077 u78 78) u86 86) u96 96),Z941,Z941⟩,⟨Z1930,(R (R Z6188 u18 18) u82 82),Z1930,Z1930⟩,⟨(R u127 Z3063 127),(R (R (R Z7272 u18 18) u82 82) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4020⟩⟩,⟨⟨⟨Z194,Z4336,Z194,Z194⟩,⟨Z1304,(R Z5277 u84 84),Z1304,Z1304⟩,⟨Z2245,Z6891,Z2245,Z2245⟩,⟨(R u63 Z3269 63),(R Z7723 u46 46),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4542 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1480,(R Z5410 u86 86),Z1480,Z1480⟩,⟨(R u49 Z2546 49),(R (R (R Z7049 u18 18) u46 46) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3572⟩,⟨⟨Z688,(R Z4790 u86 86),Z688,Z688⟩,⟨(R Z1734 u36 36),(R Z5726 u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u116 (R u88 Z2903 88) 116),(R (R Z7215 u18 18) u82 82),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,Z3773⟩,⟨⟨Z1049,(R (R Z5116 u78 78) u96 96),Z1049,Z1049⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R (R Z6220 u18 18) u46 46) u82 82),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u116 Z3111 116),Z7342,(R u116 Z3111 116),(R u116 Z3111 116)⟩,(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4208 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1156 88),(R (R Z5165 u78 78) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2083,Z6656,Z2083,Z2083⟩,⟨(R u127 Z3166 127),Z7591,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z267,Z4400,Z267,Z267⟩,⟨Z1343,(R (R Z5320 u86 86) u106 106),Z1343,Z1343⟩,⟨Z2341,(R Z6975 u104 104),Z2341,Z2341⟩,⟨Z3351,(R Z7753 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z512,Z4642,Z512,Z512⟩,⟨Z1507,(R Z5552 u106 106),Z1507,Z1507⟩,⟨(R u116 Z2684 116),Z7123,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3637⟩,⟨⟨(R u79 Z751 79),(R Z4857 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5826,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2978,(R (R Z7237 u18 18) u82 82),Z2978,Z2978⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4258 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1235,(R (R Z5202 u84 84) u86 86),Z1235,Z1235⟩,⟨Z2145,(R (R Z6751 u18 18) u82 82),Z2145,Z2145⟩,⟨(R Z3227 u118 118),(R Z7665 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z328 79),Z4450,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1393,(R Z5354 u86 86),Z1393,Z1393⟩,⟨(R u48 Z2472 48),Z7000,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3452,(R Z7797 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z595 76),Z4700,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5586,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2767,(R Z7159 u46 46),Z2767,Z2767⟩,Z3689⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4896,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1912,(R Z6096 u118 118),Z1912,Z1912⟩,⟨(R Z3016 u106 106),(R (R Z7256 u18 18) u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R Z3946 u106 106)⟩⟩,⟨⟨⟨Z139,(R Z4296 u86 86),Z139,Z139⟩,⟨Z1285,(R Z5245 u84 84),Z1285,Z1285⟩,⟨Z2219,Z6823,Z2219,Z2219⟩,⟨(R u127 Z3256 127),Z7691,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4502,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1424,(R Z5388 u86 86),Z1424,Z1424⟩,⟨(R u113 Z2529 113),(R (R Z7032 u46 46) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3528,(R (R Z7832 u104 104) u118 118),Z3528,Z3528⟩⟩,⟨⟨(R u76 Z616 76),(R Z4770 u84 84),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R Z1631 u24 24),(R (R Z5656 u96 96) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z2837 127),(R (R Z7187 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3739⟩,⟨⟨(R Z967 u84 84),(R (R Z5082 u78 78) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1937,(R (R Z6194 u18 18) u82 82),Z1937,Z1937⟩,⟨Z3084,(R (R (R Z7277 u18 18) u82 82) u104 104),Z3084,Z3084⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4344 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1317,(R Z5282 u84 84),Z1317,Z1317⟩,⟨(R u100 Z2276 100),(R (R Z6902 u18 18) u82 82),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u63 Z3273 63),(R Z7732 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4550 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1490,Z5445,Z1490,Z1490⟩,⟨(R u116 (R u113 Z2570 113) 116),Z7058,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3589⟩,⟨⟨(R Z695 u46 46),(R Z4815 u96 96),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u100 Z1751 100),(R (R Z5732 u96 96) u106 106),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2932 49),(R (R Z7219 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3813⟩,⟨⟨(R Z1070 u86 86),(R (R Z5127 u78 78) u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1981,(R (R Z6232 u18 18) u82 82),Z1981,Z1981⟩,⟨Z3116,Z7361,Z3116,Z3116⟩,(R Z4156 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26328 ok26328)
