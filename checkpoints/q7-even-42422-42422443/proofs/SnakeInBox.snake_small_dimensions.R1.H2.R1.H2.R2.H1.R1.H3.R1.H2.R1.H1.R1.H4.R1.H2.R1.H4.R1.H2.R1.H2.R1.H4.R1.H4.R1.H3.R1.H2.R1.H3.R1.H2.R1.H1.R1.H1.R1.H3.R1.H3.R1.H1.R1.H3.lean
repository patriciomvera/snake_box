import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s31988 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342685) (lf 909824986230177828) (lf 90117)) (node (lf 127005875298439) (lf 981902379597906006) (lf 945866980207509578) (lf 127005875298439)) (node (lf 98531217785703672605851654) (lf 963864884029227052) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943791) (lf 882810542673657912) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476885643) (lf 878307490117713936) (lf 801731997163995174) (lf 11476885643)) (node (lf 96218744414351) (lf 1116971880478769168) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361377491) (lf 1135006070466052148) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956054201) (lf 129755190820972) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013756563) (lf 1134996726765027356) (lf 990889780730888242) (lf 12013756563)) (node (lf 101717107957927) (lf 105558753935384) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 136347495530568) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067569) (lf 8117450174931155845132) (lf 8658067569) (lf 8658067569))) (node (node (lf 88521223348365) (lf 107214598438966) (lf 107759924707388) (lf 88521223348365)) (node (lf 33539064438813) (lf 864776897878818844) (lf 33539064438813) (lf 33539064438813)) (node (lf 7986798631) (lf 945837291984273428) (lf 7986798631) (lf 7986798631)) (node (lf 3457327) (lf 882786895388966932) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597579) (lf 3457393) (lf 101162854842404) (lf 1597579)) (node (lf 1333122668064718884) (lf 864770297587499024) (lf 8707854110164899299410) (lf 1333122668064718884)) (node (lf 50033081294923) (lf 6862999539014284247086) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577880275) (lf 127550328660028) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321394720907) (lf 89620666875928) (lf 1062940778772791334) (lf 86321394720907)) (node (lf 32439284424723) (lf 1116978477548142616) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135043605) (lf 100061195862070) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315739) (lf 828739301008506892) (lf 16846315739) (lf 16846315739))) (node (node (lf 98966516703378) (lf 963877534184423468) (lf 118759202127922) (lf 98966516703378)) (node (lf 4362543159) (lf 136347495530520) (lf 4362543159) (lf 4362543159)) (node (lf 1810649) (lf 119852807913548) (lf 1810649) (lf 1810649)) (node (lf 3285391) (lf 990910674673303564) (lf 3285391) (lf 3285391))) (node (node (lf 778263) (lf 107214866874426) (lf 1044956066809086012) (lf 778263)) (node (lf 95509714830349899516968988) (lf 9150512887853136592924) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8121098345) (lf 108864469516324) (lf 8121098345) (lf 8121098345)) (node (lf 3350935) (lf 7748524305053594992660) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 107759924707364) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 6641602564839673528336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59929625469003) (lf 6863008549512073887796) (lf 59929625469003) (lf 59929625469003)) (node (lf 2023543) (lf 118760544919622) (lf 2023543) (lf 2023543))) (node (node (lf 9731956871) (lf 113260637044760) (lf 1044953871946678310) (lf 9731956871)) (node (lf 1482805) (lf 95662612267032) (lf 1482805) (lf 1482805)) (node (lf 1108004270018969750) (lf 102260219150394) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 114852675792889672658419772) (lf 8560036924712169029644) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 963870385950048390) (lf 107214061273134) (lf 8117450199120411656248) (lf 963870385950048390)) (node (lf 106115288719541) (lf 138546787516440) (lf 106115288719541) (lf 106115288719541)) (node (lf 1876163) (lf 860268902083624972) (lf 1876163) (lf 1876163)) (node (lf 3326229) (lf 909808493555646484) (lf 3326229) (lf 3326229))) (node (node (lf 4362346525) (lf 5637734435) (lf 8560199085085080240196) (lf 4362346525)) (node (lf 12953526433) (lf 6862999537914772619308) (lf 12953526433) (lf 12953526433)) (node (lf 16846266603) (lf 7785406500) (lf 16846266603) (lf 16846266603)) (node (lf 3293511) (lf 1062968269248233492) (lf 3293511) (lf 3293511)))) (node (node (node (lf 204805) (lf 94568939282476) (lf 1062964968028782628) (lf 204805)) (node (lf 11611234445) (lf 819734301850910736) (lf 11611234445) (lf 11611234445)) (node (lf 16040714439) (lf 9150449850652492824628) (lf 16040714439) (lf 16040714439)) (node (lf 16577650871) (lf 1044950569250971730) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715085) (lf 878297595318222876) (lf 8707746001783609655338) (lf 10805715085)) (node (lf 33538661720085) (lf 864791188308672536) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003542139035) (lf 1116998268757835840) (lf 138003542139035) (lf 138003542139035)) (node (lf 1007735) (lf 972878683977482252) (lf 1007735) (lf 1007735))) (node (node (lf 8043618171440365453450) (lf 981891933230809140) (lf 1044953873154637880) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 810733699665920028) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 945832893937762316) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 6789203541226405904404) (lf 3227941) (lf 3227941))) (node (node (lf 1400995) (lf 10939662412) (lf 1044942873474957380) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 7084387488397454164012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 110016824881924623630630956) (lf 105014501474342) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3195219) (lf 1062940778772611108) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195235) (lf 1044932977064558628) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 119859854573658) (lf 118760812740682) (lf 1035927981061849222)) (node (lf 118211393151111) (lf 1135001672419442732) (lf 118211393151111) (lf 118211393151111)) (node (lf 1076488969238724782) (lf 990893079467360312) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1155085) (lf 927848735286345744) (lf 801732000922091558) (lf 1155085)) (node (lf 11745468561) (lf 9298140877041540218896) (lf 11745468561) (lf 11745468561)) (node (lf 1089988771729391762) (lf 9298140896832749518900) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153058410315055288) (lf 666609714691473420) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 29139004497941) (lf 878300894926897196) (lf 8117450195821876772914) (lf 29139004497941)) (node (lf 135802102669479) (lf 5100863512) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718491165) (lf 1117005965339246664) (lf 68725718491165) (lf 68725718491165)) (node (lf 8657969217) (lf 7453376395475658784780) (lf 8657969217) (lf 8657969217))) (node (node (lf 720662262378037388) (lf 864793393975787578) (lf 990902974870536252) (lf 720662262378037388)) (node (lf 35738221977629) (lf 927827290380369948) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638257863) (lf 1044916484390510612) (lf 15638257863) (lf 15638257863)) (node (lf 3227955) (lf 1044916484390223892) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1089541) (lf 3178869) (lf 14496006180) (lf 1089541)) (node (lf 58827831894059) (lf 79170474541072) (lf 1062964968565866578) (lf 58827831894059)) (node (lf 99740291233317385855918146) (lf 9150395804158429397038) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16309182643) (lf 12818743356) (lf 16309182643) (lf 16309182643))) (node (node (lf 95118293049477) (lf 95668450738200) (lf 7748515307749944885286) (lf 95118293049477)) (node (lf 92487031319405306755432466) (lf 819749693805658136) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311441748167) (lf 100061195894838) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846119099) (lf 909804095509135372) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 107213927350316) (lf 882806686598266936) (lf 1237015)) (node (lf 8120639543) (lf 1117005965339246616) (lf 8120639543) (lf 8120639543)) (node (lf 2105561) (lf 981902372551442508) (lf 2105561) (lf 2105561)) (node (lf 3178765) (lf 8560280119092047478796) (lf 3178765) (lf 3178765))) (node (node (lf 1319063) (lf 107215269199936) (lf 127551134302268) (lf 1319063)) (node (lf 516151) (lf 1134992876326518812) (lf 516151) (lf 516151)) (node (lf 136355080093924) (lf 115461539381284) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473729) (lf 7748542319452104507412) (lf 3473729) (lf 3473729)))) (node (node (node (lf 319495) (lf 3416479) (lf 1044943972181000228) (lf 319495)) (node (lf 33538124898341) (lf 774698305845559312) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132458639373) (lf 9150404814656219037748) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121147447) (lf 1062958370959122502) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 117658683621400) (lf 990883185271996454) (lf 13892706443)) (node (lf 33538661834789) (lf 95665028186136) (lf 33538661834789) (lf 33538661834789)) (node (lf 1794139) (lf 1135009369001164858) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 7231889365801174908940) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3959660571) (lf 95668451278894) (lf 7453376419664914595896) (lf 3959660571)) (node (lf 105565532897460) (lf 7084324429206577840156) (lf 105565532897460) (lf 105565532897460)) (node (lf 1892547) (lf 860278797688422412) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 1044916484390027284) (lf 3490073) (lf 3490073))) (node (node (lf 10805813393) (lf 119859854393416) (lf 8117513256112264724548) (lf 10805813393)) (node (lf 565315) (lf 7600869300864496861228) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 860288695038050342) (lf 16040943787) (lf 16040943787)) (node (lf 3244363) (lf 990873289667346452) (lf 3244363) (lf 3244363)))) (node (node (node (lf 598041) (lf 89619861536784) (lf 14496464932) (lf 598041)) (node (lf 129753983303820) (lf 9297996761853464100880) (lf 129753983303820) (lf 129753983303820)) (node (lf 1695889) (lf 98961684234292) (lf 1695889) (lf 1695889)) (node (lf 66528306077753) (lf 127557845901416) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1204243) (lf 878301993364799516) (lf 1062968270724628522) (lf 1204243)) (node (lf 101716973740181) (lf 100061195714584) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407790235) (lf 9150512907644345892928) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105595) (lf 882782497342455820) (lf 2105595) (lf 2105595))) (node (node (lf 33537319477261) (lf 1135014320561684532) (lf 8707854095871248138296) (lf 33537319477261)) (node (lf 855786745484361882) (lf 9297969746852769595420) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315693605) (lf 1044940126306500620) (lf 7315693605) (lf 7315693605)) (node (lf 3375401) (lf 972875385979420692) (lf 3375401) (lf 3375401))) (node (node (lf 6778429477) (lf 113262784577614) (lf 972892981521170502) (lf 6778429477)) (node (lf 13222035588) (lf 837764096207568940) (lf 13222035588) (lf 13222035588)) (node (lf 139104127590573) (lf 882798991828877354) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342675) (lf 882798990016725028) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 882806686598234148) (lf 1335429)) (node (lf 7046750245) (lf 138551552344176) (lf 8707908148962381332554) (lf 7046750245)) (node (lf 1035941177349128326) (lf 94565516804140) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1657395039200723052) (lf 101162855161912) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 42334217707533) (lf 963877532305375248) (lf 8117396146029278461990) (lf 42334217707533)) (node (lf 11678351504) (lf 864776894657298456) (lf 11678351504) (lf 11678351504)) (node (lf 64327672045651) (lf 7084387493895012302902) (lf 64327672045651) (lf 64327672045651)) (node (lf 2056315) (lf 972858892767887372) (lf 2056315) (lf 2056315))) (node (node (lf 83418980840616371656237074) (lf 94568939323436) (lf 891810590539431986) (lf 83418980840616371656237074)) (node (lf 9076653869361651925142) (lf 7516782616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353243) (lf 138546787287112) (lf 16980353243) (lf 16980353243)) (node (lf 2105593) (lf 8117477196528920117260) (lf 2105593) (lf 2105593))) (node (node (lf 990878240020267148) (lf 107214866579514) (lf 118761349333052) (lf 990878240020267148)) (node (lf 68723839311901) (lf 85769423749148) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781959) (lf 93464864047140) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 7453367392674450538516) (lf 3359031) (lf 3359031)))) (node (node (node (lf 565253) (lf 3342709) (lf 7785119780) (lf 565253)) (node (lf 102816082665643) (lf 1116971880478343184) (lf 127557845287016) (lf 102816082665643)) (node (lf 99740291233317385788735498) (lf 864786791604420654) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528305913909) (lf 118760410701892) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 774704907479523466) (lf 100066497314840) (lf 8707745999584586399782) (lf 774704907479523466)) (node (lf 102816485367955) (lf 927836086473162776) (lf 102816485367955) (lf 102816485367955)) (node (lf 119311441649815) (lf 864793388674187322) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926889558125) (lf 1044912086343516172) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3691175955) (lf 810743601377476654) (lf 990893079265771576) (lf 3691175955)) (node (lf 66524816023605) (lf 7516880920) (lf 66524816023605) (lf 66524816023605)) (node (lf 942181) (lf 138546787516492) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 1044912087149379596) (lf 3375377) (lf 3375377))) (node (node (lf 1269903) (lf 107215269298240) (lf 972886384317087812) (lf 1269903)) (node (lf 1564855) (lf 9298140883638609985564) (lf 1564855) (lf 1564855)) (node (lf 16644907236) (lf 120959097602084) (lf 16644907236) (lf 16644907236)) (node (lf 3178821) (lf 909808496374530068) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208351879) (lf 3539325) (lf 118760812396580) (lf 11208351879)) (node (lf 59927477723179) (lf 6715425569931664982032) (lf 59927477723179) (lf 59927477723179)) (node (lf 12249124504285601153036) (lf 837768492375031860) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16712130803) (lf 990902975072010314) (lf 16712130803) (lf 16712130803))) (node (node (lf 7600842263877932630150) (lf 10939662360) (lf 8707691958588081111082) (lf 7600842263877932630150)) (node (lf 64324987412517) (lf 864790088797028376) (lf 64324987412517) (lf 64324987412517)) (node (lf 67626072694859) (lf 105558754000960) (lf 67626072694859) (lf 67626072694859)) (node (lf 140754468946156) (lf 8707628891700623392780) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 10537361547) (lf 837768497676632116) (lf 972888582535069752) (lf 10537361547)) (node (lf 136352328261814) (lf 9150359765465805717532) (lf 136352328261814) (lf 136352328261814)) (node (lf 1925283) (lf 828739303625916428) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 747678906030800916) (lf 3473693) (lf 3473693))) (node (node (lf 1319057) (lf 136352529055816) (lf 990910678431400004) (lf 1319057)) (node (lf 1614019) (lf 810742498443296812) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 891817740720455718) (lf 1941613) (lf 1941613)) (node (lf 3391821) (lf 801731996492808228) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2885804043) (lf 774708755769425936) (lf 1062977062656868388) (lf 2885804043)) (node (lf 11142328850567594852390) (lf 9298023783451228373008) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 63227757764691) (lf 1135006070465953844) (lf 63227757764691) (lf 63227757764691)) (node (lf 13872496543863466164280) (lf 14497079412) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3422773267) (lf 107212853280796) (lf 1044928579823796266) (lf 3422773267)) (node (lf 12349513876) (lf 864793387331960856) (lf 12349513876) (lf 12349513876)) (node (lf 1126020867820175514) (lf 1135012667535818816) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2056439) (lf 990868890009960460) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569869) (lf 878307492667850806) (lf 1062950674914705464) (lf 51131384569869)) (node (lf 9224227823600260169882) (lf 7084387479601361141788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906709733) (lf 105012756643852) (lf 15906709733) (lf 15906709733)) (node (lf 3309867) (lf 7231952420594004721684) (lf 3309867) (lf 3309867))) (node (node (lf 3154436103) (lf 1135020368882270286) (lf 1062968272603676742) (lf 3154436103)) (node (lf 47834058006599) (lf 864785691555921964) (lf 47834058006599) (lf 47834058006599)) (node (lf 138554371817644) (lf 1044940128319766570) (lf 138554371817644) (lf 138554371817644)) (node (lf 3490135) (lf 990885382684229668) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 118759604289572) (lf 1335431)) (node (lf 466981) (lf 783705503086870544) (lf 1044953874899468370) (lf 466981)) (node (lf 7047028807) (lf 94565516869676) (lf 7047028807) (lf 7047028807)) (node (lf 7852679251) (lf 14497079356) (lf 7852679251) (lf 7852679251))) (node (node (lf 81000834017446539126980612) (lf 107212048302096) (lf 882796790993616934) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 85767544340504) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 864791191529979958) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599027) (lf 666609718449569804) (lf 16980599027) (lf 16980599027))) (node (node (lf 99516339626131) (lf 927836092177694764) (lf 972892980178993202) (lf 99516339626131)) (node (lf 35737953558581) (lf 5637767192) (lf 35737953558581) (lf 35737953558581)) (node (lf 138553297944732) (lf 138546787516488) (lf 138553297944732) (lf 138553297944732)) (node (lf 3187075) (lf 972892977628856332) (lf 3187075) (lf 3187075))) (node (node (lf 270351) (lf 963877535123947578) (lf 120960775323708) (lf 270351)) (node (lf 68723570745373) (lf 85769423781916) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908841) (lf 12818284580) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 8560172037099036901396) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 118760409694244) (lf 2483200005)) (node (lf 102816082649227) (lf 7084252365015470014480) (lf 1062970466124005468) (lf 102816082649227)) (node (lf 1053962173196812426) (lf 1116988373153153070) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 112434676557187077582258228) (lf 1044942872669577284) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 3154255887) (lf 107215269134360) (lf 8560199068592405823526) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 94565516541976) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116066455) (lf 102259682246714) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329366077) (lf 6789149493632830849036) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642899) (lf 864786796906020910) (lf 7305793459875714990136) (lf 14429642899)) (node (lf 4362543129) (lf 119854284357656) (lf 4362543129) (lf 4362543129)) (node (lf 106994141370981130044981282) (lf 981902372551442516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 828743699055018004) (lf 3522833) (lf 3522833))) (node (node (lf 1564815) (lf 1116999922857476160) (lf 891820486144081988) (lf 1564815)) (node (lf 11806492703664705601592) (lf 6641611587432091074604) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449960491) (lf 129749620351012) (lf 7449960491) (lf 7449960491)) (node (lf 3342661) (lf 8707809040083765051412) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13356032135) (lf 3441023) (lf 111058459639844) (lf 13356032135)) (node (lf 59926403915789) (lf 810727103401459728) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920488879339913230) (lf 864790089333997620) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880279) (lf 1062960569982378058) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971784716) (lf 138551552344088) (lf 1062942977796046890) (lf 1224996691971784716)) (node (lf 64325524332597) (lf 98961684070424) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003542139091) (lf 1116998268757803072) (lf 138003542139091) (lf 138003542139091)) (node (lf 140754468831452) (lf 828739301277106188) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 14698111123) (lf 107214463926324) (lf 8117513249515194957880) (lf 14698111123)) (node (lf 33539064422427) (lf 9297942725255005323292) (lf 33539064422427) (lf 33539064422427)) (node (lf 8929278100447367282850) (lf 882782499154460684) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 972868788909555732) (lf 3473695) (lf 3473695))) (node (node (lf 319523) (lf 5637767203) (lf 8560280149878373056580) (lf 319523)) (node (lf 1613893) (lf 7084369473998944649260) (lf 1613893) (lf 1613893)) (node (lf 68727060930637) (lf 990896932522786854) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440975) (lf 909818389160312868) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11476770955) (lf 878300893047848976) (lf 765703200144965670) (lf 11476770955)) (node (lf 11745452175) (lf 1116971880478736400) (lf 11745452175) (lf 11745452175)) (node (lf 50033618214931) (lf 9150512901047276126260) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905775456441) (lf 1062977068226936936) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013707411) (lf 963877533110681628) (lf 828760195756130354) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 1135009369000722456) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605909) (lf 113254932774984) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023615) (lf 7305793435686459179020) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280076) (lf 107214598209590) (lf 118760409694268) (lf 85837127663781805736280076)) (node (lf 68723839311931) (lf 9150422815860589019164) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 105013293056020) (lf 1892455) (lf 1892455)) (node (lf 3522861) (lf 8117396136133673811988) (lf 3522861) (lf 3522861))) (node (node (lf 56628540137479) (lf 13087146068) (lf 8707908146763358076998) (lf 56628540137479)) (node (lf 56630687948871) (lf 9298023798844391161900) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584211023) (lf 882803389875388466) (lf 7584211023) (lf 7584211023)) (node (lf 3539291) (lf 828760191729549348) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 945853783786012708) (lf 155653)) (node (lf 819750800901554310) (lf 117660831318102) (lf 990910678834053194) (lf 819750800901554310)) (node (lf 98531217821732469624815622) (lf 981879282807144492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911055) (lf 882806688410271800) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624369291) (lf 107212047974416) (lf 7231925408891845099558) (lf 13624369291)) (node (lf 131403384971407) (lf 927820693713305616) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605092909203) (lf 9150548929844295155764) (lf 133605092909203) (lf 133605092909203)) (node (lf 136904835801273) (lf 666609713080860684) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161240211) (lf 1135014318951071772) (lf 1044932977064640562) (lf 14161240211)) (node (lf 101717107957911) (lf 105560632983576) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718556749) (lf 138546787221576) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658067521) (lf 8560172032700990390284) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506840682645) (lf 1116999922186387510) (lf 118760543928380) (lf 121506840682645)) (node (lf 68723570860077) (lf 9150449837458353291292) (lf 68723570860077) (lf 68723570860077)) (node (lf 6912794663) (lf 118760074805268) (lf 6912794663) (lf 6912794663)) (node (lf 3506479) (lf 945837291111677972) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1335443) (lf 3482023) (lf 107756703416356) (lf 1335443)) (node (lf 1400875) (lf 79169669234704) (lf 990907374527807570) (lf 1400875)) (node (lf 58829174317131) (lf 7084360467899201519662) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577880243) (lf 127556167467068) (lf 16577880243) (lf 16577880243))) (node (node (lf 95118293049483) (lf 107212852920344) (lf 91267250225190) (lf 95118293049483)) (node (lf 63225878470707) (lf 1134992876326060056) (lf 63225878470707) (lf 63225878470707)) (node (lf 1761367) (lf 963870381587365942) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 76969840771084) (lf 16846315707) (lf 16846315707))) (node (node (lf 98966046916740) (lf 981879287706239020) (lf 8560280139982768406578) (lf 98966046916740)) (node (lf 35737953558553) (lf 138546787221528) (lf 35737953558553) (lf 35737953558553)) (node (lf 17248788697) (lf 7516880972) (lf 17248788697) (lf 17248788697)) (node (lf 3293443) (lf 1044953870201847820) (lf 3293443) (lf 3293443))) (node (node (lf 516111) (lf 1135009371618508858) (lf 1062970465587003452) (lf 516111)) (node (lf 1564735) (lf 981870486714220572) (lf 1564735) (lf 1564735)) (node (lf 7584161865) (lf 108858027065380) (lf 7584161865) (lf 7584161865)) (node (lf 3375425) (lf 8117459186528457113620) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 945864778902454308) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 6862963493724590800912) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51132458688525) (lf 7084369478396991160372) (lf 51132458688525) (lf 51132458688525)) (node (lf 8121147507) (lf 118760544133190) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745239183) (lf 113262784528408) (lf 1062968270456193062) (lf 11745239183)) (node (lf 33538930286643) (lf 927837185984806936) (lf 33538930286643) (lf 33538930286643)) (node (lf 1108003719927611542) (lf 1135009369000869946) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 114852675792889672658288700) (lf 8707610877302113878028) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1677910037) (lf 95668451049518) (lf 8560172056890246201400) (lf 1677910037)) (node (lf 136901614297269) (lf 1135043453861691416) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876131) (lf 666609717040283660) (lf 1876131) (lf 1876131)) (node (lf 3375385) (lf 945837291111481364) (lf 3375385) (lf 3375385))) (node (node (lf 2214797329) (lf 5637734467) (lf 8707773037675025088580) (lf 2214797329)) (node (lf 17248559289) (lf 7084360466799689891884) (lf 17248559289) (lf 17248559289)) (node (lf 15906726091) (lf 860280998456541222) (lf 15906726091) (lf 15906726091)) (node (lf 3342663) (lf 118757188861972) (lf 3342663) (lf 3342663)))) (node (node (node (lf 204817) (lf 107214597963811) (lf 115456506216484) (lf 204817)) (node (lf 15906218155) (lf 819734302656217104) (lf 15906218155) (lf 15906218155)) (node (lf 13893165199) (lf 9298023803242437673012) (lf 13893165199) (lf 13893165199)) (node (lf 9150697582724241866934) (lf 1062964968028889170) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10805715085) (lf 810737553593761820) (lf 8560181056392919564330) (lf 10805715085)) (node (lf 64325524299813) (lf 100060390408216) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003407855819) (lf 1135012667535753280) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007727) (lf 8117396131735627300876) (lf 1007727) (lf 1007727))) (node (node (lf 1286173) (lf 107214464221236) (lf 1062968271664152632) (lf 1286173)) (node (lf 138001260109995) (lf 810733700471226396) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258149) (lf 118760074739724) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 801722101559345172) (lf 3260709) (lf 3260709))) (node (node (lf 1466531) (lf 13087146060) (lf 1062957271984472132) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 837764093523214380) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 110016382146554406048989228) (lf 828755796300333098) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3227987) (lf 91267250044964) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1106053) (lf 3260771) (lf 1062947375842476068) (lf 1106053)) (node (lf 8486322024707295297670) (lf 1117012567442522202) (lf 8560280153176907939914) (lf 8486322024707295297670)) (node (lf 127008023044231) (lf 927836086473424940) (lf 127008023044231) (lf 127008023044231)) (node (lf 13577380161132323242088) (lf 1044940129259290680) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 42333143932939) (lf 89619862028304) (lf 828753594928267302) (lf 42333143932939)) (node (lf 12953444497) (lf 774704900767711256) (lf 12953444497) (lf 12953444497)) (node (lf 1089990970752647314) (lf 1116991671688364084) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1121531562716496056) (lf 7231790286609372577804) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 46731190542357) (lf 819749701120606252) (lf 8560172053591711318066) (lf 46731190542357)) (node (lf 100617327796375) (lf 5637734424) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492372788973043788) (lf 119852807913544) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 17249050873) (lf 8560181039900245147660) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117288054694580748428) (lf 878307492936286266) (lf 1044946171204288572) (lf 8117288054694580748428)) (node (lf 68723839311925) (lf 85767544700956) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638257831) (lf 1062930883168428052) (lf 15638257831) (lf 15638257831)) (node (lf 3277107) (lf 1062930883168141332) (lf 3277107) (lf 3277107)))) (node (node (node (lf 106501) (lf 3228021) (lf 120952453562404) (lf 106501)) (node (lf 90067113590792198824411146) (lf 963849490866044944) (lf 1044956074325377116) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 9297969756748374245422) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1126035163082014898) (lf 891820484734795844) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 6346382602072256233604) (lf 107214061027352) (lf 972885282792177702) (lf 6346382602072256233604)) (node (lf 102816619602099) (lf 864785690750451736) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804250415315) (lf 1116992771199762486) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298289549712696230074) (lf 945832893064970252) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1677910035) (lf 1116987276527599660) (lf 909828284765143096) (lf 1677910035)) (node (lf 66524279136281) (lf 1135020364117164056) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777825) (lf 1135024762163740748) (lf 1777825) (lf 1777825)) (node (lf 3244301) (lf 8707854071681992327180) (lf 3244301) (lf 3244301))) (node (node (lf 1319055) (lf 105564055633984) (lf 129750157590588) (lf 1319055)) (node (lf 516143) (lf 963856089681149980) (lf 516143) (lf 516143)) (node (lf 15638249700) (lf 115455096930340) (lf 15638249700) (lf 15638249700)) (node (lf 3506497) (lf 972888580119150612) (lf 3506497) (lf 3506497)))) (node (node (node (lf 581639) (lf 3441021) (lf 1062958370958917668) (lf 581639)) (node (lf 24741897609229) (lf 774698306382430224) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551661581) (lf 9297978767246163886132) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986896951) (lf 945866978798223434) (lf 7986896951) (lf 7986896951))) (node (node (lf 11745222791) (lf 117660831105048) (lf 8707908129171172032550) (lf 11745222791)) (node (lf 33538661834773) (lf 1116988373152940056) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398278219) (lf 9298276008120105762874) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180253) (lf 7305676342096147333132) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6107144219) (lf 1116988376039227438) (lf 7748524324844804292664) (lf 6107144219)) (node (lf 1116998273120780468) (lf 774704902646890524) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1892515) (lf 860280996711710732) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 1062930883167944724) (lf 3375389) (lf 3375389))) (node (node (lf 12953329821) (lf 7516782627) (lf 8560235113882099269700) (lf 12953329821)) (node (lf 581699) (lf 810742496564248620) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 105014501015590) (lf 16846250187) (lf 16846250187)) (node (lf 3260747) (lf 8707908119275567382548) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1138699) (lf 107212047581200) (lf 1044956066809085988) (lf 1138699)) (node (lf 1433647) (lf 864770298124697616) (lf 1433647) (lf 1433647)) (node (lf 1687696) (lf 981883680853655604) (lf 1687696) (lf 1687696)) (node (lf 13872528070710259515496) (lf 127557845188703) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1543675923) (lf 837759151358033948) (lf 8707854088174666743850) (lf 1543675923)) (node (lf 12349513906) (lf 100063074762776) (lf 12349513906) (lf 12349513906)) (node (lf 1126020867820241098) (lf 963875879145603136) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2105591) (lf 909804095509331980) (lf 2105591) (lf 2105591))) (node (node (lf 33537050976269) (lf 837769597188259894) (lf 990893080876646456) (lf 33537050976269)) (node (lf 1126004372998078634) (lf 819740898920677404) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852564549) (lf 1044912086343999500) (lf 7852564549) (lf 7852564549)) (node (lf 3457321) (lf 8560090972305744085012) (lf 3457321) (lf 3457321))) (node (node (lf 88255274414894044026257412) (lf 963883583041880142) (lf 8117513257211776352326) (lf 88255274414894044026257412)) (node (lf 125357547602052) (lf 9150422824656682041388) (lf 125357547602052) (lf 125357547602052)) (node (lf 138554371817700) (lf 118760074985514) (lf 138554371817700) (lf 138554371817700)) (node (lf 3359063) (lf 891806189405683748) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 891813885987192868) (lf 1597573)) (node (lf 466983) (lf 1135043458626453624) (lf 1044946172009840714) (lf 466983)) (node (lf 1035945575395639430) (lf 1116987273641558060) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1657395039200723048) (lf 107764957872188) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 42333143932933) (lf 981874338628845584) (lf 8560118003799113007142) (lf 42333143932933)) (node (lf 105564794618000) (lf 85766739034136) (lf 105564794618000) (lf 105564794618000)) (node (lf 51132995624981) (lf 864791188845625398) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615707) (lf 8117234002149041668108) (lf 8389615707) (lf 8389615707))) (node (node (lf 83418980840614172431630340) (lf 107213927022636) (lf 8117477217419641045042) (lf 83418980840614172431630340)) (node (lf 9076653869361651826838) (lf 136347495497752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853149) (lf 119854284357704) (lf 14832853149) (lf 14832853149)) (node (lf 17249018049) (lf 8560199054298754662412) (lf 17249018049) (lf 17249018049))) (node (node (lf 990879889489035404) (lf 927843788759089210) (lf 990907372917112892) (lf 990879889489035404)) (node (lf 33538661785629) (lf 1116978477548503068) (lf 33538661785629) (lf 33538661785629)) (node (lf 16577781927) (lf 105015306240036) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 7748515297854340235284) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 891820483057057828) (lf 1409392645)) (node (lf 96218878664843) (lf 1134986279256260624) (lf 129756868542572) (lf 96218878664843)) (node (lf 1053962173398212802) (lf 95662612480046) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727329169461) (lf 118760409915460) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 774704907278172292) (lf 107214597963800) (lf 882796794214907942) (lf 774704907278172292)) (node (lf 102816619585683) (lf 94563637493784) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804250415255) (lf 864793390553235514) (lf 135804250415255) (lf 135804250415255)) (node (lf 70926889558077) (lf 1062926485121433612) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 3691175943) (lf 819750800632234030) (lf 1044936275599523896) (lf 3691175943)) (node (lf 3825639449) (lf 136347495596056) (lf 3825639449) (lf 3825639449)) (node (lf 876647) (lf 1135043453861691468) (lf 876647) (lf 876647)) (node (lf 3408145) (lf 1062926485658894348) (lf 3408145) (lf 3408145))) (node (node (lf 1564827) (lf 963877535526600768) (lf 8117459212916736180292) (lf 1564827)) (node (lf 1564847) (lf 1116978477548830748) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 120952655151140) (lf 1925227) (lf 1925227)) (node (lf 3227973) (lf 972892978165727252) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355835527) (lf 3359103) (lf 990902974870536228) (lf 13355835527)) (node (lf 59926403964941) (lf 7084360451406527102992) (lf 59926403964941) (lf 59926403964941)) (node (lf 12249124504285601103884) (lf 837768494254080052) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16712130791) (lf 1044946177043005514) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 13087146008) (lf 882798990016872490) (lf 1187857)) (node (lf 64324987412501) (lf 98960878764056) (lf 64324987412501) (lf 64324987412501)) (node (lf 104576584825608357357961242) (lf 963875879145504832) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754468946140) (lf 801717703512834060) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12550643867) (lf 864790095440904244) (lf 8117477220718175928376) (lf 12550643867)) (node (lf 136352328261812) (lf 9297933718055750565916) (lf 136352328261812) (lf 136352328261812)) (node (lf 1990851) (lf 105012756185100) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 7231871355800711905300) (lf 3490077) (lf 3490077))) (node (node (lf 1581217) (lf 138549404860488) (lf 1044953873959944260) (lf 1581217)) (node (lf 1630403) (lf 9150395803058917769260) (lf 1630403) (lf 1630403)) (node (lf 62129722712141) (lf 909832139229970470) (lf 62129722712141) (lf 62129722712141)) (node (lf 3490125) (lf 828753594659684388) (lf 3490125) (lf 3490125)))) (node (node (node (lf 5033517067) (lf 878296495001272336) (lf 127551134302244) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 79169938063376) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 47834460741651) (lf 98961684267060) (lf 47834460741651) (lf 47834460741651)) (node (lf 13872528070710259417144) (lf 14496464991) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570453523) (lf 107212853313564) (lf 828760191998033970) (lf 5570453523)) (node (lf 1499191) (lf 102259413696536) (lf 1499191) (lf 1499191)) (node (lf 1126020317460381850) (lf 1116998268758130752) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056431) (lf 1044912086343712780) (lf 2056431) (lf 2056431))) (node (node (lf 85835946946058649289785356) (lf 107214598111286) (lf 891820483057057852) (lf 85835946946058649289785356)) (node (lf 35738222026805) (lf 837755297430192156) (lf 35738222026805) (lf 35738222026805)) (node (lf 15638241477) (lf 105013292859412) (lf 15638241477) (lf 15638241477)) (node (lf 3326251) (lf 7305739396888977145876) (lf 3326251) (lf 3326251))) (node (node (lf 6912598055) (lf 117660831105108) (lf 8560280150977884684358) (lf 6912598055)) (node (lf 56630151028807) (lf 864785692092792876) (lf 56630151028807) (lf 56630151028807)) (node (lf 1135037413930598572) (lf 1062942977796333610) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3359067) (lf 1044928579017981988) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 990893079265738788) (lf 1597575)) (node (lf 7046897701) (lf 810727101253746704) (lf 1062968273408983122) (lf 7046897701)) (node (lf 7047028805) (lf 1135001672419541036) (lf 7047028805) (lf 7047028805)) (node (lf 7852679219) (lf 14496292924) (lf 7852679219) (lf 7852679219))) (node (node (lf 81000834017453136398098442) (lf 1116982327450206224) (lf 945847186716327974) (lf 81000834017453136398098442)) (node (lf 32439284441139) (lf 963856087935844376) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045637) (lf 9150449851752004452406) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980599019) (lf 747674506507878412) (lf 16980599019) (lf 16980599019))) (node (node (lf 99516339626117) (lf 927848737165393964) (lf 8117513246216660074546) (lf 99516339626117)) (node (lf 3825655861) (lf 117653516156952) (lf 3825655861) (lf 3825655861)) (node (lf 778331) (lf 1135043453861691464) (lf 778331) (lf 778331)) (node (lf 3195139) (lf 8117513225325939146764) (lf 3195139) (lf 3195139))) (node (node (lf 221207) (lf 981886984287633466) (lf 127557845188668) (lf 221207)) (node (lf 95507501207548606221221916) (lf 1116978477548535836) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 66527500755017) (lf 6375833636) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391803) (lf 8707745989688981749780) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 990899676335603748) (lf 4630683653)) (node (lf 129205167055019) (lf 702640711539064848) (lf 1062977063193772136) (lf 129205167055019)) (node (lf 51132458688581) (lf 95663149383726) (lf 51132458688581) (lf 51132458688581)) (node (lf 112434528969722038816768052) (lf 1062957271447494724) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5301739535) (lf 13086818328) (lf 8707773021182350671910) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 1116987273641295896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108004270019068102) (lf 102260219117626) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 68727329235005) (lf 747674507984289804) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159239) (lf 878307492130979886) (lf 7453367412465659838520) (lf 12282159239)) (node (lf 8120705081) (lf 1117012562409111576) (lf 8120705081) (lf 8120705081)) (node (lf 1892581) (lf 1135026961187029076) (lf 1892581) (lf 1892581)) (node (lf 3178773) (lf 81367887282196) (lf 3178773) (lf 3178773))) (node (node (lf 855771900466610318) (lf 1135014321366990912) (lf 7748542345840383574084) (lf 855771900466610318)) (node (lf 96718788228421268288241696) (lf 6862972516317008347180) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255266859) (lf 129755190755364) (lf 8255266859) (lf 8255266859)) (node (lf 3162439) (lf 945837293393559572) (lf 3162439) (lf 3162439)))) (node (node (node (lf 891803995751956615) (lf 3473791) (lf 118761349333028) (lf 891803995751956615)) (node (lf 59927477723149) (lf 9150395787665754980368) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893198023) (lf 864790089602433076) (lf 13893198023) (lf 13893198023)) (node (lf 16577880247) (lf 118761350226002) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956877) (lf 774708756574732316) (lf 93466273480746) (lf 9731956877)) (node (lf 31339638464533) (lf 98963563118616) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733439131) (lf 1135012667535720512) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056891) (lf 7231952416195958210572) (lf 1056891) (lf 1056891))) (node (node (lf 12550627467) (lf 927848737702264884) (lf 8560235107285029503032) (lf 12550627467)) (node (lf 67623924949035) (lf 6715425576528734748700) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876069) (lf 891789698409218060) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 8560036929110215540756) (lf 3490079) (lf 3490079))) (node (node (lf 352291) (lf 13086916684) (lf 8707854102468317904964) (lf 352291)) (node (lf 46734412161093) (lf 819749695013699628) (lf 46734412161093) (lf 46734412161093)) (node (lf 68727060930605) (lf 1044940128051331110) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490127) (lf 118758396182564) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13624254603) (lf 819744752043212816) (lf 7231889380094826070054) (lf 13624254603)) (node (lf 16040452267) (lf 1134986279256653840) (lf 16040452267) (lf 16040452267)) (node (lf 102158438020456222141603906) (lf 963869282075836468) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905775325369) (lf 1062977062656868447) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161191059) (lf 89620667564060) (lf 882803388063383602) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 105557948629016) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398294557) (lf 5637767240) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958079) (lf 7453367388276404027404) (lf 1958079) (lf 1958079))) (node (node (lf 86322065875085) (lf 981884785264377910) (lf 990899676335603772) (lf 86322065875085)) (node (lf 33539064504365) (lf 9297996768450533867548) (lf 33539064504365) (lf 33539064504365)) (node (lf 7047274567) (lf 882786897200971796) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 8560117993903508357140) (lf 3359023) (lf 3359023))) (node (node (lf 100617059360903) (lf 136352529055828) (lf 1044943972986585158) (lf 100617059360903)) (node (lf 47834057990151) (lf 94563100852268) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584210991) (lf 118760075051058) (lf 7584210991) (lf 7584210991)) (node (lf 3178845) (lf 97860561813540) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 118759201587236) (lf 90119)) (node (lf 1035927981531652258) (lf 1135024766928781398) (lf 1044953874362597450) (lf 1035927981531652258)) (node (lf 98531217821735768159698950) (lf 94565516771372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911023) (lf 909828286174543928) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624500363) (lf 89619861962768) (lf 7453286337776762372134) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 981863889644453904) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970954113218) (lf 9298122882434240004148) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1153058410315186392) (lf 6124985642184786214924) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14161436819) (lf 783720904101576748) (lf 97864319991858) (lf 14161436819)) (node (lf 135802102669491) (lf 1116998268757737496) (lf 135802102669491) (lf 135802102669491)) (node (lf 51132995575837) (lf 113255335444552) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658034801) (lf 8707745985290935238668) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506840682637) (lf 1135007172595253302) (lf 1044943972181000252) (lf 121506840682637)) (node (lf 68723570860061) (lf 9298023790048298139676) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040927463) (lf 118757188689940) (lf 16040927463) (lf 16040927463)) (node (lf 3522863) (lf 118757188403220) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597587) (lf 3506545) (lf 111055640952868) (lf 1597587)) (node (lf 32438747504683) (lf 79169937670160) (lf 8707908153360427843666) (lf 32438747504683)) (node (lf 43435877294091) (lf 810743595270570030) (lf 43435877294091) (lf 43435877294091)) (node (lf 16846315731) (lf 129755190755388) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321394720901) (lf 94568939094040) (lf 7305793449980110340134) (lf 86321394720901)) (node (lf 92487031319406406334308386) (lf 783720896249823256) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12618104422856248672278) (lf 100063074910262) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250203) (lf 882782497342259212) (lf 16846250203) (lf 16846250203))) (node (node (lf 810733704834072708) (lf 981891932693938220) (lf 990889782341763122) (lf 810733704834072708)) (node (lf 66524816023607) (lf 113255335444504) (lf 66524816023607) (lf 66524816023607)) (node (lf 2105565) (lf 136347495596108) (lf 2105565) (lf 2105565)) (node (lf 3318163) (lf 1062968268711362572) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614215221262) (lf 1135014320964337722) (lf 120954064437308) (lf 86441664369572614215221262)) (node (lf 532543) (lf 85769423847452) (lf 532543) (lf 532543)) (node (lf 8121032777) (lf 111063492804644) (lf 8121032777) (lf 8121032777)) (node (lf 3408193) (lf 8560181044298291658772) (lf 3408193) (lf 3408193)))) (node (node (node (lf 107762072780933) (lf 3375485) (lf 118760543928356) (lf 107762072780933)) (node (lf 8633913991695749628042) (lf 7084324422609508073488) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928551710733) (lf 819754093060210740) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147495) (lf 990900776048754758) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892722831) (lf 10939432984) (lf 118758396821542) (lf 13892722831)) (node (lf 31339638579237) (lf 95663149137944) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711885015) (lf 1135009369000935482) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672121417788) (lf 6789167508031340363788) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10330428900450345598996) (lf 107214061338670) (lf 8707746009480191049784) (lf 10330428900450345598996)) (node (lf 136902151184567) (lf 6641602571436743295004) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925351) (lf 105012755988492) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 118757188206612) (lf 3408153) (lf 3408153))) (node (node (lf 4362346521) (lf 13086916680) (lf 909834884653596740) (lf 4362346521)) (node (lf 1153027620231119008) (lf 810742495758942252) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906726059) (lf 860285396503117862) (lf 15906726059) (lf 15906726059)) (node (lf 3375433) (lf 8560280123490093989908) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4899151889) (lf 107215269134371) (lf 127557845188644) (lf 4899151889)) (node (lf 130303739125901) (lf 7084387473004291375120) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714383) (lf 98961147363380) (lf 16040714383) (lf 16040714383)) (node (lf 2039929) (lf 120960776134748) (lf 2039929) (lf 2039929))) (node (node (lf 1187981) (lf 878300893853155356) (lf 8707755008982864412714) (lf 1187981)) (node (lf 64325524299797) (lf 100060658843672) (lf 64325524299797) (lf 64325524299797)) (node (lf 120410684874907) (lf 927847081992372288) (lf 120410684874907) (lf 120410684874907)) (node (lf 974959) (lf 8560117989505461846028) (lf 974959) (lf 974959))) (node (node (lf 15944730714125) (lf 1135006073083625524) (lf 118759604781112) (lf 15944730714125)) (node (lf 138001260109979) (lf 810733702350274588) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852630117) (lf 118756651819020) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 7231925398996240449556) (lf 3309861) (lf 3309861))) (node (node (lf 3557138469) (lf 136352529055820) (lf 8117477228414757322822) (lf 3557138469)) (node (lf 97926681115943859833552900) (lf 837764093791649836) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 110016824868412175078228012) (lf 105014769451050) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3277139) (lf 828755793682972708) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 97864319909924) (lf 1138821)) (node (lf 3825524773) (lf 1135026965952036954) (lf 8707854105766852788298) (lf 3825524773)) (node (lf 1035945575865442498) (lf 94563637755948) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13577380161132323242088) (lf 1044936275599810616) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 24740957921293) (lf 107212048072720) (lf 7231952430489609371686) (lf 24740957921293)) (node (lf 12953428113) (lf 783712100156669976) (lf 12953428113) (lf 12953428113)) (node (lf 8929206034056095482002) (lf 1135006070466281524) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445854497302006923448) (lf 7453151215494289850380) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 46732801155093) (lf 837764099630121004) (lf 8707746006181656166450) (lf 46732801155093)) (node (lf 135801968418983) (lf 117653516124184) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839352759550854397980) (lf 7516880968) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2105597) (lf 8707754992490189996044) (lf 2105597) (lf 2105597))) (node (node (lf 990879889489084564) (lf 107214866546746) (lf 1062960569982206012) (lf 990879889489084564)) (node (lf 35738221912093) (lf 963856087936204828) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040911047) (lf 105014500835364) (lf 16040911047) (lf 16040911047)) (node (lf 3309875) (lf 81371645575188) (lf 3309875) (lf 3309875)))) (node (node (node (lf 172037) (lf 3277173) (lf 127550328635428) (lf 172037)) (node (lf 90068884478223274941366282) (lf 981863889643962384) (lf 120960775520348) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 837765193840148526) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727597867093) (lf 909834883244310596) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 702640716170477700) (lf 98966985670680) (lf 8117450189224807006246) (lf 702640716170477700)) (node (lf 100617462112403) (lf 94562832187416) (lf 100617462112403) (lf 100617462112403)) (node (lf 119311441748119) (lf 864793387868880954) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 118756651335692) (lf 2072701) (lf 2072701))) (node (node (lf 3691192343) (lf 1135001675037114412) (lf 945857082320977976) (lf 3691192343)) (node (lf 4362543157) (lf 117653516222488) (lf 4362543157) (lf 4362543157)) (node (lf 17248755873) (lf 1135026961187029068) (lf 17248755873) (lf 17248755873)) (node (lf 3293453) (lf 990868891620835340) (lf 3293453) (lf 3293453))) (node (node (lf 1564833) (lf 107215269232704) (lf 7453376426261984362564) (lf 1564833)) (node (lf 1581247) (lf 981870488190664732) (lf 1581247) (lf 1581247)) (node (lf 136355080093924) (lf 14497079332) (lf 136355080093924) (lf 136355080093924)) (node (lf 3522881) (lf 8117477200926966628372) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617368583) (lf 3473789) (lf 108859436351524) (lf 2617368583)) (node (lf 59926403964965) (lf 9297933711458680799248) (lf 59926403964965) (lf 59926403964965)) (node (lf 59929625468941) (lf 7084387492795500675124) (lf 59929625468941) (lf 59929625468941)) (node (lf 7986798647) (lf 118760813355082) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892706439) (lf 119857706909720) (lf 1044926380800540710) (lf 13892706439)) (node (lf 64325524299827) (lf 1135002771930857496) (lf 64325524299827) (lf 64325524299827)) (node (lf 67626206978123) (lf 105558217130048) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224653533) (lf 972870987395973132) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6107389979) (lf 1135002774548742190) (lf 8560181064089500958776) (lf 6107389979)) (node (lf 1116998273120780468) (lf 774704902915325980) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990891) (lf 860285394758287372) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 81371645378580) (lf 3391773) (lf 3391773))) (node (node (lf 1319069) (lf 7516782659) (lf 8707809066472044118084) (lf 1319069)) (node (lf 614467) (lf 7896017206044386557996) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 882810541465698342) (lf 16846250155) (lf 16846250155)) (node (lf 3293515) (lf 1044916485195890708) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2885787659) (lf 734172510832263184) (lf 1062970465587003428) (lf 2885787659)) (node (lf 25841409253391) (lf 864770298930003984) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 98963563282484) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950943288) (lf 129756869156972) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3422724115) (lf 878307490923020316) (lf 990885384295252010) (lf 3422724115)) (node (lf 101167217918100) (lf 1116992771199516696) (lf 101167217918100) (lf 101167217918100)) (node (lf 990912328639266970) (lf 105560633147456) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2105583) (lf 945832893065166860) (lf 2105583) (lf 2105583))) (node (node (lf 51129237020685) (lf 878304194132918326) (lf 8707908139066776682552) (lf 51129237020685)) (node (lf 1126004372998078618) (lf 819740899725983772) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852564517) (lf 1062954524816015372) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 801722105317441556) (lf 3162411) (lf 3162411))) (node (node (lf 1368103) (lf 981897981551394894) (lf 8560235114981610897478) (lf 1368103)) (node (lf 125357547602052) (lf 9297996777246626889772) (lf 125357547602052) (lf 125357547602052)) (node (lf 1135037413930598572) (lf 118758665084970) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3408215) (lf 945849385739436068) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138823) (lf 3260781) (lf 909828284765110308) (lf 1138823)) (node (lf 7046897703) (lf 702640708586242064) (lf 1062960570519355466) (lf 7046897703)) (node (lf 57729259987013) (lf 1135001672419475500) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657395039200706664) (lf 107758515421244) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 42334217805837) (lf 981891930814890000) (lf 8707691956389057855526) (lf 42334217805837)) (node (lf 12886327440) (lf 85767007469592) (lf 12886327440) (lf 12886327440)) (node (lf 64327135158341) (lf 864791189114060854) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615675) (lf 8559955859918876213260) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980840616371454885892) (lf 94568939356204) (lf 8560199075189475590194) (lf 83418980840616371454885892)) (node (lf 9076653868811560468630) (lf 138546787188760) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 1117012562409111624) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105537) (lf 8707773006888699510796) (lf 2105537) (lf 2105537))) (node (node (lf 270363) (lf 927848738104918074) (lf 1044950569250865212) (lf 270363)) (node (lf 68723570810925) (lf 1134992876326420508) (lf 68723570810925) (lf 68723570810925)) (node (lf 15503777959) (lf 105015708942372) (lf 15503777959) (lf 15503777959)) (node (lf 3473719) (lf 972885281584218132) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 909834881834975268) (lf 2483134469)) (node (lf 102815948431499) (lf 6641530507245635469328) (lf 8707908158857985982556) (lf 102815948431499)) (node (lf 981897982089117834) (lf 95663149350958) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 112434676557187077582389332) (lf 990899676537126980) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 774704907479523460) (lf 102265520603160) (lf 8560181054193896308774) (lf 774704907479523460)) (node (lf 133603213631667) (lf 963864884028997656) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164807) (lf 9150449853951027707962) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926889492573) (lf 76973598867468) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 5838921751) (lf 837765199141748782) (lf 1062950674377441336) (lf 5838921751)) (node (lf 8120639541) (lf 138546787287064) (lf 8120639541) (lf 8120639541)) (node (lf 942183) (lf 981897974504915022) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 747678904554389524) (lf 3457297) (lf 3457297))) (node (node (lf 1237135) (lf 981891934036115520) (lf 8560181070686570725444) (lf 1237135)) (node (lf 1581121) (lf 1134992876326748188) (lf 1581121) (lf 1581121)) (node (lf 7315742795) (lf 127556167467044) (lf 7315742795) (lf 7315742795)) (node (lf 3260741) (lf 8117513229723985657876) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 1044946171204288548) (lf 11208417415)) (node (lf 33538124849165) (lf 810727102596153360) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 9150422829054728552500) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 1044946171204460618) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973581) (lf 136350381572120) (lf 118758664798250) (lf 1140973581)) (node (lf 33538930286629) (lf 98961147199512) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825608357357895706) (lf 981890277923422272) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606910172) (lf 7231925394598193938444) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698127515) (lf 107214463893556) (lf 8707773031077955321912) (lf 14698127515)) (node (lf 1531963) (lf 783712101901647900) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 76972189777932) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 7453232284685629177876) (lf 3522845) (lf 3522845))) (node (node (lf 1335331) (lf 138551552344136) (lf 1062968272469459012) (lf 1335331)) (node (lf 1663171) (lf 9297969755648862617644) (lf 1663171) (lf 1663171)) (node (lf 68726792478797) (lf 945860936248999974) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359055) (lf 91263491948580) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9597722763) (lf 783715955024183312) (lf 129750157590564) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 79170474934288) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026200147) (lf 98963563315252) (lf 63228026200147) (lf 63228026200147)) (node (lf 13872528070710125199416) (lf 1044956066809110620) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10134659219) (lf 927848736091652124) (lf 7231952437086679138354) (lf 10134659219)) (node (lf 30239992635415) (lf 102259682131992) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 1135012667536048192) (lf 1810525) (lf 1810525)) (node (lf 2056383) (lf 1062926485121630220) (lf 2056383) (lf 2056383))) (node (node (lf 85837127537679366701088780) (lf 100066497495094) (lf 909834881834975292) (lf 85837127537679366701088780)) (node (lf 35738222026797) (lf 837755298235498524) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906676933) (lf 81370236092436) (lf 15906676933) (lf 15906676933)) (node (lf 3375405) (lf 7748461254658811691028) (lf 3375405) (lf 3375405))) (node (node (lf 30239724199943) (lf 119859854393428) (lf 8707854103567829532742) (lf 30239724199943)) (node (lf 43435608825863) (lf 864785693971841068) (lf 43435608825863) (lf 43435608825863)) (node (lf 138554371768492) (lf 860288695843356722) (lf 138554371768492) (lf 138554371768492)) (node (lf 3391835) (lf 1062942977795899428) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 1044936275599491108) (lf 1204363)) (node (lf 860197) (lf 819734300642705424) (lf 118761349611602) (lf 860197)) (node (lf 1477237857281687620) (lf 1116987273641852972) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7986896947) (lf 120959097602108) (lf 7986896947) (lf 7986896947))) (node (node (lf 81000834017453136196747268) (lf 1134996725959720976) (lf 118758396362790) (lf 81000834017453136196747268)) (node (lf 32439150206995) (lf 981870486713761816) (lf 32439150206995) (lf 32439150206995)) (node (lf 51132995510293) (lf 9298023804341949300790) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599003) (lf 765688905285795852) (lf 16980599003) (lf 16980599003))) (node (node (lf 810733704834072708) (lf 107213927120940) (lf 8560235103986494619698) (lf 810733704834072708)) (node (lf 31339772813337) (lf 119852807847960) (lf 31339772813337) (lf 31339772813337)) (node (lf 778327) (lf 113255335444556) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 8560235083095773691916) (lf 3219847) (lf 3219847))) (node (node (lf 221199) (lf 981891933633462330) (lf 129756868476988) (lf 221199)) (node (lf 95509714830349899919687724) (lf 927827290783072284) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 8121032807) (lf 107764957872164) (lf 8121032807) (lf 8121032807)) (node (lf 3440955) (lf 882786898610257940) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630814725) (lf 3473785) (lf 1044942872669356068) (lf 4630814725)) (node (lf 6862972516324592599178) (lf 702640712344371216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59928551710789) (lf 927837186387722286) (lf 59928551710789) (lf 59928551710789)) (node (lf 112434676543674628493180980) (lf 909835982755938374) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5301985295) (lf 10939367448) (lf 8560235097389424853030) (lf 5301985295)) (node (lf 8929061900174174208146) (lf 1135001672419213336) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 972895731106496662) (lf 102262098165818) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 68726792364093) (lf 7231871351402665394188) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642887) (lf 107214061240366) (lf 7748515317645549535288) (lf 14429642887)) (node (lf 66524816023577) (lf 1135026961187029016) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925349) (lf 138546787516500) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 882786895388770324) (lf 3277077) (lf 3277077))) (node (node (lf 2214830105) (lf 13086851144) (lf 972888583340376132) (lf 2214830105)) (node (lf 11806492703664705601568) (lf 783720897994670124) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7181262891) (lf 129749620613156) (lf 7181262891) (lf 7181262891)) (node (lf 3211591) (lf 990910675210174484) (lf 3211591) (lf 3211591)))) (node (node (node (lf 204807) (lf 3506559) (lf 990907372917112868) (lf 204807)) (node (lf 11068532865973856059428) (lf 9297969740255699828752) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16040714443) (lf 864790090139303988) (lf 16040714443) (lf 16040714443)) (node (lf 16577781975) (lf 118761349439570) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956877) (lf 878296495806578716) (lf 7305793452179133595690) (lf 9731956877)) (node (lf 64325255864357) (lf 1116991671687872536) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003542139083) (lf 105558754033728) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056887) (lf 7305739392490930634764) (lf 1056887) (lf 1056887))) (node (node (lf 14698111115) (lf 98961684193332) (lf 945857084602859576) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 6862999529118679597084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315726437) (lf 909832137485139980) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 747678909788897300) (lf 3522847) (lf 3522847))) (node (node (lf 417827) (lf 117660831105100) (lf 990899677946413124) (lf 417827)) (node (lf 55531042086981) (lf 819749695282135084) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129722466349) (lf 1044926379995160614) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539279) (lf 990883183660941348) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11476787339) (lf 837759150552727568) (lf 8560054953404329705510) (lf 11476787339)) (node (lf 11745419407) (lf 79170474967056) (lf 11745419407) (lf 11745419407)) (node (lf 102158438002440724053245970) (lf 981883680853753908) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303956185305) (lf 127556167565416) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12013723795) (lf 107212853608476) (lf 909824986230259762) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 105558217064472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605901) (lf 119852807848008) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153058960071049406) (lf 7748515293456293724172) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 121506572230805) (lf 981891933365026870) (lf 1044942872669356092) (lf 121506572230805)) (node (lf 33539064504349) (lf 864776895194464284) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047274535) (lf 891794096455729172) (lf 7047274535) (lf 7047274535)) (node (lf 3408175) (lf 8707691946493453205524) (lf 3408175) (lf 3408175))) (node (node (lf 127005875364007) (lf 138551552344148) (lf 8117513259410799607882) (lf 127005875364007)) (node (lf 98531217821735768226848834) (lf 927836086473392172) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449731119) (lf 1044940128856637490) (lf 7449731119) (lf 7449731119)) (node (lf 3244381) (lf 882803388063301668) (lf 3244381) (lf 3244381)))))) (node (node (node (node (node (lf 155659) (lf 3162467) (lf 990889780730806308) (lf 155659)) (node (lf 1035923583015338118) (lf 119857707090010) (lf 1062968272872112202) (lf 1035923583015338118)) (node (lf 127008023109831) (lf 1116987273641525292) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040714415) (lf 118760075100216) (lf 16040714415) (lf 16040714415))) (node (node (lf 7453250302387237781643) (lf 107212048007184) (lf 8560090982201348735014) (lf 7453250302387237781643)) (node (lf 12953444525) (lf 1134986279256752144) (lf 12953444525) (lf 12953444525)) (node (lf 981902380672499858) (lf 9150566944242804670516) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153058410315186360) (lf 6789068428839538032652) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1220629) (lf 810742501865848876) (lf 972885283597484082) (lf 1220629)) (node (lf 101717107859607) (lf 1135012667535654936) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718556701) (lf 113257214492744) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034753) (lf 882782500563746828) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506572181645) (lf 1135014320695902262) (lf 945866977925742652) (lf 121506572181645)) (node (lf 35738221977645) (lf 85767007830044) (lf 35738221977645) (lf 35738221977645)) (node (lf 16577798375) (lf 990873288258060308) (lf 16577798375) (lf 16577798375)) (node (lf 3162419) (lf 990873288056471572) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 115454224334884) (lf 7158066364012550996100)) (node (lf 32438747488267) (lf 927820693310210064) (lf 1044950570056351826) (lf 32438747488267)) (node (lf 58829979623499) (lf 810743596075876398) (lf 58829979623499) (lf 58829979623499)) (node (lf 16846315699) (lf 129749620613180) (lf 16846315699) (lf 16846315699))) (node (node (lf 95118293082253) (lf 107213926793240) (lf 7453367402570055188518) (lf 95118293082253)) (node (lf 92487031301390908245950482) (lf 810742494416699416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248573974) (lf 1116992771199664182) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846250171) (lf 891789696731217932) (lf 16846250171) (lf 16846250171))) (node (node (lf 98966516703364) (lf 94568939651116) (lf 1044932977870307378) (lf 98966516703364)) (node (lf 3825655833) (lf 963883575726948376) (lf 3825655833) (lf 3825655833)) (node (lf 1810593) (lf 138546787287116) (lf 1810593) (lf 1810593)) (node (lf 3326211) (lf 118756651991052) (lf 3326211) (lf 3326211))) (node (node (lf 1319067) (lf 105564055601216) (lf 1062977062656868412) (lf 1319067)) (node (lf 516155) (lf 1116978477548601372) (lf 516155) (lf 516155)) (node (lf 136355080093924) (lf 111057050353700) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440961) (lf 891794097865015316) (lf 3440961) (lf 3440961)))) (node (node (node (lf 188423) (lf 3391869) (lf 990900775847247908) (lf 188423)) (node (lf 1417261) (lf 774698305577123856) (lf 1417261) (lf 1417261)) (node (lf 59929625468997) (lf 819754093865517108) (lf 59929625468997) (lf 59929625468997)) (node (lf 8121147479) (lf 1044943978019749958) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 13086916632) (lf 8560280133385698639910) (lf 11745222795)) (node (lf 64325255864371) (lf 981880382318559256) (lf 64325255864371) (lf 64325255864371)) (node (lf 16644776150) (lf 9150566947541339553850) (lf 16644776150) (lf 16644776150)) (node (lf 114852565098911132447113276) (lf 765688906493804556) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269787) (lf 981880387217866798) (lf 882806689819557944) (lf 1269787)) (node (lf 136902151184565) (lf 6862963500321660567580) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990887) (lf 76972189581324) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 990873288056274964) (lf 3424537) (lf 3424537))) (node (node (lf 4362346513) (lf 117660831105096) (lf 972892981386952772) (lf 4362346513)) (node (lf 1597507) (lf 810742496027377708) (lf 1597507) (lf 1597507)) (node (lf 16040943819) (lf 801731999512805414) (lf 16040943819) (lf 16040943819)) (node (lf 3162443) (lf 8707854076080038838292) (lf 3162443) (lf 3162443)))) (node (node (node (lf 598033) (lf 13086818339) (lf 129756868476964) (lf 598033)) (node (lf 15906218125) (lf 837748700360425488) (lf 15906218125) (lf 15906218125)) (node (lf 1071970524325265550) (lf 927840484519903284) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 66528440393833) (lf 120960775348316) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1319057) (lf 819744752848519196) (lf 8707773023381373927466) (lf 1319057)) (node (lf 64324987297813) (lf 927841584031383576) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003407855771) (lf 7896134310629814681664) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138689183988937637950) (lf 8707691942095406694412) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 18143888187405) (lf 1135006070465912884) (lf 8560280143281303289912) (lf 18143888187405)) (node (lf 138001260044443) (lf 9150395794262824747036) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693637) (lf 990868890211549196) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 7305712375291212873748) (lf 3326245) (lf 3326245))) (node (node (lf 3557072901) (lf 138551552344140) (lf 8707773038774536716358) (lf 3557072901)) (node (lf 15302435010) (lf 837764094328520748) (lf 15302435010) (lf 15302435010)) (node (lf 139104127639725) (lf 93464864194602) (lf 139104127639725) (lf 139104127639725)) (node (lf 3293523) (lf 93462515236900) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 101159096746020) (lf 1204357)) (node (lf 319525) (lf 138549404860528) (lf 990902976481296458) (lf 319525)) (node (lf 963883583311200390) (lf 963864884029259820) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1657386792662171752) (lf 105015709433912) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 42333143965709) (lf 963859940119330832) (lf 972878685722312742) (lf 42333143965709)) (node (lf 12886327468) (lf 837755296490422296) (lf 12886327468) (lf 12886327468)) (node (lf 51132995625029) (lf 9298276004821570879540) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058409375531192) (lf 7748299120674179547148) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 46732801187861) (lf 878307491996762156) (lf 882803391284674610) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 119852807815192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492372788973043740) (lf 136347495596104) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249050817) (lf 972888579582279692) (lf 17249050817) (lf 17249050817))) (node (node (lf 990879889489084556) (lf 102265520750650) (lf 111058459639868) (lf 990879889489084556)) (node (lf 68723839311917) (lf 981870486714122268) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040911015) (lf 105014769303588) (lf 16040911015) (lf 16040911015)) (node (lf 3326259) (lf 7305793440084505690132) (lf 3326259) (lf 3326259)))) (node (node (node (lf 303109) (lf 3309941) (lf 129749620326436) (lf 303109)) (node (lf 90068884532266470469812234) (lf 79172353589264) (lf 1062977069904658536) (lf 90068884532266470469812234)) (node (lf 99740291233316286277107722) (lf 9297996778346138517550) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727597867061) (lf 945863680263340100) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 774698310208405636) (lf 107214463729688) (lf 8560172046994641551398) (lf 774698310208405636)) (node (lf 133602945179827) (lf 94563100622872) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804250415303) (lf 864793388137316410) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732084797) (lf 990868890009763852) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 5838675991) (lf 1135014320024813612) (lf 118759604322360) (lf 5838675991)) (node (lf 35737953542169) (lf 119852807913496) (lf 35737953542169) (lf 35737953542169)) (node (lf 140752254075040) (lf 136347495825484) (lf 140752254075040) (lf 140752254075040)) (node (lf 3326221) (lf 8707908114877520871436) (lf 3326221) (lf 3326221))) (node (node (lf 1269911) (lf 927848738507571264) (lf 7748524331441874059332) (lf 1269911)) (node (lf 1564859) (lf 9150566931048665137180) (lf 1564859) (lf 1564859)) (node (lf 16644907238) (lf 14496292900) (lf 16644907238) (lf 16644907238)) (node (lf 3547567) (lf 8707773011286746021908) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3506557) (lf 945866977925742628) (lf 4765048839)) (node (lf 33538124898317) (lf 783705504831881232) (lf 33538124898317) (lf 33538124898317)) (node (lf 12249124504285601153092) (lf 837768491569725492) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7986667575) (lf 118760812568650) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 119859854393368) (lf 828755793951522858) (lf 13892968591)) (node (lf 29140480991253) (lf 819754091852234776) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398212635) (lf 927847081589669952) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606910172) (lf 8560054939110678544396) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10537361555) (lf 819754099167117364) (lf 891813889074315320) (lf 10537361555)) (node (lf 136351858475188) (lf 774704905331245084) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925315) (lf 801717705861644300) (lf 1925315) (lf 1925315)) (node (lf 3440925) (lf 6789149498030877360148) (lf 3440925) (lf 3440925))) (node (node (lf 12953329809) (lf 13087146056) (lf 945863681672626244) (lf 12953329809)) (node (lf 680003) (lf 8043591158634331406380) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 882796792805621798) (lf 15772246187) (lf 15772246187)) (node (lf 3342667) (lf 765703198936973348) (lf 3342667) (lf 3342667)))) (node (node (node (lf 5033271307) (lf 878287698908119056) (lf 120954064437284) (lf 5033271307)) (node (lf 11142112669538808283150) (lf 9150449830861283524624) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 50033618231379) (lf 1116991671688036404) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710259515448) (lf 129756868477023) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570207763) (lf 89620667236380) (lf 8707908131370195288106) (lf 5570207763)) (node (lf 12148162708) (lf 1135007169977434136) (lf 12148162708) (lf 12148162708)) (node (lf 1126020867820241050) (lf 1116998268757901376) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2105535) (lf 118756651532300) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569877) (lf 864791194952532022) (lf 1044936276405190712) (lf 51131384569877)) (node (lf 1126004372998013082) (lf 9297978754052024352796) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6778560549) (lf 1062926485121916940) (lf 6778560549) (lf 6778560549)) (node (lf 3244331) (lf 828743699323617300) (lf 3244331) (lf 3244331))) (node (node (lf 3691372583) (lf 113262784806990) (lf 1044953874094161990) (lf 3691372583)) (node (lf 1630279) (lf 864785691287486508) (lf 1630279) (lf 1630279)) (node (lf 130307833233580) (lf 990885382885965866) (lf 130307833233580) (lf 130307833233580)) (node (lf 3424599) (lf 118758664650788) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 945857082320945188) (lf 1204359)) (node (lf 860199) (lf 774698303697911824) (lf 990910679370924114) (lf 860199)) (node (lf 4899528773) (lf 927836086876094508) (lf 4899528773) (lf 4899528773)) (node (lf 1990771) (lf 111057050353724) (lf 1990771) (lf 1990771))) (node (node (lf 80999653353768227677749252) (lf 89619862257680) (lf 828753598686363686) (lf 80999653353768227677749252)) (node (lf 12886311056) (lf 927827290380009496) (lf 12886311056) (lf 12886311056)) (node (lf 46734814781461) (lf 864791189650931766) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255135803) (lf 8707529812508821061644) (lf 8255135803) (lf 8255135803))) (node (node (lf 83418980840616371656237060) (lf 107213927055404) (lf 909824989048946738) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 113254932774936) (lf 1515577) (lf 1515577)) (node (lf 16980353181) (lf 136347495825480) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 909804098328018956) (lf 3162371) (lf 3162371))) (node (node (lf 270359) (lf 107214866645050) (lf 115456506216508) (lf 270359)) (node (lf 68723570810909) (lf 85767544733724) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870068535266164902) (lf 101161445556260) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522871) (lf 8117450179329202356244) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 945863679390810148) (lf 4630618117)) (node (lf 129205167038635) (lf 6862891436130552741904) (lf 1044956067614490716) (lf 129205167038635)) (node (lf 1053955576127045770) (lf 95665028399150) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 112434676557187077582389300) (lf 1044942878508122180) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1171471) (lf 105564055535640) (lf 7748542329347709157414) (lf 1171471)) (node (lf 6863008549520194945170) (lf 981879282806915096) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116164759) (lf 9298023806540972556346) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329366109) (lf 6272640659568023879692) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159251) (lf 878304193596047406) (lf 101162854875192) (lf 12282159251)) (node (lf 66524279119897) (lf 1117010363385823256) (lf 66524279119897) (lf 66524279119897)) (node (lf 942187) (lf 1135020364117213262) (lf 942187) (lf 942187)) (node (lf 3490065) (lf 801722100888141844) (lf 3490065) (lf 3490065))) (node (node (lf 1564823) (lf 107215269527616) (lf 8707755023276515573828) (lf 1564823)) (node (lf 35738222010401) (lf 9298275991627431346204) (lf 35738222010401) (lf 35738222010401)) (node (lf 7315742763) (lf 127550328922148) (lf 7315742763) (lf 7315742763)) (node (lf 3293509) (lf 8560235087493820203028) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355901063) (lf 3408255) (lf 1062960569982205988) (lf 13355901063)) (node (lf 59927477723173) (lf 810727102864588816) (lf 59927477723173) (lf 59927477723173)) (node (lf 12322920488879339945998) (lf 9297996781644673400884) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712130743) (lf 1062960575552520266) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731789) (lf 136352529055768) (lf 1044928579018129450) (lf 2214731789)) (node (lf 33538930286613) (lf 927840484519739416) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733439179) (lf 105560633049152) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105000063196) (lf 801717707270930444) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 12550627475) (lf 98966985867316) (lf 972892980581646392) (lf 12550627475)) (node (lf 33539064487979) (lf 783712102706954268) (lf 33539064487979) (lf 33539064487979)) (node (lf 1597603) (lf 882810539720867852) (lf 1597603) (lf 1597603)) (node (lf 3440927) (lf 7748380189865518874644) (lf 3440927) (lf 3440927))) (node (node (lf 303139) (lf 113262784528460) (lf 118760410087492) (lf 303139)) (node (lf 1728707) (lf 6863008545114027376684) (lf 1728707) (lf 1728707)) (node (lf 62129722662989) (lf 118760074952742) (lf 62129722662989) (lf 62129722662989)) (node (lf 3408207) (lf 882796790993436708) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10403029131) (lf 810737552788455440) (lf 6567806593440074252326) (lf 10403029131)) (node (lf 11745452199) (lf 79172353982480) (lf 11745452199) (lf 11745452199)) (node (lf 50033483997203) (lf 1116991671688069172) (lf 50033483997203) (lf 50033483997203)) (node (lf 136905775456473) (lf 1062970465587028060) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403094675) (lf 107212853379100) (lf 7305739413381651562546) (lf 10403094675)) (node (lf 65424633258023) (lf 102260219002904) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294605) (lf 9298276011418640646208) (lf 51133398294605) (lf 51133398294605)) (node (lf 2023663) (lf 76973599064076) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280084) (lf 107214598144054) (lf 945863679390810172) (lf 85837127663781805736280084)) (node (lf 35738222026781) (lf 837755300114546716) (lf 35738222026781) (lf 35738222026781)) (node (lf 129757943210180) (lf 860278798225293332) (lf 129757943210180) (lf 129757943210180)) (node (lf 3391789) (lf 972878684514353172) (lf 3391789) (lf 3391789))) (node (node (lf 56628540203047) (lf 10939662420) (lf 990900777458040902) (lf 56628540203047)) (node (lf 56630687899719) (lf 9150449846254446313516) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 105015306321970) (lf 1957999) (lf 1957999)) (node (lf 3490139) (lf 93466273333284) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335435) (lf 3441009) (lf 1062950674377408548) (lf 1335435)) (node (lf 860217) (lf 837748699420622864) (lf 8560280157574954451026) (lf 860217)) (node (lf 1663051) (lf 6715425586424339398702) (lf 1663051) (lf 1663051)) (node (lf 7718199347) (lf 120952655151164) (lf 7718199347) (lf 7718199347))) (node (node (lf 81000834017453136398098436) (lf 1135014318145765392) (lf 1044926379994873894) (lf 81000834017453136398098436)) (node (lf 63225878454323) (lf 85769423388696) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327672045589) (lf 100060658991158) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980598971) (lf 801717702841630732) (lf 16980598971) (lf 16980598971))) (node (node (lf 85771907383428) (lf 963864889196724268) (lf 1044953872751984690) (lf 85771907383428)) (node (lf 66524279136309) (lf 7516815384) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 117653516222540) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 945832895347048460) (lf 3252619) (lf 3252619))) (node (node (lf 188431) (lf 102265521045562) (lf 14496464956) (lf 188431)) (node (lf 95509714816837451367415836) (lf 927827292662120476) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 66528037642313) (lf 107758515421220) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277117) (lf 7453376399873705295892) (lf 3277117) (lf 3277117)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 1062957271447273508) (lf 10000375941)) (node (lf 8633913991695816810658) (lf 9297861653864642740240) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 42336231399437) (lf 95665028497454) (lf 42336231399437) (lf 42336231399437)) (node (lf 112434676557187076642734132) (lf 945864779774967878) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9731956875) (lf 13086851096) (lf 945847188998209574) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 95662343831576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108004270019068054) (lf 1135009369000837178) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 114852675792889672658419804) (lf 7453232280287582666764) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429905047) (lf 95668450983982) (lf 972885284000137272) (lf 14429905047)) (node (lf 8120639513) (lf 136347495825432) (lf 8120639513) (lf 8120639513)) (node (lf 1990885) (lf 14497079391) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 891794094777729044) (lf 3293461) (lf 3293461))) (node (node (lf 2214830097) (lf 113262784528456) (lf 8117477227315245695044) (lf 2214830097)) (node (lf 11806492703664705568800) (lf 6715425585324827770924) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040960235) (lf 12818743332) (lf 16040960235) (lf 16040960235)) (node (lf 3260743) (lf 1044953870738718740) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4899151879) (lf 3539327) (lf 1044950569250865188) (lf 4899151879)) (node (lf 11068532865973856010252) (lf 7084369458605781860368) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13893197967) (lf 864790092018352180) (lf 13893197967) (lf 13893197967)) (node (lf 16577781943) (lf 990907373118521426) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187983) (lf 783715955829489692) (lf 8560172049193664806954) (lf 1187983)) (node (lf 64325255864341) (lf 1135006070465789976) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733373595) (lf 105560633081920) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 7453313345080875483148) (lf 1056879) (lf 1056879))) (node (node (lf 14698373275) (lf 963877534721294388) (lf 990910677626093624) (lf 14698373275)) (node (lf 94905178124558541550600218) (lf 7084360458003596869660) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852597349) (lf 909804096918732812) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 6789167512429386874900) (lf 3178789) (lf 3178789))) (node (node (lf 1368227) (lf 119859854393420) (lf 8707908145663846449220) (lf 1368227)) (node (lf 46734412128261) (lf 9150404810258172526636) (lf 46734412128261) (lf 46734412128261)) (node (lf 68726792233005) (lf 1062954526560845862) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162451) (lf 1044926379994693668) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13624270987) (lf 864780748316999696) (lf 8707628905994274553894) (lf 13624270987)) (node (lf 16040452263) (lf 981863889644388368) (lf 16040452263) (lf 16040452263)) (node (lf 102158438020455122562727954) (lf 98963563380788) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303956185273) (lf 127551134302303) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161207443) (lf 1116999920441557020) (lf 118759201669170) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 927847081589604376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398229021) (lf 7516815432) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067577) (lf 972885281047347212) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230797) (lf 100066497790006) (lf 1062957271447273532) (lf 121506572230797)) (node (lf 68723570860085) (lf 864776895999770652) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449927719) (lf 909808494965243924) (lf 7449927719) (lf 7449927719)) (node (lf 3440943) (lf 828743703081713684) (lf 3440943) (lf 3440943))) (node (node (lf 127005338427527) (lf 981902377450422358) (lf 8560235117180634153034) (lf 127005338427527)) (node (lf 98530627489893313900199942) (lf 94563637723180) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943823) (lf 101161445589048) (lf 16040943823) (lf 16040943823)) (node (lf 3277149) (lf 891810587452260388) (lf 3277149) (lf 3277149)))))))
set_option maxRecDepth 524288 in
private def p31988 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x126424a8f52a66b07041bb814902ed4cce250849923954cc60ae80bf03754cbe2b885ac8eab1ebc3aa532d829a1a5c23784d2a6571a7c1b55317a62e40dc79e8493207520e641d8838a64f0cfc194833b15c14c760538190a17f10f42258f1699373f248ee849724451226314848897d7326c9934b5197d62e0c5bc837516a13d767ae90bf092e42ca8cbcf8d232e125c8c04489820a122253ccb1300c629e25f5d31d17ee0ddc5f55285807e098494253298a92006c104436d875e0db23b9c7a10ee5326e19c832719354c9e576832116094c9607d848aa647056c1b753218b26163c37e531f84620daa153c1dd054d4c761c0838d19694c6e1eb80fb09114c6634f836ca62f4c5c7a1848f1e8d4c5e24e849720b90f1638783c4a62b0f5c244531395c60c8457d526f83be162c102477ba4de1dea1b7c3af06dd4c461d7869f06dd4c3e0a9818ea61b173c04282428457076c036822aa61318143008558a3df076c036822ea36329cc5c3808d17f53c4678891d3083246c2788c41b082e47ba780cf1126123c0421e8f2aa6133c44984843b1e094c2e20d856107c54c262208f119e2a3c442238efa863f0c7c984930b18860cf4624530b86460cac6305309863e2b74567832515a14c1e37886e90d194c16221843f23b54c0e01b92fea603076c039822ea5ff159c1f247b790061eda946c0ef00720b9c24c9293251a044a39fc8030e7d1d063d08740a5fb15142a386aaa5f714f429f86aaa4af165492b52f9821e05da97bc5710b164b2297ac6f50de61bc40fe8315036a0a120ffc6f50de607fc14252f3875a1c540e983c4a5e31c0434985d909fa1b14977c61125db211c424881ca5d71c0c1dd46d9814e028c36c8051004d1c962b2802f0e494ba62b286b90bc94b9e2b485b703b601b4957822d25cb1db43af52e3a5921c2c37e52e18cf219fc37e52df80e608b23c3c8430f0d4b7696e821904263f5a96ed08d041e404296dd2db0ada15a48f152dba07e159482052d9820a123217ec3a905f94b5e01883e0840f077c02c827f040d4b561809256a5a701ec21a52d182aa054421a52cf8bea009c0a781baa59b21543bd474d90921d328b1c64922c54b2e93787d4a5931a6c34c8558816b171c30440b18162003405a52c783be081a962c07b086d495e0ef9256a5870eb41e252c1833a036295fc69d0a2a1b5295ec14b09a94ae62fd8612a54317ec0f78274a53b01ec21c51658b8617ba8b1c3a903de17ec13a819f05fd457e01f9273004d455e34b814d06b945461d786a90df90fae02183ea832718a408282ba832306440d38192992b0b4c25080ed0229204e19c832719291c7e2ad92b922c240642b8916322ca15cc89f803d0e3e44bc392c1d70e430b8c12b81ea8e3f44bc3b287250f6e1d8c390882d0ec21c7c40992b922c215cc89f83c9203200f48b2857122c6156c35c825722ae0f942f2929d0b6a45428abd2b922c245942b9913f0ae2458c80c855b0a8214f421e92a1088e45448af929d08724a9426b861922ad1a3e07280ae8d171a3c375868aa5774a9c3b0529d8942126c24a8f7722be455c07d929ca573087480c52b78d6e11342f252b58e321ec294ec5410a7e125494e52b38a8214ec20852b18d6e127c31e52af83ae00d412c81eaa55b075c171824903d54aae1f085e525531ecc953c83310254a9617192a38d7218f2950c43d0896454403d8ee0a53f198409f8310a53b455c26b848a8f8f1f1c42187b0a5371f1c421875ea533061c08f52978ad600ec25083e4a52b12640778114a52715b417381eaa523198409f84bea51f0454946c7630e7b206439e528b8f8e210c39452898e92201441f5287875204b432482ff0ce61e4442a8834824f1a742774121824e003c090528580f202aa941c5a7250319dc33e86fca4f30f5493c527f8b160c1c02a8208a4fb49cc08e527b8b6a11042f252798b9e021421b52778d4e0daa93ac07904ee0902939c0f701ea06ea920c60708cd3fc61288ff08db305ec0c080a3037603d492046d78dae1ba436c524183be02b4013817b030249023e0c8030f8149c6373861310a649be42a881a8f77210c3e347198e321eea936c0f902451db6421876ca4d7094481143ed8aea0fb23f2c7210fc949a62bd8400a4cf03ec08f47bd803a047a3c5c7210f151c7638e87bc87d30f441f452658bca1f1c4218810a4c71c04309526187a20faa3e6c7250f99497e75285731d611dbe419876ea4bb03ec092473590461cd22fac139027a009a2f8c5f50a7a17c292dc13b026e009a92cc15509dd495e02c82088347068c0ce869506be1b143cc885510890ef61d283bca4ab01f413c8244a4a70ba407c82ba863f494c92a8337063e2b8292ad25319360c74582525386620c641978aeca4a30dec658524f835206bc0c7513ba276450421f9152a277110c224913aa49b05440aa8438a2ab49348aa844b22754936222843f2289492e2259174830705f40c181baa49306ac0d8818ea48b126c247915c9de33bc477a844923453bc622584471de143ce7fc924521e53b4e7698ea305a23bda922d24520620b148824ff99ff20b6416182d52019491e23789dca48b0b1c16e8ffaa1e743cc7fcd245059a0b8c7fc5245a0420b2487c50f3a01e43cc1689136a4870144920c055037548fe01f8124a47b00b4015802f1d05) (ReplayFast.packedGroup 6 0x84c1df4add989231840e28adc9893296c63b846918f231bc0e88c8b075a0a2c06f828d18522f4c1d580bd0b461774307882510361f6c9669389274a4a849d08c83190e3124112813f18aa057c0dd40a5814a4b3a9dcc5fb25421dec30853b7829e054401353b582aa063a39ac7350eb14ece3fa87d6a763206c30853af82a64c429d6c24f234d4eae37586f10da9205e3978816991f31546478517261d4ea607d8122a74f196437e53a588424e8e2fe84568c47188c37e53a18bfa09ca9cfc1cb261d4da634e85110da9296e9b48a5aa73b0e6477a539b817217ec39c536187224d829ccc6f705094e5e0a4869506bd4e562e2823ea7271c0c9c8c3bd271f1b149c6c82d0f494e2e3f784a6a71311a4637932d18f14e1e02083e8a6e71c249b95377833a4dda9c2c7670f714e0e34b842109a94e0692d8312a6ff02f422c537d8d5213ca9bdc135094d4d262fc9348a6f300fc0565377877a4d2c06c53758bf64dce9a89371a64e18429b7c5d90e0214240a5869308421b149ab84d4a6db1b143aac75510a14dae0a6869706bd1d460bc875101b14da60338c6ea6cf053426a53658b164b1a9b1c57507cd4d8638183bca6bf0554278535d8bf2115a9adc59508254d660a585010d2613529abc7a1109d4d562b4935384b24abc95d85e48dbf057c35484f08c2b042c0bb460f8c2a1b7c307535183824d3e38483bca69b1b143718610a6971cdc3d553498176115a9a1c8210c254cb62fc83f108b14c9e3d68826a63f02542ee825ea6171d343a253058e921eaa981c469191631e497fc5a325ef17e430952eb8bfa09d23a8c7350ea14b9e3f287b4a5bf1a4c26952d78e461d6a960c589265d4af69608178a56f0694407473981b2184439c882690671a4c41952b1820a18a415e46d9807e1b62955c3c92555458e1949162a50f0cac94352ad8aca4ac2952c56d25494a4e2b292b6a51b0ebc9a152758a364cb2934c44526093256225930297d700c4985485f87664c7a42ed32717d5216e0ef92f690b30e94975485583ae4a32424c3c925fd211e12c92e690870f2496b483b8b7a4b7a419c51b2579208e1e59268900b00e494948038ada4ab23fbc03b19291ebe0f09274877f0e941df4273875609ca117c1db045d08b60ed822c88630f3421843fd87960ff2201c3cb08050bfe1d482fe84eb0eac13a426f875609ba216c3cd08590bee1d482fa85f30ea417c4271875609c20f5c1d703d50aa60ee82a8854b077415243bb874a0eea1dcc3a507710f861e483e087cb0f241f2447d879e11f21ffc3cb07fd10061e58400880b0f2c202447b879e11ea26ac51b09a9115e28f84568eaf1ebc3ab47ad8f5e1eb23cbc7af0f2d1e163d787848ef31ebc3bc47398f5e1ce20d2c80503491d4e40287528fa720143e947db900a1f6a3d0c8050fed1cde40287368e9320143a440098f4200223b3c7a10ecd1cbe3d0872e8f1f1e843c7472390061c8a396c8030e591f9e40187e69043208c410478190461e023b5c8230ed51fbe41d87ee905b212442347f590921fd23e8c8490fa11e6e424879a8eef21243bb480b90aa202a3f9c8550fe51fae42a87ea8fab21543ea479990aa1e623c8c8550f21206640c882c8fff20643ff479f90321e7a3fec8330ff91f2641987c88e5720cc39548079086201a38bc8430e2d1f7e42187de8dcf216c373485790be1b9a429c8570dcd203e42e86e6901b2164373480b90a61b9a29cc80b0a7120264048538900f201c29c475d901e14e23adc80d0a7106963ad81a48eb31d640d247578eba0692393c7570349002639380088e471c8c004471b8e36002238bc71700111c860eb85650e410d761d3835c86bf0e9c1af44d38a36134a252c51d0949129e28e84a688b3147c22c442b879a10aa217c3cd085d10a61e6842888ff0f3c23f533f83c24cfa1f6c3d107d94cae1d7932a878b0eb41e25319875e4c62992c3d726494b562ca92d4a60316f498041ff819607fa968c3d525a14b4e1ea92d2a5b318a496c529d87aa4a7294bc3c9252d4abe2b492aea2af0e9c8ab52c587aa4b121f5c3d107d54d1e0209260a4ef0ebc93b532980860fa2142c3b3050908f60f0823c84830784120423f83c208fa1f3c3d107cd10d61ea843488670f54219525383c6494a187c3b1061d0c4e1d88312862b0ec418a448587ae12121b8c3af06e10dae1d7836a86d30ebc1b4420983be0822102c1df0409082e0ef820a84870784121525583c2495215bc1e3056d0aee0f182ba891b0f5c246448787ae121a101c1df0405104e1e9841286230ec418842bf83c60afa15cc1e305710af60f182bc848b0784122441187a61042206c3d30819103e1e9840e886f0f5421b443987aa10e2245c3d7091549361ea924ca61b078498645578aae4ca20c9c1e303254a7e1d8929ea4ff077c93f474790761d1a862d01109424082103c595040d3d5e7ab90c4a68b00ec1f147f1900a1fc23c9c83b0f254d0e1188368a683054c0c44f5d8f6e20ba7a9cf531eb94cfe13c807d04811da69668768a67b1cfc417533b8b26162c343533983c61a7c34c82be818f032c063802687c70f241f153378a92006c9635313a626126424a8f94a6273ecc25091c69eb33d6419c9312a1531a7428a86d29eb32bec1938c9289130f5c2444f57a15612847ac4f539ea63d5c25090a89ea7)) (q (ReplayFast.packedGroup 6 0x11aa6eac61f100d374e1d883b324c2002c1014dcd87620ecc2ca8059041537267038e710cd239a26c6c3b1076649ba6bbc5c32539307e2b481eb257649ea42ac8551aee307c9948dcc9a9300540564c1f9b92376460f84470892377c6a483b3075a099c0728292983f37246ec8c1f0936378260fcd8d007a15bc60f82c107ca1ee43b3943e9ba32f4c0bb4dcb8af60ff242ac8551bc2128424c8dd71b9a37546e9875f0e3250f46ed8dcb0a7e0fa40078dd126294a1e26b929c9b9721546f084a12881371603985bd085d370e037809c90ab370c6e987631032307c1608d8d00721d9439f8115250e378442a8c1f0582371431e83911b95510e1bb8391198951061f38dcc9ba7374c6c681d7100a3782a1fcdd303d50fb61d783b30b8a0fb4006824490ab21546ed821d1b19374e6e98dca90ab0ecc1d688552827091c147485590aa4a1e6c6856f1b9a156c1f34dc98a42375a42ac8551bc1371630d8dc91b89370e07780ed1baa50e46e248559b1a307c1608dc3007207ac3b18819282621546e2861b250e50f62508dcd287715cc1f35287983e0b041d883ad0c763246332835090ab363460f82c11b8600e40f5876310321d9439f8599075e0ec41d68dc92872372c6ea92950932215431e863b0d660e149438c90a8730ebc1d89433820a18a415f542d8b8617aaa09cc1f1b86041c1784dc9875e0ec430b8619057e04146ea4dc39aee363460f82c1075e0ec46e58dd31b86371417480f91b92378415f856d0c2e50b4a19941303d61d8c40c9439287618eaa09cd8d005200f4a098dcca8670ebc1d880f9057e18a46ea94331bc150ee1d883ad0c5a325c1958b00a8730ebc1d880f9057e18a46ea86171b1a307c6f0856d058218f4a19c495282e3732a16cdc31b8a307c174942c8bc34a9c2f054298e5602626e1cdcb1ba6370aa09c57124c1374e6c6824704ae0924a194dc39b1a00bc6e58c1f058250a4a09826104ce370c6ef83570ad216dc0f5875f0ec61db43c3879f260208bc1cd839d1ba6001c0b186ad0d7a0aa46ec861f1baa135c28c54299a9250a41d783ad15e201a465654299b1a00bc6e583571b8650dc06994291bbe50ae1319430a853363460f82c10ad24abca1487650ec21cb4953942b013e0e142f2542b889637342b9942aa86f0ecc1d6829490af206c30947858bf609c43c28856a86b19249f287050f2d504e1d783ad17c2504ca10c3af076650825efcbf706462f7aa19cddf1b8650c61d783b3272950be192832302264cf431d542d9b9637246f086f50dde0ec41d68ddf0da21ae464ecc9d064e2c1aa15c44b07d63732a14c3af076616cc2da8245010a374aa13c3570b6e47ba395c72b0ec150960c3923ea84706240b58b5f16ba0de45b4542180f208f2a0fc6650699374625184a91ba2507620c857b0096100aa08c4a92635503e2c48412a81b187c079847c983f0ebc1d883ad28223634a0e8dc503264eeca068dd51aee310c60f8de1048e215419c940ea83b3634a0883b1075a37841688c43282a372419c8acea83707ac31d941990321d8a60fc3b10766504460f83af188236345df82251b8608fc11e85c500f2377c12c8d48a8270d5c6e1434ba8260d2aa08c3b1075a0d24a0854178ae60faaa08d411075a3724190832715a150561d883ad0691504e37783b10df20eb41a48686a82350346e28d8d0592372aa07c3491b9150361d783b1277635dc6f082e71b19502e2fd8610a8130e9c34a880a989f502462c8379189d50261bf838b1959501e5b08c71070a313a241c5470822120c26146238c4e188aa02c6950d89500e323866aa803167c30753a3817a4e8a9ffc44b1f294ff60af86a909dd4fee3888688a7f302fc0608026a7ef1c449f7534ba6960efa9fac14927e71a541ae53f18cbe0c529f7c1cd0a5d4fb6327813505fd4e5e1cc8225272d1296097864709491e763c9879ca7d71d9c3ae4c8b870a322a9f4d25b004e0ab4188515f80f207848af53e78dc6182a9f2c32b025a192417f53e382de05c474852f78b424bda906c13f0985040e7809269237e112c90640ff820603fc0dd5207a40e3c9421f91d4a7c32af42ec8ab8a7bf17745a053dd831e4c3c0a88242a7b707141c58703065e0eea9ecc3af02a606ea9ebc15306dd4f5616093bb21e54f4e0218122a7a30d7c3cd87a4a79f01e49e6c5c504814f2e34b9366a793054c98c53b18a2e07349874add837e1c040478adc8b63202c9d845af8b5e14ec2d852bd837e1cdc3a992bca78f08c41b747358e6a03629e2c0cf08d54f0e0cd835ea78304240de8176a77f1a4c36253bd8de2196c330931b09dd4eee07c82b6a71704fc26047978f2e215a9c4c3d707aa13b29b6c15303194c2e319810f1f9105ce9858172a6071c040df85db011a1ce23eed38b0fb11d5e3ab87dc991f0af418847558eaa05e2645c1490d2a4db40bc4c878e8e1c9a641c72f0f7131e637a86d498ef01041f642378d4e08dc1b74c6fa33e3e14250917898c316442094c5582aa144c0c74c499042183a0bac10b02e930a61de817917a71d4c3d54b67a70a0f8a56ec5d92735296e56e8a5b01ca322c6248c610e1211a463c85f918ee07446148bd30bba184441387ad269e0e341c78375191e2d9a614cc8b189231843848a5b08d231e42fc8c6f051230a405e93031036209c96687ad04ea) (ReplayFast.packedGroup 6 0x33ea71bc2e703ae186407783cf0e2e002441487e91c8d0fde7e583f705ca40b21fbcfcb0c3203bc1fb847d0fbe20a4956920c87ef3f2c30c80ef079e128c20990490096499467d89d907ee38dc23f84c90872415403785b525ad38de3ef88291c6e18ea932c44d241b14848354fcb8c3203bc0eb825905ce20143af87630fbe2064723c47d0c76128c71bc665098d38a67e58fcd1e923a5471b8e291f7d38de1718f889c5318649578763103218f435b8e1d8a423f12709c44b07c1380637886eb0da137de330920c9bcb14f429d845b082236c600a84369b5300f40f54da180de16d422292650859364e11a815b06d1355e07982c90552355c0f54d8fa5ce0f926bcc2a90fee0e1431e4d73803a02ba6abc7870ebd352e161820d04223804a2f8e369a8b10f46b64d41838230a2662c0e50161308e079861f08fd1e263b786170f1237dc7098d791aa600f42b782cf19621d943db8cc51c4a308c42484471c3a148470c4c23984635e2662c03d0ade37dc6bc82cf19621d7c1e48e471bca0bbc1518c23894238a2151c2c303b20ebc1d883b3188e314461382a328ad1e263b78617035a06cc6fe8d571a9a35040c4803d0ade0b2466281eb0ebe1d943b3873f05de1e225adc43d0b6a17920fac2c303b20ebc1d981f48f1303b41e48b5b1a8a1e241ab8c231a951e2616183af0f11308e16181d9075e0ecc1d682a306ee308c0fac1f703ea1d7438b85b300d609126a2c7f71ae13316123824904ae352ca188d6c800f001c1544cb1a8b607aa620c379178530863d688408edf185c6cc8d930ede0b346df476f875e366430b8d931b3a35143b794371b1e0d5c1d88c4105861e261d981ef18411dbe6cc8d930582513c6b98dbf0ad6186c6d4876f1b1e5104a108e47289236941238dbb0b6610f435c92e90c7a206440a476f9b7e36a42b5803f0582366437a83af0dde0d5c3b780e90f12047c0c386d319891e261d783ad0d7636c40c38b75072232c23b7c3570c360aa43c687890f0e1f9c3b788291b4136a601f8495093636a46d880fb2531368631e86ad0d721aec6dd8db1030e36849808da51aee132426b847f1b51513e08382ee9bc30aa43c7875c97af1eb41df4bbb97ae07bc5dd4da1875e0eb46d08b7b071e2dc26d0c3af075a0e341cc8cb680e30e445f6404d83b201c4026800896b70ebc1d883ad1882310c1bb8b5a90870c5c1754617a89e185c6df482b84ce02ba31ac3851961185ea27943928ce351430b82c11b3a18d49448d73075e0ec415f800f01d2007400b8da9092a186441588430c7520ae01d84950c320f24414882f10321f7c39f847d022a128c0b180b3105651541338dba90570b0c0ec85b30a8a14e420985831b4118d631a8dbb0a9a14fc13385ee8c6b1534a248d8f0a7e151ca1c8da9092a186416083c9058607642db882b0006366435c863d0c6a20a43db880707ca160c21e8da11b4a039422d846a90571534a248d8f0b6e14fc2a394391b52125430c82c11b321ae4128863d0c6a20ac3f392a708fe378497454558c32515230bd439075e0ec415b93bb0572003c074801d0c2d18d61e482c303b220bc3ad86350afa19942d38db4a8ab125c3f387b708fe4a5c6f0c4c9087a4a746d246179b7e36a46ce8d73092e00ec30b8d9905ca51a46f094551b7551a637a86ef0d5a1b4431e8267105e02cc39f816325293786250803b075e0eb417286b92546315c631882f06ee3782a33d44f28ce15ac6ce5467a89e36fa705c20d1c15519600a80aea8c7151c29f85aca8c3003c00e80ac8bc70f9495485e2a8bf0ec41d6945d8d060d42a2dc24728b30ecc1d6828ea547126430c92a2a8af07dc1148806a8ab14fc2a69452a8930ebc1d99448a8a7099c2f9544f841e0b0a39cc5d90e7150de1309420a577003c00e929381ca02b2723c3af07661714a244dfd81ca50da6f8c5b72525374e95d85e2983f352ca208d5c9087199442148558d7a307a161c8551b1a0b0a6e6c54d04891f063e0875a8af30cac19e8bd8880715142f942c39ba60b0c20185630ac23672201ce370ade36d2161cdd310aa0b0c201944f1b9a391c71b8417009600f41d883b3075a080c102944d002a15142bc8dfd051e0ebc1d982451be2091c0f58e230ebe0d5c3b68719260210047298455086d513e42a8dd3043a100aa25c5450bd54a261d783b11beb03e415f4dd5a5120512201c4031b3932ae35d863c97d70c84655484387620eb442e83511b29100e6e68da11b6a0ec41d98203040a51340058015002e15142a38d93075e0ecc1228d8f03ba012c20a857b0792210c3d887190802100c22a84a3086e4c546d28da90b7a3752421c3c917d6210c6df849b092a12846d88da91ae6122c08f84d7030e369421f8d448697135c24242c38582512c6fa8d9305860d2c6ca4e0f8e2e1ca404b42c3858636626fac2c11bea513c1628e0ea8a3002c00b81229c1f0d2c707544fa89608746fe4df58582512c16882dd1bea0d2e1d883ad069551361d783b10766080c00b82bf0a8e0812a25c3af07620ecc15c82b70a8e005c105544980f20912a23c06d013151160728294a8830ebc1d9943f8b9e0214122543d8fe2203a6e9c85507620ecc6e9853b040949ee00583e89bc31cfc08a4ddf8b7a10b26edc545086d374e6e988549bb31f943df471b8e3a1c6a6ebc45501a6))) (q (q (ReplayFast.packedGroup 6 0xeac95054858ade5212a43c38d26a14fd61c293f4a6c307049b04c55839a315264ac3c9192920ee0ed883a900b075c40247af84c21eba9e7c265279d521601e83e09c6f126471b548389ae10e29c5c661271552062c285870df913262c584c8a8ff192417e547d84621f82a3dc01d001e038c0c280aca8f315242a085a6a8ef015c2074483802e04e424154758b7e15c42ac54738b1a1042a38c6fb0dee04f4260946f80a606ea888c1c9018206ea7d3c49b09423f127b3cf6705a20b3c7d34f679ece0b9c8884f6ba8de449c1738f6aa8df0b441678fcca16b106c20b90b4a8db0ba40c64e0b85860844705546b8c460af2a34c0c50375519e0e28144a8bf077c1e985952591232e46488cb0ab1516e0e081c7038a2852a2bd457088e10f48c45457a2f611048ba5455954204345d3544f88de13ec7da45ff8bfe1562a24c5db0e021842a1bc1d30e2a14ba9d0c08309be10e27a5c03d1e954e4603c8242a71b1bb437986cea6ef1c2c342535b83964b0a71bc03905ce38da9a1c61b054d4cf63f58834a5b30c0415d9299802e3a7a936c2e924d94a56174928f81f2499601f81228ccf123c21d8666a4bf0c0415c5211811209a2641c3e519060272878c7bb02851d5e2e2824288f31d5c22b43fb88f20fec38b505981f20af2828c4cb184536a62b78da8a08f20e44064e378c3238dc94a44038a76100a80ac57507d5402e21f83e49e970f949c28da89be3094c6f84f41a71a1b02744c44907c938de99e863c9c3b02f49d04dd798520efa6dcc709077130a69a187a895e34e3436149d9801614ec93049c186020d22417c0fb090d208e1eb92d89013170c21947e78e1a145c9f747e38a12023c0df870107224ddc61447e18d52057c1b747cd87220e1457847c98e061a4c9c845e38b6a159c2f1478f80b24d6a3c6c0ff26291dc612c88048eb71624208459d84aa167239fc2e304aa07aa391c00907cd1c76172816b252919a634e84ea8ccf132c69045d58b8a17ba2cec2e102d64a3c0f5459b8b8610da2bdc2410a73151496341158b9e10e2004c04100860f642ba8573022a0022264c277258d0fde12b8ef6822b0454249849907ee41bc290906887ef045424c821d07ed02660a18dd701310fde29d923b20e63cc471b83f6813301bc222809887ef002c10790cd258e09ac13b884721e1045608a8fcd1f7e124470e41a382aa13ca0b3c707256d045610e8f4d09223d142908f46801300a4006800b022a00240b38e971d063a6430c81a30ec620649528e8883471c84744416782ce08747a541678a7a156c29d83cf043a3d3430c81671e7e10442098de508aa3d042da8445028633ec4ec87cd0eb63d142cd84c51a49059e30c83cf0af610644e08cfb088a11347a08f47087210dc22a84010e3a20242ea85111a21050e03785b507ed0026014800d0016050c004416582c614620a1c55b0a761e3c3b8821d0c3203bc29e855b0a760f3c0a1816703ba0b4c0b2873f0fce4a540b690470832012c67d808b0e45059e29e853b02ce1f843f1871d0f92068c2229001086e116c22a8fff080315ec20c804b0801068e29d8cfb08323ffc2088de508aa400403785b50859059e23e847f0946132420984391ffe41648004165905e186431d8665028618f495680ef079e059c3f28165200e1484802416583ba05920b3c47d08fe411c25184c907de41420b2c59d0b4a14e42ea8cfa8287186407783cf1b7a36e480582d30f1a0a9c1548823105e18f431d86ff0d2a199433392110fd21d0494a811302d6059c0b2816d02861b14425884f0f2606940d1804d0cd20bfa411c73f252a419c0b6852120d91e3630c878d0f0e1f9c414863b0cca48423b8c53b043a087c10b8771203e3a7c7f04771842e087c30c80ef0a7a156c29d8dd924be208c7ea8301258e404c1358277082637947f284a3202a076c129883b08fa1f9c3b8525f8a7608247ea4dd985ca4a8c0b5882f0e7e4a52411c419009633ec222925f087210dc264845508fe3764411525fa02a0c047ec504788fa128c20990450a42411a908c61901de11f423f84a30992104c828c439098e419c828904520b311147e5c41919f51e3e3c7821d043e085c7508e9b1d3f0c041044e298d3e1b423c7c78f05a60b9c74f478f8c3203bc1e78217043a3a6c74f8eb304124b1c0ee82f304ee0a9c74e87870f1e16dc414875d0b3a18ea004c009043a3ad202fc46908210026004821d20e9012629092388013002410e9068801314fc29d8029001e002c10e8009089a1484837400981de0f3c67d89d908324134208841308b61154251905900de16d421687cf0f961d0400487e50092017c23e8fe30226187c80682c105760c0481082d720610fde222842c822b156c71483f7247641cc79881151c6f0b848d4411581de00a495787650e7e04540b591a887ef03bc2ad80290c320fdc91790651e46075c12c82e71f96201423f87650ec6132439f8819252a18f495681630d5a146491543f781de14f42ad853b0052003400583f720e23cbc0eb82e71c6e1fa43a0876702264a5440280951c8d38de30c80ef00520034005847d08fe128c2648413087247e4908804b00de38da1fbc61901de14f42ad853b07ee497c7e5847f099210e478984cb241b14847944fcb85ce075c3f487df0e821d9c4148113100a18f42ef8e4780d2) (ReplayFast.packedGroup 6 0xe341bb8be8aa7f4caca9f9318a70708c49eb4baf838a07045504ba1857e0bba5bccba116f22e6c9c18bae9307260c46b4ccb99960de41c88b7899972edc1bb8ccaa4d3171c22e84329e031bec2e482452af201f40dd41039e02040c934844d0892470aaceca71072e294a30ac5070c29566e2ec9404a6bf144c9af55998f021e5269dc50909fe141469d4a3786f20e4451b4049809248caacbc1c5037a28e2acac5bf0bd5564e2df95918bd21562537c10509150cde20b9146866356441988a6f066e2882198c32f066228c2ac8ca5b14a60cf450d55578556555c1b654e3809e538a52eca5d07160e4451a4a5d947e0e2452e558f8812016a6a4c00b1a9156361bf8b72ab1704640c4475587221d52ac4d549064a22ca4c1c9b90646260aac3c43b08923c4aac2c13f098d560e1558d92a93f054ca4f836cab0308d40435579810255e2abfc54b0aa21822abec37916e555ae2ec9238aa1310fc7cd4c5faad6317c659837d17015156a84945498431c1c61040c18182016aa5bc707296d55ee8cd841b22f155e62e48244aaef1634206557583a214baab6c53b2ad933d667a8b81070a32caa84d509021e2cca318c6312a3a2cd2651c12f025a328aab9c64710a555c638387091a2d55be29091d8aa6b15c4a9a556d8a7a1822663c14b0292331aab5d56b16ca0ddc629556b87120dcc5bb553b8a9254eaab4c6f30dda559e29086d2aacb171c21b5563a3ba48dc20a91f6aac347cc20b91d8aabf26a4478838912a953c603b80750375129e32383f129e2129aaaec5c90481556e04081baaa6f191ca9b555982f602ca8abc29922ad555e0d78310aaab002c00a80b2aaa700fc3de80b2aa970cacaa5555187ae4ff4506554fa93619c2aa6c38d021613ec0cd554b8dfe06f40858dd58c5a3752aa4c8b9065625c2aa3c5850b5555162a3854d0c11214e28f93830d2e214a0cdc1bd03360eeaaa1c10b038a0e44283885903371e9c3d587470ea6066a6eac12d0c9237525a3cb47168a0ddc5e04b4787120dcc5a3554186220c3c09d92c6aa7f056c12043f980960fe496b54a38e0a18bc2ec94a30cd954f6262938aaa77153c30452f982920df497c47498e920512a9cc1df03c60c3a0cdc19b028954dea048695070a211436148538fea214aa9ac5850b4d180e2df85ee8bff180c2ff55338dfe18b43375495a31a52548bf5531802600840594b49872e2d22a97c03f023d54b625f84bb027a10425efc3d707a612ea2bcc57917bd54ae45288a70ab14ffe1729068a0930b4c80246dda092105c81e46759f824ffc74846718cea1b74338552986f21a5431686c2aa4f07bc7a955018982540425d552580fa0902279d31509e5548e68d8d110c6231c2a90d38327674ecc9d2551f817a1f7609a87dcaa3b18b43178ad8aa3718cc52d47dd87e2193c3ee5519a16a42baa74c6ff0c5a53a2a8bc6af0f2d54561ed8452aa27148434255118a2a4d7aa87cf250a423caa6eacdd50cdd54360478b4aaa174e946014f6b827e0c5279fc83f08323cfa7b3cf6b1ece2d927b5c109021631fa7b3c10d174920fe7b58f6720e60b4c17390088e931d2441f94a0aa130424a2a550785560bba3eec7dd08b1541627b8421237d540e36e94a6a8d30724a3455018272122aa7fc2ab263253f60d78314a8ff04b4a3f54fb89e213ac0ac9314a9f30f6c2828452a9ef191c2534837905a20da7b3cf6b1e913cfe7b38f3e82e706f40b98144a9eb0f6c282810b1f2d53ce28884f0a9e3067c22c50338836106481954efa4e60502a76c6fb0dee0c541b081baa9d719241958672a9d3140c3644c87990e0512a73c101037545568aa8ee71db610f476f54e58d7a1ae48b554e38b061012a70c43d1091537e0af81570915537609f83128f8b11643ea87c4a9b718b433a51f9a3be105c8fc45e18bc21d82a6cc1c129af0e4442c54d5a45e3c8c22591d2a9a71fd43d254d181fe122aa67c6830aed1d560a58755277d47c68ea841723e1533634185aea9971bcc37686d08337066c0bb54c9867e2c0aa63c05504114136838841b207d3cfe8268f3f05a63ffaa62d2b10629530e81f8eb3087e415aa60cd230bb6349aa5fc5db0bba340aa5ec779104d52ee0af8370813f027c82b903f087641b2a5cc059258d52b602a94aca96f0714610c3bb184219caa5ac0570962104aa59c5dd012a108478a54b19f323e9c7e651e787e210842ee91e6a95f1bfc324812d256d404e8099010a95b0c1c10454ab882e4132822d039082e4112809c417202552a61928aa8a94f0fc425354a581f20aeaa51d499107946de20c841b236d52863248672813f027c81d84412069027e21e844720a5026e04f80010135527e1748188a93b411c339549b9072207aa4cc8210c152fb6a4c838b06e62fb2a4ccbe106fe2fe2775ceeb087a3ba2a4bd497206a11147525497889610f47545495887e3bd2a49c079015d524660a8be506f22fc290ad1e3242a10fc799548f83920622a46c45d2589522e00a8240a91314fc29d83011d3e005c15f46d983be1b626abc61f1aad4aae2b392aaa5470b94951459d806a16726ecc5651bb1178e21e85e2a6eb1c249ba530b8a0e4c2aa3ac58528e93d2e2b78f4aa01700dc805477183ae1dc238ec0330e393a2601b8e8896b7159c5ad542784a2509a9d2c0bd27494e0e0a69382a543)) (q (ReplayFast.packedGroup 6 0x11bc9114bf38bf21c142cf8613103e20943f78bf2a6974d2c06c4837906e1b02b10d17708364652928cfa123d612748d74bf38fb6129a5f3cbf324a22f2c1b98be6a4a30e1c1ba8c5097e72fcc9288c5ca90b52148f0561fac3e2f145f7838b1811587eb0f8c59071e31c2b0fc387072a336ab0ec5f9269d244e2fc8110922324444898026ac374bcc14b56199fe60944816549ba936184a620cbc118822f52b0bc1ab0362029ca47958b02364fe2b0ac5cb0865584e2e085eca98b04fc9c59291285e5312af7c353253d4dc670e93a3022f1f6c3c141118e124dc41dc4003822e000c08845d58ae215142e092e10b51135613185d488af10842fc87010bb213f4349860b104a1e843ed84d5033a115aaf2c3791769576e2508b66abb3168c3074e378ada38da951c565254537660198dd8a64708d499155978ade5792a88c1872bb130a62e88c28a9e7070cacb54dd8d3a53caa3fc32b28fd4dfe2fe937e8907196424154b98d3a5442a46c66129b950be2ca94b89bc3171ca46495d863250ba23cc51f08f10fee1e583fa83bb07746f042a392ba0a8a3c2c3ab0f094ee61d593b8ab931bcc37695d10da1570e303828e994f0ce45f84c93994e0ca419d8c92994f329c1908cd8a8e71184a3955b786720cec5995593ab6e564c67055b786760cfc57e55ad84b23f92901d1d11e4210fc901559386722c825d6ce9d175955ce2c285730b553b26764825904a63fa2764cec9049a3a92501ca03141211bc4fc4e9d9d3a55caabfd0712b863cba74ec25b04a2095c74e5573aae63a8c1268ec6aae70964af7556981020d8408081608c131614304553ba05a3bcc12590d69dfb142c3fec7fd0f6530c624c8efc985b30b4618837716ad53fe74d824f1f9d521691384971f99431e8128ea299af335caed8f4c99af12542508f4299ab46a485182112061334e84c9023042245f2667d1e1042242ca65ecebd1d4a08447814bafa15a40ec10891d88df75214865458f8df6572414484692ada551caa2957f2a763f4c2c7959329952e7e0e095fc95372e7c0b8821d2be11bee37986ed0da25724ab484690dda0a24aa295750a2256dcab683e72a8e1bdc9bb95011e220a341a884f50fce0c5ca9d957f0df61bcc2fb85d12b264c84a7f95d51536335c6678cd9199a32b46698cd50e0a0e9cab94a9bab5a2a6c1bb95fd19792e7eaea95fb02d62de67a4820f1eb52a6e1d28a9b16ee2ecc3838b9e95370e943848b79175e071454d8a8e96f35624b0387ab0b421e845bc4fdd9fba087410790c6ac23163c1025607ac0e562264ccc99064e2c0a84ed09d041e40a2afed5fd2b112f5e38481c517ae209ab07c2ab26555726ae494ca8337042c0cd5609ac1e582480f560fac12083c84a56098432084c7f050d1a03e3b9c12590d0abdf094c12d8fe6a90b5714af782532be1430e861820f20cd432ea4290cb2beb083c8385485843a5212ae4d5f52ba257247e955f5aba255a437681d12aea180cafa84690a7614fca388f110b7e180c29d956908d2182414587e70dee57449bb960f2c122dcab07d56920525724107909cac1b16342308608ac1743041079064ac131bdcae494ff06a1581e99395a0a69f57f49a75605aada180ab01c49b07c9580620d841723f557fe2d285a3167d57f699395a89bbf01cc6ef4bf5969e2fd275bc25504923adaae6c0112b993fde7779029049643527f6cff71fd212547f65025a04610fc81255fb9d62083c76055f9839e0f1284bc219041e425aafbc2131fc557d62ba8602abe75714af7824f2be1013e02792d6abe33ac410b8e9a9fbb41ac10b8fdcabdf57bcae24f47a0ba3d1c24c906eabdf083c10e824b1d8157262c795c904fe073c1474b679b5215bc01e8b66abd307ec1a85055abd20d427ecd055042e3f62a42cfe1042e41c27bacf711efe12547ba53859b524e14a4255ed85e2569c17555eb85e257a618082eea477158c91d4fd39fa6579e10f821304323f7a7e9d0931fa6085c80e5093843a083c84955e58ace158483855e38ac615a42b791deabc3163c96355df8b1e09fc963515dabbe128424b915cabbf451c24c913cabbb013c0ec807325ad576e24b9062abb300fc9334fd7a07a085c7eb55d78c3218f2aead5d5205a085c7ea55d5841e087484f55d3a06e3cf424c9040aba31614ae7c5710b55573601181e32b97047c177508fa032083c84755b586ee56d2a96cccd06722c22a38c40d28e654b4adb84db28e1572613f828f040a0d041e255c78b4a168c69755c5ab8a085c10e8fceab8b3fcc107907cab87092c87755c18dda1bdc34455bfa07e4384124917eab7b09248ce55bba3aa56e69198495243556dea39952d002e122a537c62914dd30a62b392da96e72dcc5be8bef070232b22bcc57915552f8e3848c2926a12dce5b9838d06ee2f8a5b9cb4b06ea2dcaadac1491a8152a62bc94a915752fa6779825920592eb677a90d9049640ba5d5c0ff090d2a6e54b8a9d152a55cc54d4b9f973e2eb45d5957317312d3e5f48b4f06ea2ddaad9c011003e02caad8c59f0c2554b637b858d2a5a55daad7c6fb29a156b60e281c11525260eaa48982ab573ed424a8f96ab131c241df5549ab120cf4aa455a98e121842ad3c0f9023d569620b8f0aab470bfcacc8270ab431c24306559f8dda1bdc34355798e121834993934e97d3) (q (ReplayFast.packedGroup 6 0x1514a45419d84e62cccb238ad904de2cd458c819d0bb20a1c55985f1072a0794817479b8e264d6a139d2f30f3609cc5598b310b4209bc59a85db06822ba418b86ff0c1e207c41c94a08f3709cc559826f166a2b641ca951d0d4f079481842ff8b4246a2139c28716320676562826f166a0674559828d14522cc405c87010bb24ee4a058ae9103e20e40cf8b330b424bcc18b83412a3a19c20cfc7132d490676979826f166a177c1238ac503960c5c1398ad90682591c5748b3303de192437f819d15ee067c35387950f024a84598419f8c9207bc0cf82ff0f2a208459885fb2d4506761c18695044a1e6c0ce819f06be1e7417f427383ca09bc59a83950bbe091c2f8902e84df072c1e2826f15b24f0c514828d05162acc5628b312dae2c642ee96d90bf607941bd825d0eea1ddc9668799103a09cc138819d03de0d7c57486db068a18342d08b32adb74b2c9d256d995ee145c94752bf82aa52e428a92bf031a20ae415818eadaf088c11293af15ed5b5606794d18c4253429e1c067161509be0e583c5062e0d04b238ae916661924137828715662cc438285a10ce620f4410860f0e6f177458c426fac8e2ccc0e583c506822ba4562826f051a28a43bd8b3084df09bc562870f03960f149e18af7156608941a08ae903de591c5998649062e0eb459887050b4217ecad1827102524b3440d860d2ab63a72137cac50e1e072c1e293c315ee2acc112834115d207bcb238b330c920c5c04480e5145202e4137877f0f061e4c39b82ff032e0362aadc23d293f01f4aad53c38d3e4ebca4f93cf0da11a9e0a982fb05fe0a64094836d06d24f64353933e8f370e0c112869504de1dfc3be87930f364f0c17f56d3ab320beab68c34129190a9630d835705495b3e1a296cd8cae1a328aec4d909093dd68ae8f74ad9715142a682bd2a815b26199833f14b55b1e5378df6ad8b26b44d58026917f22fc45e8026ad874a7c26356c187a25ad471856bf81e60a9aa77c5c3087152a62fc87dc9da353bc0dd4cc39d66092476844cb93ca276c4f189e713be168431684ca97cb330c60a837917c9330e1c78375198515e6a548578ad7b3d9488782cf1f391cae01a81eb0e56025ab5dc5712cae17aaa64c33b299133ce59f833919e55ae619c8b429a7b17742ef8d3cad6f152c2a185a8ad6b153c2a085eaac5b0784b16541f876204dca7392b78cae0c42782d3b703113b2676490e1207e092c7824e318a42040a359c39f012e0e6c35981c7256d367624c941f2835352e6ce8d4b1c615ace019816b01395ac61d783b105d20adaa54c3b52951486e7e091d5092e486aa8fc5fd2a3d5646ac886d08bcb16dc2f241db83b601b438b404f83b2013a7aec49520163d74aeb447f81de126430c847ead5f50bc0679660a7cf4f9c36056ad82aa0734289818cad5713e493a528fa792054c987928f03191fd632a84ba8fdb1fd43f656a9868e4b0a302c3b30c0a1bf2b53c1c9014e063ab4cc589081905760ae9698ad4b0d149ad56a38b421832b50c84b107254cab4fc31725e55a761a092f2ad37057c354836cad3305640135697ad12399a9c7d38f07755a565e983baac7758ec2ac5693836a130ab48c58909854df60af937c8d4b1a843528558a5cf15ac97347bd801a1ef2b47c5870cb21562b46c277285d34e628d851d1a715a2e24d8e668a1b1ffc2865689893e3612b43c2671a8d5a1601b966d0f8e0f82b41c2e31e955a0628f851b00e616f4218567f8a8a17bab34d66f2cd259cab3ec6550d0959ee00b811eacf31c9470a482b80f600fc415567782c602c2b36c51f0a3659b2b3ac61b05a20a92b39c51b2ce54b9e24a83e325ce11ee28d851d0c3211eab38c51b0a3a125430c9671109159ce35b850aace34b9c23d566f8a3e146c2da84289b97147c28e8dcaacdb01bc215566b82da1432b34c7bb0ff50a9e30f82a6accf16d42174117817a045ab32c3b10cae1bf208ac0850229598602c9660acc719543434d73801e35cab2cd24304153d96b2c82e705a23d92a86d3290315437686e841921bd40ce048950c8dbb40cc36e4a5595a6018c52a56618b2a1042b2fc06900ce286ab2ec43b1e95596e6048bc50c5e301a260c65d0981596679e82d31ff9595e2a2853d0b59548e31182b8aa37548ca8d8c690c5e343aa0dc56d283559560318a929f373f1c7cd843b1f5d546e316951a8c43189431086fca06f124481b505d892a417278bcf171e5a3c1c3338f1eaca7162c10456519612018c539564f837e0e640468178ac9b071c1dec38f0779592e08c811b018d4bae05e92ea9c0f381c0dd56498ca619442ac55918bce5642b23c713068e4d6ab22c6470ce5590e32b84c5027e523425f831506864ac2b20c12f0c8e1c1c1df87a70e8e1fbc41c9467094a126433754f7825e53da982d3052b1158fe38586ce8ef7168438280b925721dec950563d8dca184ab1dc01f087158e61618dad042239a2b1bc1e504bd58d632a84c0ac671034abb96278b221bf28a7cc4f2c4d0cde19b914eac63123c24d9226ac5f521499994b0ac5b077c142562b838e4d3aad8c59f2a9e56c29ccd399062958a6029840ea937071c1de54038b3e17eca4d9402ac4f336c1b98cbea42717ec13a877b2b61132e90992370996489ab12c5fb0c221dec13a55b18e0a56c208bc5fd2746045c13a562389f2) (ReplayFast.packedGroup 6 0x272074c3cd013a091c14c82c1009a352c16181d90ad207ac3b38e7105de186c3ae857d282e39a204ece1905820ebc1d9809d1bd650c4a1f823f284239b472685b31ac615a422293530d7239c204ece19013a0b0c1d783b107660d5c5dd409d84ae092473694311bd501ae0698294809b36b40748dfb007a15bc0268e6d1a7e0b0c1d18e7105a2186c035809d1c320bac12a86310ebe1d8c3b6878710321e7c0b286ad0c6e077430d8357054a47bc11582a9073e0e7417a82f70b7216ec13680f102d2059a0b2c03d04aa03a46fd861b05a20ec41d681651922506a0b2c04d1cda05940eed42b1bd505962b7803d0c621d943db80ef1cca1d8c3cf872d0ebe1e1c3b6825501d237ec30d82d11a7e0b0c1d1806d06ae0a948f7822b26020aa417a82f70b7216ec1368e4d01e21acc3d78164837315c42f540ef89363a2204ecdad1ac638640268e6d07664f3c6f580e91bf6186c168803d0ade092440183570ebe1d8c6ab876d1032396c9808e4d0b8635dc94387af19563992035cdad01d237ec168804d1cda0ebc1d980ef00d6358c9e78deb1c3209241ab8267178101ae70c81b9092a396c07d80e91bf60b4401e804d1cda0ebc1d982550c621d7c3b2876d0f0e1cb40ee8deb287e17141228e4d001a01ac21f812502c602720eec2c306ae0a940f7822a837303a46fd82d1007a15bc70c82550c623d2c3af843f1c9a51041518dea81df36b40748dfb0ade0f646c18789094203b40ee40e9875e0ec473880e905820b9c9dd8d8281d350e472d8e710c3212541ec8617007a15bc0db83af037206b40d983b107660eb407793bb05720adc6c1854d01d200746238c5d048a25746f58e0704963672077d4391cb639c430c849507b2185c01e804d1cda1bbc37c80ef25120ba42a386891c320954a0d932f1b9103bea1c8e5b1ce212541ec86170ade360c07781dd8b3a3862026c04d1ce1044ea1382c90eda1d7c957404d9c3236b401e804d092a396ca1c8dfb0226186c2b385d107920b0c0ec86f5075e1bbc1d986b904ae1c84368875f0ec21e1c9538b5b1c9a51046f585b706ae0a9440381f7185d044e1668e18809b159c1e483af076601346f5943f1c9a16d421e81dd1ac600dc64a806f0f621ee43da87bb0e8220642178143054e360c08982e51c31044e3ef85b50586076469f83a303f237eca1c8e5b0c3203bc23e95d709a20fec403863b0226191ca7b86b10afe50f20fcc78703b2186c07688070e2e07e49a142a78ece36b41d783b1255e0b0416888c483bb50841238e192d0636b2026c04d15b2112c21e84471ac63934732803f00f6061c949404d809a112c56c404d9b0616dc2b383d9079234fc16183a31ac6185c6fd861b01da0b4c0269297087a111c0ee8e5b054e20a49518e18854f07643c387df100e0a9c1548c23281a160c2c0835b26ce1fb49bd404d85a603b430d803b079207643d887b90f6a1e1c4038741009a20649a182a90afe1fdc089863b0c7a05241ad81bd295d077616980ed0c3616dc2b383c9058610f42238e4d1cca01ec26b843508b639042c181dd06ae386256ccdad075e0ec41268f4b05820b9c1688d83118b4eec6fd47af892a126c72d84d71cc91e7631182be8e731c0439c47958a0a4be23c2c53f0bd51cfe13e92c68c6315b439f4539891e15bc744435d84ee14e43d742ff8e0a1e9c3d48839104258f433942b58e06052c2808d4084e70ddc9a8814927a10976370835c833b06749e18a288343084c10b8672833b502c145825d16660684111819d15322b141128af70fc22cc459787050bf60ad417f8b3504e60e642ed93bf109a1684a4c42ff966217ec12e8b330e0a068411181cf0e1e583c34f932b078a2ba414c831703de192436885a105f61744a4c8794856b2cc40d08ac5044a2bdc12e8b330446073c0ce8a99118a231c56c839305fe4cac0f285a1078a1a7c38783ad069e0ad418286fd0da251d481642ff833a2a6456c83931662091c12e8b33166a18c42ed91ab08064cbc17f425d839e1c4cb54828b15b2097459a828d156607940ce8a990726068411181cf158a089457b931126560f140ab834505762ba42a381ef040a3f5212ec25d28151da6380959a84bb0974598425f812a177c12f425d8ed20974a4547698bb61c0456c819d15320e5c13981a1044650149df8af70fc22cba39bc71304e3073c961425d8bf6213441094488343502c1458ac5166217ec1388b350e0206840ce8a990732176c9798341068a2b6459981e50b420972138c28b0342073c1388345078909c65998b31051a2acc0d08ac50bf61c142d0819d1532073c1e2834115b20e4c0f2873704bb0974a5e860c83432cc43ce8b35051a2acc3878ae9039e0684b548ad906360794a8e87850dca5a8ca4581ef04e21da411056a38b462c2aa8ec70f039e5aa456c828d05320a6c57b869f26324cac040828b279a1b423c2c79d166a0684574870f039e5aa456c831b0f0a522e1458ac48f0b17ec0f796d304e10686599879d166a1c1457486490e1e0a2c56285fb03de168419495a304e20684966878510361a4430685d10da11e763ce940b851a2aca139c19d04e62a623cecb310bb6067454c83990e022ba40e7828b158a07bc2fd82710efa4b343bb881b04ba18340f285a115b22ccc38996a884e7142458c419d833a2cc2137c2050406))))) (q (q (q (ReplayFast.packedGroup 6 0x72c1e244cb850e132c2a785410bde1b5a265c287039600840098e371a7e132c057930e9c83176c86544cb802600840e580250aa60afc26580af031d132e2a0854f0bda32241e883d507ae3904b2382ef02f6040c2654e4182c61c9c012801302463902265d479099539061e883d7262e083c7a94d3f8396154c01280210a9e004c1a081231a7e06340d8815304860af49cc4e37878632240e583b30aa6009400d854f0a92004c13f820906120d04091818d02a61aac37e4dfb917200840098dfb050e02aa47cc8e91bee23e2714c34725e538661ea83d70cd137ee6fd82871c0f15042a785ee9bf70f441ea8103004a006c010801300c622fa6f5c42112c1376e05d85f9260527b64f688f092e30f4c1eb86490c8e25c46fb89b29b930f441e991f5082e476a6d6c2ab05d536768ca91a1091e45f26c1c3db136135de2898c8897bf19542628bde9ac7181c1e983d5019e119a69fc1af0352063245cc88100c622e267ac3d107ae32aa658c3d107ae32c4664d1c909323e5a658c3d307ae32c420a91eb092e3e8a658d21f092e3f12655d21723a212549164c95992a3fc48364c958492095c87549ed9146019443749eb87a20f5c64a83db195632c44f689eb09ee11bc8e44cb187b60f441ea83f12a0a2802655c3d107a60f5c8d991af09263e3a64ac3d107a60f5c4ef89d713ba11bc1f8925099230f441ea83d7137e272427b842123fa46fc24a920e991305549c44c2b87b630aa625c50309ee2832615c3d107a623168ec8735883246ca393c8f708f31cd423c88c70386071444689b1051a231223ccc4b036227e464a873502aa27d40a98997074e051c393888d08d2276c46289e9084211e405e8289128911e664484788e4f312c0a38153132e0e9c0aa89f50a361cd40c881b113f2325464885d11856322408381a50e4e20943a395a913624bcc18b8145118d32561e983d50bee17e423389e899230f441ea810313b523162a0854f07a20f5446289da8e6b0394625888d192226c439a8c899912231a39ac147038e054c4cb83a7036230ac0aa89f50a36022439a4c91989606c4615808902aa27d428d8153132e0e9c0a38c910e6a070c0ce4c9199120672615c3d307aa02e405d8c2a9897312c46380e500c62232644c3d307ae04b40978978990b033c9204c4b839a063a623c2ab256d30be2b58f5c92f325e46fb89f2985727a4920894498470b8c8024bbb8cae0c3c99d954096ef053c08c818c966747249b1922096034e1ca864af7a92e530a56dc6e10d892b6619f833b160d0b2e16582e302c90b2e1658f4d059a3cda165c2cb05ca4032523c6fd09c607e24b3c6cd0d961bf24aec2ab06a523162f7810282b7056cac047f786f250123f6c44b087e395a3d7c7af1d5200dc81a47af806a00f477d42f59eca0bd23c4c5bf0b821bf23aecfc31e8a0b447b44741871a28fa38ecf67153e043c56d46b399ea1acc5bb839119911ace1bb95e48abb578cacb903f0aba40f2358c7132d9d18ee32a8661069d18de3878e288c1b3f0425092328b773c6424a8f268b73090411e85cd06d9167632a84be8b030d5c843457f818a02fc21b447d81461ef2217c19d1601001e1ab8007045d0fee958929e87db1c8c1f443c984620a12132c5c504ca4e421d1d2ed0c190e7e1cf806700d2285a1cfca4700c62ab217bc6611ed50bd6b5e904085531c3429742a7a066291a152c45b28ed0a8e2e584dd087109b622d966083f3188424541f780fe117c21a40098012112c22691090a42441a0fac4dd2c2907762c585aa8347379422d9261001600346ed841082f3116c20840098012003c1f440098346111422681dd28760f9c1f4800902f244720eec1dd03ea05a4a1d911483eb50ec89141dd83ba05a410e900683bb087480041a38a7e0f9a0bcc21d200505a626b848a82cf0b4417182e71ec505960b282cf05c244120b2cf8d05923db2089d1a5094245ea078c1bf011e4e6a074c37726a1027619195fc809b05241c281788067386404e8d8300660ebc1d883b31ce20b946d680390ada0134658875f0ec61d9c40c80f11cda1ae49518c5712ce312c6158e5b287237ec076861b06ae03a2078c09d1b0639c4172804d02ce03c2026c04d1a961bd437786d10aea4d1c37a86ef0da21ab46d6809d1b0639c41728033009a352c1d781ad0366358c0c4816b16ba38dc72d94391bf60fb41ab8dea81e302746c18033075e06b40d983ad2846358a04ecdad0dde06b4297804d1a96027472d80fb1ce215b41d7803307624eec6fd861b05921bd437783b3202a509473686d11ac61ae462b80350c62044c4b38c4b18560a843af876701d307d46f5409d9ce20ebc01983b1277637ec164804d1a9606dc37a86ef0df20ecc1d6846d097e405473686d10d72095c62b8c63190232145ea837708de03c45b48c89287e068a019ce191ce202746fd94391cb60b040268d4b006639b435c81651b0636b430c849901d100ce0198167809a31dc6a540339ce202746fd94391cb601346a58d6302ce39b480a8d8300661c7439e87630c6236b20b3ce71013a37eca1c8e5b009a352c6ec8d8302cb4a2429f83ea81d315b401c863d283232c204ecdad0532027407482ef01e301346a5901504d24d1c2b9963881d30274074803504c2358a074c3b3075e50fc72680f11cda16d407440f184c6) (ReplayFast.packedGroup 6 0xf42b788dc91db16ec77f48dd8876363c828430f8cae0c3a45cc15306d12206961898290e7075c2b485b527d607aa398c3d107aa1cc48eb486585c60b847e14833ad6a16b690385ad237a111477f47d1a4061f448de84431dfd16b621e85ac8faf10fc79147d18876112478745ad88963c3a2abc54107a215241e985570b563c422abc5410a9216b42ab85ab0ea3582c10e82171fb516b61e983d71bee271c2d687510fa20d041a1808b117627440e2964113891f463a885410a92406410e85ab22c11d462a085490432087c2d590648e7342ac10790388b5b0f442d6903907a208743e891d28b5b25542a980250e7216b415d9029200a0b3483445ad8e7225542d68333117516b680c90290ea215042a4804d01164cdc1a28fdb0b5a085c832475192aa0ed41c5955f0fce275239cc9550e721d44164821d0fa2466a39cc739043a086410787d122c20c0486047d18a8215242d547518ea2009400981228e73154c012801305761ce4091875187ae44647b4849713891ce64aa82c905a2467a398cf27087e48222ebc5fb0bf2174e4a08d6313ad132e37886e90d1111de385868888eb071419c958888a30f441eb844fa626475c7e1849724390fce4c38df7140905d60d78123291d022e4d4845102ea26ec04989b5117226b4026893b08d226dc4d78421274a1f5c3e883f311da13fc04585d11b06113a1f9c45102ea26ec04989b5135a013449d93b113160fcca90445181ca22e21fad69308cd0fce27b89b084374e9421087d70fa211420bac21b135a1ab44db96b50bb214844d8817511da0f441ea83d72436061c903421b935a1ab44db96b50bb205d44768d77136a13f46e489a882eb1ab4b5a89ad009a24ec1ea83d702ea0e144c5937d043626bc4db8add08d2220210dc9b5135a1424026893b08424ecc4194175935a26dc026893b15ba22040ba8469135d05d6026893b0bb217ec380850907a20f541eb851f017a4dbc4da937d13161da44278845109a1f6ca04882126fe25c430589b913524cb420a89b3098a4752026cd63009a086c0ba828b135e23b44dd89b70bf21c041f983f5131626b428485d925de1da21fac175009a086c14589bb136e0f5c1ea937d136a23b41f9801b002600940108d63135e4dbcb6243f3809a086c0ba828b137623b41cc8289121d05d6026828b043623b46b189af135a024c4da842109fe05d44d889ad07a20f544d483db0a4246f20bac3d107a60f548df91e5082e26a2049c5111c31022e43283c707a20f4c1ea83d702ea14444d889b507b610848d691c323763bec1fa83f30ba6175c23a84770126022c96b421b809a0a24026828b121e1cc44dd89b71ac626bc2a0854f0bda07241ea83d70e724df40a989b5135a132c2ed854907aa108422b9057043609dc72b80e521a11ce648789bb136e1c042fc898b070626b4a2492f1103a26d44168c8909ea3992398c04d05160f54a5c89b5121e358c4d789b71c0e1cc44d682770bba108482b90e701ca092c78a473187aa52e44da89ad0bba108485d820f20ad132e4db890f0a82153c1e883d7137617b42ed90cb2c1251e434195bb136105d61e883d5020626b2026cd631172132c439804d02ea1cc43a8873912b6258c46e8825050e258c4ad85f91212512428b896891bb02ec3ed935d0a2637ac4ac473980420f4400983d50a2e5ad414380af0e72079457b89e313ce276c2ed863320e91ce6b5a83d107aa0f5c4978929123a245c39c96c12b75235e0b381648ea31cc4010801311ca0a1c46e80ab03ca15042a783d107aa23cc2f78af68e630bcc43980630e611ce62ed85d9122d1cc639888a32c8e234c46c8553003615042a78549050e17b4a95820928f23902353cd3f031105d645c84cb10e6018c45c84cb009a05d4459969d117105d60ba87310d4e4bca399c30904111a9e14388a711660d1446c88af11ae0e5431786a68e6305d428b88a282eb018c439404d9172132c0ba828710e60134398808f122d1cc66b1891b017624bc0df89290bf21ce448b40d987aa0f5c4c6937d139101362a0854f0bda21cc04681630042004c05581bf09ea358c1ea83d70e6227bc50880bb01b21ccc3a6964f009a052c4d0937d14111cc6439808d037e13d46b18731191627c44d280bb02920e043a84c8b811a06fc38085db1916376c4ca473187ae0f549be8873011a06fc6b18e69073227c450680bb01b21cc43ea935d0842279a734c873011a2eb47518277041e3aea0bac8b902ea132a44cd5f1043a57ea444cdf712ed05d60b188731ac6008400980ad050e14442a0854f07a20f542f781751236249448b8421011e22220bac51107a20f540468175141227bc4f18421111338c47874175811a14440df84f5004a006c0108013111217744ed89df13ae052c05d80d90e661d340ba88be9113148479248739ac61504010854f00260f544448899050e21cc734886f015639b428888870bde52cc44a4e6d90e622642a0854f113e17b42ed888707aa5b0404a8f249cd321cc2fc85410042153c1e8801307aa145c28988870be602bc44f88950bb22bdc978842104aa3c52732c5db280937ee0d392c28997132c6fd4e5b87a20f4c1eb91f3236a123c8f64dfb910601a443544cb9172132c6fd4e57876609f4726d4ad037538de8658fdd0d7a5752265c4cb25e534fe0a982be878b)) (q (ReplayFast.packedGroup 6 0xf746ab43258a36134421089951ac60c9449b442787a60f5c4cc8df712d90ff68bd849523250fce1e883d713690f7e316956a874f47647818443238103c607889fd0e1a02ec4cb869f136e1b4a078c0f10176265c35683a707ae0f549be89f509fa058c33789f90eaa26c404540f18aae148439340bb87e6175c07880bb074f17644fc40bb8bae0fcc07880bb12f223fc37f88f71aee27d427e851b0d2a0e9c1ef93670fe61e84422880f0fee01344a285fb13f10f7e47b8d7713ea146c34a83a7084227a46b1894513f20c962fd85b08417485485f91c5088a3c1a078c4510bae0fcc28188ff0c5a02ec07883250416109c67a420b91fe03c405d83f30bae11441928d7706aa00942a982bf0a0618b400d80210a9e0f1c1e8854907a60f541eb83fd0a460134122820b0a42483c91191dd23ee449487690c90c3e03cc1ee83df0b0616f4aee43fd8a0618b432386430c8a19244be88630a420ff2291c5030dfe0ed4a94884b10725524a9943258a061bfc47c88e91362022c19296a12a5111462eb83f30a0623fc316802507a2004c1eb8523136e322408f8c9a884f1cc40c3845087fb0f1c1e883d307aa483c8ee91f70842109c1ee83db0f820ff2291c3d70bae0fcc28188ff0c5a1504078854f07a20f54291920f23ba10fc21e8f1728a648e2291c3d307ae37dc1f988ff0c5a175c37f80f107a21464419818708a2465c291837906fe022c9ad834112be1fe44b0480b862e4bcc04547f98a061a541e883d507ae11bcb5591cf24021fcc21e88450d7d175e47f83f307a60f5c3fc8d7713b6277c31685d71bee2774b11846f0a4248722ebc9db07e61fe447f8d7713be25dc324851b0dfe1a541d3895b065654cc41a880b0bae278a3fcc7f907a20fcc47f80bb11ee18b4045837907ae246c8cb47f9804a004c08f80bb076a013447088f700360f442a483d70ff223a410595268ff302ec45188f70ff223fc1e883d706820cfc7ba47f987e623fc05d88f70c5a00941e8801307ae0494472837f232d1fc627a8c8918950fce05d80f1120627f46bb89e7189603c405d89031aee283447f87f113e2279c1f98a11074e1c1442947f191b211a44ea86c380ca227a337c089106502ee07880bb0d2a19bc4f340bb81e2134c05d466f81e2134c47f866f1065134e26985090a0a27f2269c9e70a0e276a05dc0f111fe0f4c1eb87f113ce276c37f83850c5a1b0c4228851259a1e643d69361009a022c4a09397122e0a3444389e30176175c950888909a51fc647f866f01e220ca337c14902c600840098089016602b4146808b0e0e0ddc6a044d381e223fc4f389db13ba1bfc316851d2a6d129ea2b918d22fe10ec8d140f181260e9c47f89d10a361a5c07884d3004a006c010801307a60f5c4f189bd0e0a175c4fd859f0fe21f6c25389dd1bee25dc45f8649208e53aa269c0f113a21a5c28d83a711fe0f4c1eb89d71ac625044f189bd0bf61c142cf89e524e103c64e884d309fe19bc3fc846b1ac6155ca3c80210026058c05684ff11fe0f441ea8e310ba221044b9888d128a03c44fc4841939e24f444180f18e0a03c23fcc8ff07a211a4a3c89bf13de27a42cf83db2ade155a337c9d109a613fc22a842128f20f441e983d50aae14848df91e52416105464889c489a7274426984f509ee1c9a269c9d10d2e146c1d388ff0cde134c02687f911f2238447e88f10e0a167c2fd92708ff351e499b85171fb91a3e2a080210a9e0f4400983d50bde1a3a337c8f70a2e1c9a269c8ff0e0e0ed44e8814d0d2e0f4c1eb88f50a2e1f9c5e987f91082284c93a84d3025228046fb954915ba1e9c3a394790cde30ac24c946711752b7647f870715b92f4e47f8707076a0f4c1eb87ad098e37dcaa48adda8f20efc61581c51175284e28b89d10e1a0f4c1eb87f924ea28042618a0b8de21b4a500ca01138d280e0e29588940323fc1e883d707b6472450194790b3e476247ac9d1004a004c08f89b71402108447a846913d928061e883d507ae46fc8fe84971f59066e383833d033525e647f83d307ae25e24fdc70507a60f5c2eb880f13cb191c324888913b9214e2fc885293a3277c50489f511fe0f441eb85570a4251e44e483db0b3e472c8ec89bb892247824dcceb729fd25e6323864912f125f61e983d70c8e19244be49b5a442476c24a923891ff27ec4e894791372284c4da8a0b1aee23fc28389b7004a0f4400983d32ac6047c65849b9812626d450549b78a42155a4dad47913a227ec4f284f712e7155c2908c2a87eb0f4c1ea83d70de21bcc1fa466f8cde19c43248972818b0f4c1ea80c491570a2445549818bf617e44558d6311851a3e347810290df06f40e1886e87e70f4c1eb864707e525ce4b9859f130120ce1e883d52d8220ca4d9ce310b5926c64d7802100260f541468557015a5b024d7c5410a9e0f441ea85f32a6238c42ab49ad8832106c8d743f38c920fca47cc3d307ae191c32488f892fb28046fb897c93531c44297498d8d3e1b4a3aac1c10e121d5215ac3910569262e0108013252503160628466930f1684938498387e24dfa2e9c7090c2502ee05d80b90ba525c621f918e92d30e449e08bd327b5258e6e8949a92b7009400d8021002622fa440c3171101256638183b8927707040a581769253445c76b843f221d246e0128013023d243e12c902891bb) (q (ReplayFast.packedGroup 6 0x22a40ef81af0de20c544998473129a0d1c4a5954b1285059e0f181e11172237c498932b06d225340d381b1072e059c268816583c6059481844d1875a004493e4479a146083c818416791be24c41cb81e300460044454811d0212059c79d404d82be0132239c1e303c24caa238c507128511be36486db0d8d108e1a0935a87f31bc43758dfb06d90f761f887d50fd6116437294a687af12a43c743d58bf200821e9d645267a53da1e8c277051d0f1e0c383b980f64de21b8c49d092e45620a2c6f70dda1a12078c6530b2d03663818af1077102ee5998f1b088a47f2049c89d00ce274a045c2d1283501360f181e10d520dc2012c02507160e245d4402599020e445b140218e12375a00dc417083245f2009c61f009a03642ab864501e202ec012801b0042004c045891117be271c45d89c5025e0714ac487a70e8e0514083810b078e23c2045c0d901762f7c045861f009a024c32280f10aa6009400d85410042153c1e8854900260f4c1ea80690a46260445788c311960fc41eb9589033207043ee88a31166029c1a18edd117e452421f913887af036405d808b00d2230c2a7854917be15042a988cb07e2148c30f87ab0fb64dfc45543c78a424c72045c4690c3d0136026808b017638a4049895500ce21e2026c08b009a4cdc14685410a9216ac06c8093017624241a38fd2864b0714982946681b303642ab82470a421a3c4de40d980d2155c12380250036008400985210d1e22fa059c56b07c5024e05d8bdf058200940098557024602cc29080d901260f1c21183dc8127150400982c10126091c2a980250042153c1ea83d726fa13ac6448e19057a090cb0980ab07f103662ab80bb016614845ef80d91aee11ca059c4690026009416080bb0126091c2ab812317be19142a0854f07a60f5429085ef064a02cc4f589f513b627a48f389f28167150404982470a9e17bc00982c10aa6009401083d507ae4df464482bd048602cc1fcc2cb17590c962a086450126091c2a785ef00260094160812307a20f5445d89c5137a04342ee8f9a8127004c2ab80bb004a0b040918bdf00360084192891112422474453810d07f211bc49280931aee26bc48b4325802602ec01282c1024614845ef83251aee11cc98e847088e7004c01282c102460f441eb89c7117627144e4810d08de3e4c7da849b1f7511c600980250582048c1e38479084704341fc8065112211bc44a43f987a20f4c1eb8fa1082e3e4a1e3c0bb0aa615042a783d10a920f4c1eb88c71196233c23784d10d0626b4b174325802602ec01282c1024614845ef85530a82153c2a483d7078e27b406c8325118e232c087944f119e024c98588d8864b0c941eec06511190c9608480bb17be0c9404983dd00ca22421eec3d129ea0f5ca2789de864b4c2c36140d9817627b400980250582048c5ef80f107ae271c45d89c5025e21bc084944f028a272406c874501260c941be874d0c2a27521e3c0130176009416081230a422f7c1e383d107a60f5c2348727138e219c45d89c511e226fc4de810d0a0a1c1c7cb8fb51f461094211803107ba11cc23883f88e4f11a400980bb004a0b040918bdf0e621c9c463473188d2004c05d80250582048c5ef80f10aa60f441e983d507ae27ac9be82bd1eea1a0c79f472787a20f4c1ea89e913b627cc47b83f102123e8c7cf843b1f1d1c1e1e883d507ae3ea47c884951f6119be20c91388c87546485a84192149187e30f8643117519164698069139d190e033886a8c3f01a403188828baf105c20d914c89a303c41e883d307ae452c20b913c81e303c42ab88c70a9e15242a0855307a60f5c4058321116637dc46584d1043e019c435846911860fc42d585211cb5148e2a985410a9e1524a9544d38bf65b6cad444d181e222ea213c70b0d0d0fce0d492c287bf1bcc36943a98836438a192c14d029227246bb88f081e30ce440540c58cae0c4a05dc0f1004a006c0108013117e13441e983d707e637dc19280f1017623fc4c889db07be25dc34f84270a360ea4324812d065623cc0de810b0296051464387430f220bf414c932b06da06bc26186f7018a275c05e8941009a08c4383954d122d134607889bd01e2019444344278d3e0fd638685170da50fce07888ff07a20f5c1f983f513b6275c4ee8d631282278ca3c89bd0e0a167ca0191cb2432126c290921e87e70fcc1fac0f113b6491c1ef43f381e226f407883f307e227721f9c3d307ae131c8f443df81e202ec1ea83d713224df44ef432587be0c9407880bb11fe0f441e983d507ae26444f3937d0c5a277c4f1947909f2167c91885212ac50f7e07889bc864b276c078c32501e20f5c1ea80bb13424df450484f7139e51e44b94325936e03c447f83d107aa0c94b5a810309a20f7c1f985dd125e09841e983d701e2134421380bb134a55442378a051bee154c01283d509a6054c9eb83690de21ba41fa82bb098627c40d48421110251b48a944d387aa0f444c5810289a3134c28187f11205114689d8ee2864b0c9434f870d0da50c9670c80bb133a0c9436b442787a20f541eb91fd239210f4910432581e213dc05d8553004a15042a783d307ae17442f78267048e109c2378325133237dc15f442787a20f541eb91fd239210fc78d432581e213dc47f870501760f441ea846f084e0ea43248325222646fc8c490530f5e) (ReplayFast.packedGroup 6 0x1aa2d4c5a913120e244a845a986ee0df44a9411d8b5204741be87f8823b01340f181e1265616a4011801112a2047416545a983c60784026932b0b5220ce03188b48b5313442d4880f80c623522d4d69d0b521fde03188b08b53034c26887f706ae16a23fbc16703c6077c03181ef2d6e23442d0908680d7059c135806a8fbb26ac14688848d8f498484c45a982ce078c2a181df0a96078436395c50b5213443ee87f703de41dc14d880d90ee1fe603188ac8fef239c1be894e8fe71ea41df47c1929e435c3cbc4d10b511d3e0f083811d8e023404a88848d5f147428d89fe87770eec751404d809a059c135828f009a059c13585430aa2078414a85eb01ca09a21d1c167012709ac14a404d82ce078c01181df03c20044049828d0fe601341d1892d03de1c043a788b906d6236c34886e70d5e241c1cb8109023a3d423a7c7f301260a341d1892d0e02059c02681ef03c6077c48686950dce1d3c483829b21011b9e0b381ef0bf60eac0ef84d12d6e24ac45285a10c924f946ee8796874701343f985430aa2024c14685ed02ce077c0f083a30bb6202c0f787c087470e8c02685430aa2024c14685ed02ce077c0f089a303de089483c907f04ae3f3a1d1c04d0a861544049828d0bda059c0ef81e103de1fdc0268093051a150c2a885ed0fe60e8c0f181e1117224040ef839312ca1344b5b90cb04a257121d1c1e303c222e417981df0bb60e8c37387c19fc2092483f43a382ce077c0f790a0809b059c3f985fb0a861544049828d0bda078c0ef81e10f82013445c87f912f6239c4c2890b0a020e6438085db214240bc10883a28f831fcc2a1855101260a342f6880d130a242c3e085db101520360b387f30bf6024c14683ab03c6077c17b880f125a2294486891f0e021a5428e87dd1256191c40688390b420cfcb2247dd83c6077c3ee47af8a86077c2a581e120f23f9c108820d21ae1ebc867480f82ce20cc4d182250d8e024c14681e3101d20ce2a1855101260a342f687f303c6176c405880f8e9e0d04175480b83be4284107902e8fe7150c2a88093051a17b40b38a0f124e1fcc0f7897f0ff2267c11283830d8d1fe60f181df03c20dac1b486f129f91fce0f181df03c21fcc4cf88b911f60e643fbd0791faa093485047f382ce077c0f08225070641e23f8c1ef12fd0e8e1d193be8fd7072c9da47dd868a0c3a3e0c985070625aa373c167073207bc47346c783be078483c820f1fcd1abe2aa85430aa2152ca95409381261b1435784d10d8d1abeb5b86c72d3a059c1d581df0d5e225c434889b10f617ec38085a103de19249f290cd1bba545a357c1670756077c05c806311a2235445885fb0e0216840f78649254243346ee87810d5e1b9a363c7c100c622b40f1802300221b1a3e0c1e303c221dc1bf839710fa22e443647af868a16a23cac2131fb5184e2d086128eab1d543ca890d072623aa3cac37b06fa236a3aac90712a20e04471474f8e9e241c4a8838312c91d3e3a7837f072a24323a7c92d06f6268a3a6c1df2ba91d2e381964c8e8f21fc43e837710d91d162fc95fc8e8756849938db88e63071419c80208e4f1c9c46d837712191c9e1ba838d11d51c1e17b84c68c3f312441e44eb86761684010416782ce13ac30f46fb83be2262364c5f9173d185675c820f1d4113ae27586148d8f048c16546c583be5754361c5430a9616aa347c1c72c3919161bc949a89d71544275801f086e0a2407285510a8617bc00892611365187e0b385430aa2077c2a581e10c3e0a242f7891501ca16ac37d461f82ce185623584eb819e181cb1643bb84223bca176c5430aa217ba0b3c2ed02ce237c28b83bb0a86077c2a585ab1fb911ce8d2902b05a244021ddc2ed02ce237c49f894309ee251c38690a882cf0bb4239893502ce24e44a4870903c60704275837705de0bac0838317077513ae49884eb05da11cc49a8167127224c41c481c112921c2430a83bb87761eac3a9933509ea0bb449f84ff128e1c34238c69d0da50bb60b38939129a0bb446f83910c8a24c430f87ab0f461d4c3cc868f128e013449a93f508e2041c16981648d1f059c49c814b0a0225a44544645929a059c49c82ed11be0e440e081e30aae535c3d5875305de041c2388935009a251c280893a88e3059c49c84712669155e0f1884285db078c2ab831705da18560b38939065e22a22abc94d0c2a24d434a816712720de44a487090aae22a44a181c510b21e9441686c50a0624fa30fc16712724f6c454461583c6078445c45578bb224fa2a9c1e30a86152c2d491028a9f1c042ed86c082cf078c0b390f305db0bac4984167862e0bb40b3893503be07842a78931068e0d044a588a912662524b5b87050b42528441a879128fe0d5cae2454f85da059c49a837b120a0a342a942ed8a9e24c417688df02ce24d40f18553051a1504482819f03ca24cc14d8ffa8aa721d403188a88a9f0bb446f85238a86077c2a596470a450bb617685408a935adcaea45418a86077c2a585238b525752275c10911510bb64a184d11262059c49a88a905da06f43ca893e85db1d2c3cc874f0f2624c40b389350292058c0118011115204741768317068a24cc096829b04bb097417e44d183c60d1c17542ed83c6077c18782ed126624c418e829b02123d820b3c1e303c222e446f816706d2069c1b586e92586)))) (q (q (ReplayFast.packedGroup 6 0x4d3a2fac3090cc5174e81882d31ff516a606680268ab302a405182268aaf12ec9c58659057501de03b95588aa71c042ec93be8aa3010c9d4454b8b1a589a009c0132b21152600986a48a87004cb47415d802605722a0c0131e09029600980a48a47004c9db45158026585a268c0132c911236009964a87a7004c9c043cf802617fa1d1c01328e90d6e00993f886b3004c9f442fb8026457a17cc01326110bb600986d8853f004c42d429d80264b8a14dc013259d097600992c88453004c92d4227802617d2013c013004d08560098558841b167c30586e50cd507ce3d387a30f261e6412e408b8c36022a0f8c4450896429a0f4ce9b04a63f3a0f3c2c31b6a08546ca41d583661bf20cfc7030c8905d61c7895882cb123c46e41338bf6174a098c43f2d0904961a18c46823b18948ae40f3806a18c2077c56b01dd031e3289376815703e4b584097802609ac0b380c680d71634a38404f867a52da026c6ff29b5008e10c90928033053cac54011809a01ac0998125023a52e4053819f02ca034c055801902c6059c2aa81e30046077c0f0801120f242047ea8ebb044e00d404b87290f0e013c17b8175091a5adc84d96bf05a23352027c133024a004403580a703c209a42e8819f009e059c4b7897f12ea1c24b128199026100460358133024a0474053819f0032150c00880f31d4607544ba92612049075600c8133024a01ac05381df02ea1522079c16703e204940358133014e078413485d1009a0474a5c819f02ca013c06980ab0032058c2aa81e3004607540ef820d0422079c17b8175091a5adc2a9919521ae3bcc1e780f3044e00d470741e782ce25bc4bf85fb0e8505d603581e30046077c0088657061e0c541a18174833f013c0b3826b051e02ac0b3819f044e059409980d3003201ac0b181e30a86077c00880a703de42047ea8ebb05361cac2b786c6833f00640b381df03c2067a0b2c04f02ce09aca09404f815600640b381df03c2013c0b28225033f07bc83c4165809e0594099828d015600640b381e303be07840f7907921020d6c14d890709a21b9c382892a809f0594026806b078a0c5c099828d0e1e02ac00c816703c6077c17682f7033e108cb5b82f9044a08a41138861123e24ac45289070e0a168484f902d22060f4c0f981e903ce0a7c14e804e85f30bb400c87ae85db04cc14680ab0032059c2a181df0a960784485822520f23f9c10881e50f810596099828d015600640b381df03c2249c11290790f5e1fc2099c06b07460064099819f0a8104ce026806b07460f1400c85230fce0d3c341874c815702ac0b381e303c20134995899f026626244c7801900d6150c00f85510022145c234843713264984a5c945709a6266a099c1e303c20134995899f131e00642a18551051a24342f785dd1015002688680091da9006600c812580d6013417680938a2e1b5a00cc09300320494098804d00d60474a5c8a0703be145c3618fdd09ee27da098c06b014e013408e81e104d20a342a181df002204c428b86c31fba1bec4d39261088611242d191c08263059c2fd85d12bfa0ce419685571159049600c806b0126029c02681e104d2174406981e32656059c4c787dd13c20dcc2fd95fd0aae255a08ec013009a01ac2aa85430aa2152c926963b0a2a5a9a00cc093051a006408e8069134d0476049828d116e00660b381c511a217ec0e2819900d6024c05381e104d217440118019003e0044ad488250fb622fc03580a7009a077c28b86c308d21bec7ee844326ba230205cc42126e1024e04980ab83c60784026932b106621f2049c04d00d60e8c38781cb257e02ac21184d10172024c3fb887a8127059c2fd83ab03de024c44988691136146c34b94348127024c40740ab815602e644b806311a102ae1d1804d00d61c3c0e592bf101a059c0f181df0156224c34b80b910f60a6c0f78fd105c6422205cc06b009a1c3c0e592bf1126146c0b385fb078a0c5c1d581e303be0bdc0cf888f1136191c38285a1293902ae035804d0746072c1e2870f257e20340558665069e018c0f181df05ee1abc38281670bf60eac46688c90b421a5c32392708157203c035804d0e1e072c95f80ab033e1fda055c01302ce02e42aa854b0a861544b1d804d00d60f1418b829b01560a6c0b383ab03c607540ef81e103de4a846e390771fa242143bf87830452089c1ac81e903ce0f343c981a505f604cc098864d0c964b5a055c1670172013403583c5062e065c0f792a12b320be2049c77b02cd01ae03588a100d223ba035c1e303c20134995816703be01ac055887d112e0474049874d06fa21dcb4e84d110f6226c0f785a10b0241f2049c1670156024a08ec0ab00d616a443b811d03c6008c008888b024a043c7b18f3b05a205922d4c167015609ac14a85430a961e5a08ec0ab00d6078c0f0804d265621f42a1854b0e8e0df43cb8876815702ac0f086c3051a01340f1932b0e9a57342d440ab81561b1408e846912311b1602695b303c60784995816703be3a7436287f90eaa1c9c4dc898903de5a744b547f98a8615440f085ef17591b160b385430aa2078411283810bde436208ec91503c60784026932b121a059c2a185510bde1d3c49184ff2a4102ae03581e303c201349958167003e0044438887d01560472035c06b0d891d3e3869368823b08943a7406b823a) (ReplayFast.packedGroup 6 0xf34439499780d22aaa4cad585037519ae33582f6928b251457d833b162505760ae84ec932740ac10e91a0932344bc80c82551dc1263e0d780870451262e4988b5f071e2da24c4c5231da10e061c08b5e930f57ccaea498585de1224227498186ca040415f497fa01e0874899497d86ea0e345ae497b9db2403c12590ce89e71aa427949799fee25e476682491d5925e612782551fdd25de46981ba92eb00742cd46a78d4e0bba4b9d167043a406a4b7d273023d17ce2a685f2927f24fc619496dad9225b41968335160925b652d833f06762b424b5c3af037525a6b0c82572c32093486b495d8626257418a4965a4e654ba4b0c18502a624d24afcbad1986093c12a8ff490fb3ab443e8eee87770eec75d495bab7a43a24a2c33f0672336249fc1ef193d24e649c893f16e20e0c5c241e9928a086410981e92c1125662e686fc90f7467443d906692a32544775495592aa25124abce9d2afd255610f82192afe3ac41298ff29123192c44881ba92a7224cb31963292a31114925494fa142085c8d3494d85ee59849c5494b843e41924a4d2c71fa5251e10289d904052516868894504a656b24a2cea1049a3b124a1d5d52196096c44c49418a7a0f9a49fc375071e2dea49ec3f9154524ee1238be5195e0e0c6714939871a0e641c08cb6926f016c2914935926a336c1c18cac926b0e3c1ba8cbe9267188c1774931870e0e4c1ca8b84925f189c175492d8caa0502068c01708c6034225ac4b50df924ae04082428bdb15c42f649278ae217ba339c7050ce515be2b5856f185241d2492c44f0339248e03d846680ef00fc03b486b8bb621aa260c5890981248626886848bdb1e242f640a58142029248fc6a9297524763c486aa91a70054469491b8c424c5248cc54b1065245e91c91e308923cca38ecf670e3a2cc21fdc3fb2521245632584129223490c101490d8392062a485d3212cb1242632f86fc920f0d0c34348ff91fe106cad249058e165992481d3210411240637e93210cbe082247fcef908323c0a09cc193027123f624e88508ebb21442508c9a8cbb4e9c32e8214859f1d74167904920d123ee5298a1b0646294247cc54d048523de20d8419235e46e424891b28be714fc2f946638a8a198a47ace9508363a2a479c49709423c7a478c6210f1923be7458e99092a3a3a475d5091f5d23a67458e97087a3a32473c5df27bd2396472849d093e451a472d141094245aa471c49b1ef12386250849f23a1237e2a5841091bb23747cc84171f49237620d84191f1d197e32f865b0429236e121854d057d23662e586fc8c1b18348ea46638a9a198a46ad065083640e217ac2f5083620fa469c01d028112ce25986fc91a3188c92948cf8cf61a0437e48cd9de6106c77448cb87322c1a25cc057097123263c485ed0b1e22aa463cb81070232ca461c45b25a123066a5841b1c4522fe8db91f88753437420b83a891771344343489b812a024451d401b8036226c8b948b79e46106c77f48b594ca0e0c53848b3914e1bc421348b18d3e229a457c0830b3522b693c85ac9143195c34347338b261cca3a0c741114122ae44a85ec915307b41618623061a1e2410a48a78e161b42452d17122d2127c7be48a38412148c11481ba91271bc43748686830b06144498b7c830b0e3c1c68b9482ff06140bf81ba8e830e3c3a048a194720e64538489fa0aa0d4a44ec0412925226e20d9184912f44dc1738f6e912b134414e48938732336a448c4b1081d223e16f9030911b53c4057488b80f602ba444c0e101b606ea443c087004d1ca607e814083b7511c0ed8728910b0b9c8cf48838c460aea43cc87911063c3412590e49107093412c8eca89cf139c0ea436786ce090a278c54909e122061b3824490ff1a740b0480b80de202a43ec25710f7095479242cf8eba0b9c167912090f33a9c82582531fd521de0ab8026897312e46304875882e460a438c083087121be888955490db1f8453745d391ae174c79d485787ba215a1f9c2ab07e521ae0a5870107321404434d3bf26ae4b7a433c70d0a2214ba431c62d0a0e11ba04bc0970509021613b808490c315ac9a2485b803a048a429c17b0375214642888531f76126c7c94853891e12447ce4851ab563f22421c83d180a2fec2ec8c0890830b9caed483da97e33fc2ef8d1889df10dc21a85cb09dd20d60e083772d2a4cd2344c4d10d1120ce3258410901f1c44262967c901b0954395480ba55e00d4a1448078a8e14fc2d545838b06201a3fcc27704d11fde5358a3714f51fc635c92aa8fbb00741214319943a0c6451047cd849a17923e0c333065a2bea3d7c2e906020d3a352c6a5172915862b0803b07c91e5e19d8bea8eab002cb3d474d8d060d4a323c6470e0a261a3a3c54d0a7e17ba3a1c00b28c91c9e13094928df7122c34c86d28dcf0fa41f3800b25651b6630383b32da91b1e19d85a10e85079e70581e68d8b0b0c71182111b311abe4dc90791d76092c7ea46a5aafa2df21fcc7cd151e0de454843f386820fe4aab83110dd20fca34bc3472bf119aea17938a8c7b186c2b286b90b6e18f4414876d0f0e001a2abc7e1057d04e62ab813909790db60af86a90fc20db4042819326f9196632a86888c9b1764afe464b80ae51ba322c08f2579173e0af86a927fa12241b64085810a173c120463188d20a5a2ffc5f90bba)) (q (ReplayFast.packedGroup 6 0x21744a285911ba24d8c7884dd19ba221ea2c8d6610b2126464c88dd181ca586a6e6c0fd057537260fd828e922b162448a4dc79dca08747504d95a2c244fc20d88ea9b1f16ac2c587949b07139c0dd47958f2a423a2c8d48d081a51dc2c8831299eb181c6bb499f8caa104a4a5c99f0432252a4adccf512b6095c12690d499eb33d48334d77819e0a124f3c27704de0a3c1f9823f13ce08f2137c27704dd358e00a816124853506aa0926e9a7f2eb42f8489d81ca2272699cb110b422c4a698cb1f0bb62c8a692c24f1fc9348e07e82be9a3f1ef41214cf782c2192a621c36102c118fe14b828f01be0a1231cc0e512bd14c631f85310c712b46a2f86fc959f01e4193c27b2ab90c6e18d832715a20c84567432786720c9c6214cf59fde09448144cf3954e018c520479584321e52671c20f1e9d338684b902099bf490c9b24cd98f5220846644cd7ad922c4c19a8ad2897b4a4492b84bb097a164ca634cd5841e422a664c5db0c1d330e1ca85db0a9e4bb43074cb58b1216aa44bc897201d322e07e82bc86670ccc6454cb18f3a0afc29f95948d671acc65885a117072e0c65a838519ed2df6ac1887706d1279601289e518b90e261c48cdb072e2df214ec65705392bc69728af099672fa48d3429d85f20a72657cd03199a0e445c34a0fa3b23d2c8354635995e283c31a8cf087130e2c1c48b94969f2d3c2094557a9de155ca164c4f989e453c638490f98d6319462c8c2518da134c633487d99a234441c88b8a90f721ec487887c99631acc2d08cca995f510c5074cad99ae574a644c7890371243e12d890e92bf3a744af429d99120a725fac10f021a2a522e9c5d305c60b2488745d3a0820b347fe42cb8596174a5c1cccb17052bc657881ea969f4bf42a549ab835e26aa2abc53f0aad23f637c86ef0d0903f607e94e6918f2d3c4638bf490a349cc091475d8eba214424f88fc99531c44b664c3b9a3e30ec68e951f1951329e1a983490e22326e32b868497d71be4377868688a344ec2288beb08763b7a475cc070b423012474c8e911d611142258f90991307f407849b5936a3222648c5c7086505a6a41854d02d1139e27394d099172f0c19c8aa699132b5419c8c5a92d7040407e896b0571321e52d85a50b4231b2503d5c7140d2b862e3843886670ccc1968aaa86370ccc196831b15c12f7e16e8f4a940b52c45ef8a0498c32c2c6348109171526d6199832d15f9236638789b48b8f171c46c4c4b8b8e172c46749e983924d023e0c7c113d23162482c90506913126b328902988f004414e4c4187320e346314c2b8762195c3c44c298a76512a5fbd3770be12fae89d8eda917717a445d4af1807a2bc25f2cb4703712f8685390ad08863af25efd4b11f4e127491b4bd98dc64e4a5e9cb47124d26b64d68bee813b34345858c35194202746684bb38e22544a5d6c70b0da524261d88908910f148c4434b9b86720c845774b99ad3604525c2cf2102d63ef25c0c58f12cd2dee98a844e8b7f16fc4934b7186c2373415f4b5f994e2aba5aec65706b12d26a648cf2968f151429e85aa968b5ae467b49bf937e2f641938aaa960b474c7df84a124612bc601a80391d152ba681e910b0116478256ec58f0b2e0a72532c15313a1294e37886e90d09294608a969b287d28de37b86f30c560f3a331c6630df9286e247921c93bb277464b8327085d284e1c88cac94231c2c4904a0f96ea2ea41bc8b7e941b109c2014a098b4616945d94a079a02168467f4a05a3c2127c8ec4a018de225724ffd2fd133527f669285a11a4527ee29d967e93f334cc6708391173527de5cc8d310722337a3c2c54d0f091f5e90287d723a527d64fa89f72076110c75249f7887610fc75749f59d5240d4224905293e70b8c9c249ab8352062231ec2cd0c790cae37f832a813b071404e4541802215024bec97d168d24c649889aa92fb0e1c4be47cd8ad21f322a9c4fd0aa5097e1cc825e93e31c2497f498d8e1e26324c0c627130127be26b853d0872007429f848a933707b44cd4963837e258a195c32b1ba902762fd809c93db1c1497b45d58cc253122dfc5bf0ba90d66a9c835893bf0b841718f7e8fe747448eb849f1f291e5e3cb8c97065233ba3b5c76b0fe5204e40989de93d70b8c166900693d30ce45694311862254e411448fd892623f48e749e78a8a0054963433b86760ce459449e599e20e5c5bf49e38c52537c95843d3aa720f4a4f0c621097d277e57e832115c9277619c832115d1276e158836893b307141c589d889070adc24182b893b31c0c9c749d7a336087481448598e063d0442c49d58dfe18bc33649d386ee32fa405c4451015274604082448ebb326c3ae8cc8939f2d8462c839118e106de0db84c28cbb197437e49b797aa26dc5e149c997da31024d5c9ab16922fe24e3c0830869271692192c6935f26bc555491d82aa2472052c13d014926fe19c8321155126f60e083be93730e145f0407186ee01c24dbc391168926d634e86fc936750bc3a849b18232046c01349af957a0e44545491d836607540a9891c935b30241c88b4a93570e2c1c48b52934f08641098fd492ff25fc4d2c21f043240b24d1c4a1093245da4d0c2c304260b0c1078d94933f406410e9160933b26745fb83391575267619d833f155517862f081ea93370b0c9904999a8ee50bc9f8840c90e7) (q (ReplayFast.packedGroup 6 0x2b8c0318a608c8730a4775820908261b7410786428ce313dc17787550ba20c5c1a896bb1dca367466d836b06d21bc40d783151bea27e44fb87050b42183c40f88392c8a19c435d8d2a89ef140c28284f7176137d66fb966108d23bac03480671bea05c450a4eeb89c632ba6abc2f305de3b7c13187e11aae0d44a2e84c50f0a4c6c66dcd9d07f201a466d4d5784c61f841798edf0686355c77584c69b3b3674745c21d1d153bae17b8df7299a50bc14487f71b3a281c2828a0909c5355e17787551db6098c3f084a905ee53346ab4cdb8d4a141c4e9c9d319b5355e61492c705121fdc00d965109c7140c2828b9485e70bbc27182f306a25174262882f16fb3ba410e8ddc8ac730a420942f389c60bbc3aa82c11dbe0044131824705e60d0c77283fd2d763774359835516fa00a4774856303d6355c3af87872cea442424a911a9dd341bc82e903a9aaf44946ab92229dcb0ec407d9325090e151c17b92c704fe14a40fc44e385de1d5476f84e328ba30a41048fdc89c7098c3f08edf0686138c1fe86b32d76377691b91d9092a487a1fec3fd23491fde1fc806900c61fda271c3b105de1d5407d8ee50dd21bcc35084e31236504417b8c291bba4b1a772c2ef07621d546148785263612ac17b92c704fe14a437e4edf8e1a1b4c34e8edf14de1d7417481209dbf1c34369869d0bd2004412e82631dbe1bd4379834906a6048497a875d052a37ec26295749dbf1c34369869d0d3e17a4008825d0d32179c13182ef264a3b9450d8edf0f7a10e276fc7550de61bc476f4ee58e1a1b4c34c869d05de4c9434f85e90022097437986f104c632ac3de875529de3b7e4ca835128ba131476f8597081e11a4770cba705293b7e92b82031bbb0a246ee49958f7a1bd41a192f5052a074406f927302c226525b6c443089245d250dca1b09362db250dca1b23ad3306142829494eb349c66e837919810a86585806314e9076e15081da9dbb467c24d91788403004410081fd0a465a9c14a4edb8f0a4c6a76bd0a90df518963f08a6f06d60da431294de8227044c7c34ed58b42183a766d1d91e5210fc9054ecb8b424ae2763c15509d93b06a2689809d6f541caf586352ba93abe820820f21653ab61028911040658442c989810a8e247400580172b953aa6174886d0eb92ebe7ee8baf1ce2126c7eb44e7a85e081448896110b2606bc0d884e709853a9e090875c9d1b3a345374e9b83224c3c82c4e998f0a4c92746c7e1256127ae00d8e6d0db911ce4f584729d17123c8114981840a24444c0899a9173123c81b8e708d4722e41b5836902421a8ca6f875c9d13048498793ba9ce341cc10b8fe29cdb0b24171821d224d123e24d848f20c534e65d3846a999f07bc7604c7b9e920b948394c2780c629f2323cc2718f631fc69c83ab0bf6191a65ed54512652ebe9c28baf199e334c65e80f30d7605c43b18e698f3e0e82732c193059527ae4f5906f0592449272dce5b184739941668c229ccb448416490689cb7467c87f82d1205125ae37886f70df21972438c5c310e10aee4b582ba974f33d492b8c8496db12448e3486d90da50ca51ecba7174a2db45ab877b1479395e8158f3b02da3a8a646ca6f05dd314e2d091ca8657070c1954b6596ca32341c28c5299d3051444182ca95ff087c75845cb8b964b1219dc33b19d20cfc57f488d830222326d8c20513361a7c43fc1ed0586081410189111336005400b887e99ef086410f906a986352149998fb7092a3e625a7d601237210648f0436781020d9a3eec5cd06c61f743ce48f38c621032477c8ef11e630c47834a87969e005400b8cf6950b50cc3548a6e94bb03e4a3542a7854e46c2465c8cb14ba2a42465c38d11950c6618c88fa918b22fc47f844d089623124d6c40d081e15146d8489baaee1644262885c830b06144d6466f947a2a142808a868baf175c33742a791360a9a523c4ab148d390645f83a9049a1b724cfc653133d388ea7291710d7645a252ec38f154528e61b18dd6939f171c94e40cd827a0332497c4a92aed248e4978c1c80eb01d449140cd819a563a472ca5d2b3a28e21c4c389139d238e4728f7111c63dfa4acd42112b24e42337c66f2285386603f81ba8983130470c8449089645a270ccee7088e3b8a538d3d70fc25852534cef11dd245fc226917a916b22d41c78a7106ea29a249dc93b2921383e58b937f1581382e8a1821d2021381e05480a307a52786a7880ac898345148a0844d1db50c3e187831a842b130410a854313c1374e2b48dd303d533beadb842f067e33ba6fdc62109092bfe19d8afe9beb28545108a2d056a28ca4c8c991067e0fe26f5cffd058e41026cad19f22f212548c84ccba1ea40441689146983b0bac6fa82f090eb21d48bc4b8382320bb249ec00b08250fe61fc893d160e0ddc57c499199962e0a219c43313222f4c345499188664d8c9798991133a16bc6ca44338866252a5f8c90317af005c6b144dd8b463072219d43b0b5e1c444c892f3168e0a5cae084692aea039421984dd0b5a2d7a26ed15517ad10ce388945924f210dc219863f002a13746244bd797f62fc46088aaf18162f5c4f84dd18d72306a4c8c9910d162f4c6e84c9d81ca37525cdcb9b19393776642846a9bb7376c04a80911479376e5cb808d14f9375e2e686aa9bab061c0584991ac364bcc23485af1322) (ReplayFast.packedGroup 6 0xa404e8349062a4bd4a2f829508ce034c068804f19f634346688d0b1a0a134c61a40d193d6022a027c90f08e623940278e8a813b1314332870d0da631540c881cd031e03dc37d930f02c6004416083430236148c0ff829501a611a4068809d0116495c61d817393ea3f74017821d15d2561c7a540d181a6058c068808b24ae05267ee88e5043a22e2068c04f1b3a0ff2045c8ff0dba2d3c1d4806d0ada1caa027cb7d11ca08744fa8fed091e32e41ab8ffc80530d4c1a8811b04020c52012c263004a50dc014805d0e1a1b4c14f852f2aea1bcc027405dad761c4433c852f035a3222014c025286e329c012821504c6099c01482e9008a0174a1b82630e220d0c529868511fa05142979575175a194c0d381ab052a0dbc045828480bb50dc1a8814906020ab438686d32aea1bcc0ed402985de0094a1b82630eaa00a43888a5311fa051429795751892013e0d58cc08053098c012805d286e08541a880290c6a013a02ec36b06d21ba40d3852e809f4664abd8d111716142467d4029a86e004413185e90e1a1b4caba825d25ea0a52012d4cd004a0854131826700ba0f0414683c3050e00a4068804f0fc205ca271ca9b1fb905ce1d6819d09c60d144c08fdd00d205ca271c34f06023f740b980650cdd013e1d684e3068a013a271c2b72a460ae407e84652a89013e1a783012baa013c5b18b7506fe2ea2068c3ad002217a44c686d30de21bcc34c825d28d6497c6458597003a0342014c3ad068238a417480291d5a28f4203cfdd1536575202ec025042a01741fc89e506920c04aea43f98022098c2f4870d0da61bc437986f50d32097434f946b24be165c00b826d06a60bce262840e84db11a40f9ccf50529076e04b829481174a64658405d8a5214ac02e8267004a0ba410a82630ba205241a181db0c6a0ebc3f082b101160a54614846b174e33d42ab80151d3d022e144846913023f7454d808b16ad076e0ed82a100364b54aea41db851230a410295d482930ba475b835080bb009410a826304ce17442f4870d0da61a7434f801104ba1bcc378805d0a561bd43788343098a4ce400b80fd07f2037c9e2405d85d2011418b835106020ab42cb8097054a11a4aea8c2d00ba3f74045816f02e223d2045cb7f174a2e5c5ce84d3174501766868cd1171617ec5cf4025842a099c012828d050e533402e812105962964031819c80bb0d0471482ef147a1d5410195d5009f3f740b88898805300442f4898d0da61bc437982f304b9009610a8267048e174418b84070052048491e82cb18ba31fc5b18c81004a395c0e0821d2c0e1b943718c2110b2296c0458683220500a6a6682ef0eaa1ef41608407042a098c1338247009e1f84312836b06d249dc37981b101ee047c014805d068613140ed814902e6264a0edc66510fa076c61485eb0872104c2ad846711fe1b741d4846b02e201b4069872a83b73f7492b86dd169e506c045861922350176131804f06d60da40d786f10c4a1f841608407042a099c123835112ba131c261942f04da0a2402e866f00ce05ce6888b8b0a02342a02ec05d043a27d44fe405d9d9a283a027c2ef0eaa041c2038215048e0c5c31a804f0686131402e81498ac6006a02ec6351942264c6888d0d19a232ec4e18b0b171604b4a6c81490d2a09cc031805d00c214240f981db02e5013e10a8267009e0d420b2c6212635013e2e884e3098e013c09f866109860bdcb1088cd04da16040b28b6d140d05968c5910322fa05948164581a2f6106c8d044e38ba2131c02784a90035013e6878d0d19a22c2c2d086c70dca013a203c21504c617a438686d326561a742038121059631745b18c7318a231f41bb84ff299a264a203c70d0da61a74008825d0dea1bc499582ef0f7a1d544ca8ae106a2517426283f9051234e21fcc295040611a42078adc842b098c10a840707f20d047544407842a50dca66828707860a341e0826304ce091c20384e302421a8c3ae82cb140a1604089867100360f5caea458196ca168ca0344e3a86e0ed41d682c1068238a475685810fc218947ee88e509c6282428384fb167a018c54445818ef63f742c084e291cb58c44dd4581abaa22e40348067041e571410e8581143d21fe10e8449074d1dee26384a91fba138c5a788ff00361aec0b88bb516b228fc5db877b16dd138e2718bae880f0854a1b94cd050e0f0c14683c1002217a44c686d30de21bcc34c825d0d3a0bcc090875d0596281424284c5190d0bce1a08e2910fe165c152c4c7080e11aa10ac2631dbe085415282f31d1a190e50d8caa85e70ba475482ab130a0d0c17992c127150a9615283f99d1a3a9a152c2e91d520aacaf58343299a281435995d4842b3b7c1318267042a0a941a987110a5e55d409081a7052a31bc94683f900c62392152c121008a1d7416586250e9a1d740088a0506a619ec26283490c86044c338801b07ae0c540da82a5131d19c6638850716c1190e62f85a3189d0bce1798edd0d6619c2179d1990d6648aa10ac2ef1dbe004413182f30c86286c76e8625042a1acc2d78671a462126c8e94643802232ac8cc86250c860856388852f035206b476d8655042a1a144039324842b195424086850f120e8c2b882148c871acc2d7922a85e70bbc3aa8edf04c60bcc6ab867106861314341882f0c8636724fcd037208126ee4dd91ca93ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2df410e88e485af045416b49f9811e292a4fac5c52a7e4e524f5cd7301624ebc15f49e58fba1bf2149c3b30525277eaf7834c93a730c410e8cac938729bc242848b05ee09f407f490f9796243c5e847d18c0e033c3e8497d8b8a4e54a928dcd2a7d0e064be8c4d07022f0a238c70d0a2211c24ddc08d178d24de0488a3485070a0ca92487190e23864a774929807e35cc09146438c8624a44fa4897a492493c49b818e8cb7151c32d954085af2024a77860705ae35da447c5210ea10bb60f682c305d90b664dd897285af005410442d5912e0b5416b888f1e750b5e16c82d71e99225e44b89df20420b9479c496b8dd625aa4ddce0b0892371a442c23120b10b6e8078b6722510b5616d82d505ba3e32432c7050c151c8e442886527fe3d121fecfd90e460ff24d9c21d217126669b18024932b003c0218ba0910b3e14442902893274054012472ba4ae3214395498f89f634b2278c82f02aa13c2140c28104051c1e383834c90db127c43644ab895a12ac6c149899f020b9c8c04985875e0ada494c2e3059224a24c0c1cd031119be337801a92eb430420d90aa86d70aac500836a92e32f5c963495d85ee266245cc8b90321248608d82270305123624681aa923b140c2828b68921f168461849099d2a05b40b88f8891fb046c4c448f5890a113a1b7c62106dd23360e6818f261e274245cc12301ee063a43fc0a30152009a43ec1ed05862e0a278d31b105e151c278486d89363e0242dcf8d093a46020d5c1b10356062242cc303060a1f4604e81d503751dee10e877a86fb501c1be958d17290df61cb837d197d1a9635289d30fa2284a30fc7050b42187c33647d186aa0e14352477b85c617d610790cc897b12f42fa472ba85e080cb08805108cd190e8638ed302e610fc32182d121f91a9e164911e8b53006435340c9819216a2363c20f21310f7e37683de8d470a341a9467181fa1e72335c6eb141517aeaba846a879f1c1c1a7426da4ae3f7210ac485262a25d4a7d4025879e09b43358215004a17ac3388be518520f3c2b14671802217a42f386cd12421344aa3803312cd19be5a782e30db919ae14383488cbf416c24a90688c8725c477b4619abaa39b473882cd2012085c7e845eb879e09b41a745578ae232d21e7c3cf050e08541368025002217ac2ab8711194e30ac0dc45eb8c860f3e10a85eb068a16bc1e789b31e210f3e13682150bd60d142d7802504ce0f3c09085ab0a261f9ca77951b241248c48eb8f27087e281a1e7c5eb051a009410a846b04c609b430c83450b5e0f0c1e08011079e546c918919f20d2219464343cf876217a42f386cb0a22197c4848465079e2eac31583010ea117ae012866b076217aa335c21504da329a2f5c5710b5e551c5a3865712ce17aa323c4c506a5190e143826d06a518662ea86252521181617082e31f3916ae006885a8b030bdc7468df684db009413683ad07820f0c1438341068e16bc10a85810ea1165e841820f1ff9160610296111d5a164c4b3448f9012123c2cd44b58b0e259a247cc550f790dbe99284d9096a0592136c025042a0dbc14a83b30022098c23580cf19ea149c13683430aae2e9c61485c3274239321b7c02506de0d0c10a80110512123c5f28c290ac708143a845578bd2179c365870b1422134430285aa891f17a42f386cb0e16163c490803325c1021e043822687fb083c85b436f842a0dbc1fcc5af0ea10dbe136802486af0bbc436844e84db07b4161801106a257ac18483070a4e14941ab8c2906de05f413681ba86df07b416187550a324b1c13f827d0dfa13840dd435783da0b0c28b89670eaa577a195cb091a02340c539832b193d0bfe174870706a10a9692b8207121109b628a848d052908562908024840300442f481ff84ba1b4a0b9d02321f60b448c041498c4e4f5a04ec1bb06ca322a02ec2290629016e0b58f2880530bfc5014025804a00a4a1b87e700ba329c012802927de1bac3f3805d27ee50dc13381cd031e0544987924f18aa064400882e90236148c1a8831503f619ac41794ef13ae190c3e88a74805353341338025032207340c780f702a231541238029051a0a1c02d8665068a591c2628e89024620bc005820329de05240ce8173013a309a0d6c06514f905ce0b98c7280b700a414383c3051a099c0128191039a063c07b8151261e31540d681ff069e048c00582010f0a53bc10a8e9b033a0bdc613809d1902016c3498c7c842b064462a8785264a0522100c9ff258d07fe0c8818f036600441a0811b1d5a148c0edc4c7019a11aa027c04f1dd106b601483c3051a099c0128191039a063c07b924f18aa00442f486d30df61bc412e82a501a3130c263409d88e627d4736887f1da5016e3238a5a809f123c4fc402984ce00940c881cd0052013c17487851d35013e0148267004a06440e6818f01ee493c62a8011009e1c4433d805b0692048c18a800b18521e14963827f1239016e26287110052009413381cd031e06cc9879249249e31540c8801104c6046c291809d04da016cb1992fd081902761a18267004a19ec3888029039a063c0d98ead04fe1e1448e404f86a60d4408d8523098e0bdc02c8e991bed00a60128267039a063c0c882630ba217a42f3924d00520ba41fc402980221c34369825d0de61bc462a8191039a063c07b86fb261e49249278163048e) (ReplayFast.packedGroup 6 0x263406786628973266425c48db8612081225cc4bd0be227ec235870d052e0d040e99437052211c43658607019e0b5c37e8467174e12e40dd8b9705dd12f625e8267097a00fc4468dd5111606d4058846b0be227ec3f383df11d522deabd88b704aa235225ec8db132625041a08e29286e0a442f8874713f6145c80a846b0c0e11c44b3932505ae12f44898919054e22624a0c993052d2466abd88b71bb6095432f491392260a9c4768bfe922725d44898aaf00ca2922489c2170fad23de5d3829091b7264c47b88db08e20a5c1a0829108d62e9c4fd82d691ef14a4290852b132617149ee88db0da61a7c68f48db932617c2447c8f711c916a65c480bd16a912ce259888f01ca16a41a0828f291e05540c882c108d2145c292852125a2236c177895f060a09ec4dc48db81a613745e045a9896603940e4835105160f0c23485a8911f12cc0e480a7051206444f4948f13560a341a882ef060a09a4780852501011ace21f90b08777210c4a7425384a60eea259c1d112260d0438a80df0966163c31b86638ce20bba259c91306821acc25944e38a4238c42548b9e8967037c0728715051611a40e882ef197a03f476082bf0cc612cc271895f16de236c1b1891889c7138caea46639086432a259c28b0e2a0bbc2348cbd01be074407e82bf1d820394aea84b309c7223c2718e3716a512ce06f80e508d207444af8a3506c6198c259887a92270d444a086d70a42244a4a0c6b306a20bbcaf582ab12822f44aea4941abaa24e403489ae922757ac3a846b3851a0d44072891305120bbcaf5950704d20ab4181830501be039c78081bb01022da4294874f0a4a2f0c359957a92270bbc14480e504d2037c073828d06a2541c18181bb128227422ffc21d15ed11cea17895c82e7006c2ff8931122611cc0b9849b12f11d265ee8b4d18222abc609812d037a1c143a44c2b8bf656c2613c5cd04812e7e5fd8c0d18262e7c6084b85984e4f8c5c24c279f0a3bbc0b69198974713f469d8ba29313262481145ff8bfe2f12610c0570281303e69e94c0922730145fe891317dd2f069178bc11e45302e4d5955b13564f6247cc30311f12fe617b813f11f323e40dd45ff98b231945698c6d18ce07142ff4b7196e22f12473c8e71a6112ce259956d07cd198e46983270cc60902259c52909652b8e3ae8521089d28e6256878c9373188c51c86fc8d8726e45fc413599462c3409a8ae289a316bc5a386c30ae257445f284d112cd2fb663f8c810bb231ca498cbff19a232ec1ba893097d74c94aa281f88b5332f42d44009841623a425080088cbf197c81c4bd78dc219b25e8cb73030a2f3e34f8bcd8e1a1b425e0cbc120c92f2e4a193cd2be51b265a58c0517de1b245fe4bc98a96104a498cd0d19a22e944984bc38d4a57525e0c80b24091ace36b86b2809f08640274bbf84322bda440cd150b42344a1d3cecd2b0e0e9a040c08103aa17344404a0994122e4c2d08b908d671acc50286349773487c78e844d24492ede7ad90bd092e42ba5dad6c7253d2e2e5d28cd11a1a2e2c682838d122524c64898d048adf15bc96d438192620b2c9958380976355b4aa34bafa2820dc47bc4083810610da4b9ccf712e52e9667d8bff0bba34325cfc59f11c92e7621b8e3091b7020407e836111b52e5e07e83610f3923e6040836111f2322a4dbc0fd172d1bbe3778c789317092412b90e0926324c44c589b6972f3734aa2888290f33b2420b887891d752d423344dd91d6169426e4b958dba0ea412588fe9707175c36e82dd169d271e0f786ae89bf137c4e34b7f92a2082c1718af696fb1e3c1428cf52aed25464a8949496eb2dd47818f2f088e3ca25bacb7523be112491a4b75889a112c8ec4b7197922f345df951f17712dbe36e88ff04aa006a5b6c957083221e25b4c08118852d9697085ae96c73ca483592351016482a0ffc5750be227ec0ff4b5d84b63ac24a1c95f04de250a5acc57509a92d5e6078c1317f630445f98c0a946b06ec07e8a3495d3462c8d3902d10163bca169d151060a5a6a004c2d30011093612690d295bb3f7444c844d2195174e21e8fd882734e2c09c4293875a0a4a0b9c5d302e5262e620898a953739943ae4985871e4e4a441c98511052a265e48bc717722f3ca908bc0911b02c401f888c89df13bc2764a7da8b62a42539c493227921de8a382d121e91bfe37f86be86d30da46c9887692ef09144e8807d12ed29c61078f5491cb23946ee4a3f83624f1a505ca3f141643cc1d7862294c30c7c22848878322492408c88869497010caf648bb8bce1b3445d486f90de1d0a51fd3d505a91236008848c947b49e45384a3581022dc250dc34316b9202e12c880a8c7b094431e4387870e2fb2140c0510501236638896628e070eb446c43bd8e060ef2509c267198927a605389e885071724141495389ea040a42bc5f910ad228e0ef88a2841b1c14106490797d6254a454c657120d078e0f188a88027004400949d9865e2762279c15f09e5283e8ac915322d645046178ee292f3283c77b490f92f2243a278c4f10a7e4c6a507d0db049640c2505c2d5294a43ca043c1af036a021a500c9ff02e205bc74344999d263cb424c8f1a8a47148c0c74387870e0dec1ca8cb693ff3dbc898816d1db1052607c8148856f49148a34149a94a052415b497b92f6095469249fd809e)) (q (ReplayFast.packedGroup 6 0x1ab436b83df0da61a1c99486f5053e297418790f304ce11445078c73248a4b7203bc5172652009436b4029811600a407a807701ca145c066835280ef03d423487e700520c5c0459329297214ac3868517098a1a0ca2885ab251e20bc20786d70da617443ab87470dea416403b80cd02e627f45f340f581ea06bc04587e70a56145c494818e81eb022ca28892901ea145c994829329721c341fa86f30d32297499286d70d361bcc49385170fce49244fd846b08ce104c26281ad0c86321c1d341ad940e594447281ad163103d61d7888d276100a6045870d0a2e00a40db86d30dea01da014c7e7011603d41e2870d0a2e0f7c36986f50d3e29747fc80292652131c03b929f14c100a652d8c5b15aa31d4632859f005106de04580930e8e4ec482c80f50fce5b0c049874701ea0f1404593292972145c18f932509cd03d6049808b0fce14ac28b870d0cd603d40d9818f01ca24a207ac789124e1a1a03bc07724ca24a4052c0f51111022e28b86d7014a1f9c295851716ee0aa404581b7098e1f9a0dbcbad11261a6c493408b8022046c3f3852b0a2e2ddc16093290e1a058c18b82e90ac61b5c1ef86d32792034c234835b13f61bd434d84c7081a198cb23834311fa00543ab81b701ca022a0dbc9fd1261022e5b7808a814b1f9c295851716ee004408d870d098a0f7c0db82e90ac61b4c9e4835b0dea1a6c05281bb00ee24ac0608666836f1f9c26294b90a56145c5bb82a90022046c99483c5081211a41ad864d110e22dc4fd932f0af21be40db4579814a4f640dd807702a21d5c4758579172a324a475c4e70bae11445fd8cb906ea3332052c011014922de00887e70a56145c9d586ef09860296052924e910f1f9c295851716ee00441ad846909624f6436b864d10b31d1c60e44098a2e0f7c3f38011023614ac5bb846b0192119c25884090a461c3e149888c8c9b16446fb45638a2e12e436b42a98e1a145c76b422b8ac60aa41d98575045610cc25c864d0a7e17c4235870f03a6181c067886705761b6409082cb089e1fd652c806718d11d264fc8c0c8af7428c7ea82d12101158e115829685530a44115c4330be215ec2b882a926ee1954385834314a6158c07380e50c9a15d42ad853b0ba211a4433840d0ea20a3c1359459062e0b041e8873317e21d541aa822b06ae22dc5c542a98be25164073857b0b1e158c2b883510ea20c244b382a88ac715ec2b8853b08660d0414585628d631fd44be457b8ae215ec2f886cd08661d241d6864d0aea14f429d80e501be039c14582f30d620d3c3fa88590b724b1c4e2953f0596005c6b18a5b09b6243a42cc5710ea11fd647c89f48d6310cc2b8857b0be21b343a4828b0a761ac42b147af930e2f12179c3ad05e649f23a4c35319360d222bdc4330e9219342ba857101ca03345c2857b0e4622dc5b047498ae210cc1a983490cae2fda333c28f06a60d4431f811b03f6221a326c7e70be1011608d80448577216415d45b98a7e14ec96c457b83222e1414d44e7a25644b48988667225110d6b32892c87f31364a6843bf86720efa19ec5f90c9900a619e802885372a2c0348b4a819b0bcc0e783ad0d4e2142060c2f3002215ec1ad828b039e0eb406080a102a2063c0dd813f122210d429083f881830bcc008857b06b60a341e1828b039e0eb414d8227030606ec0bd81550b72048c1a084e7018203342d78beb0f5e137437392d1074e2e7a2bdc1cf075a15ea353d249024116e617981cf075a0d1c091857b81be49ca271c2f3039e0eb44284435868e048a208c7e702410bce01f800d001610d4179828b285e0a342088c27130e155c4af4411851650bc14683c3075a2f2446f846116ca1bf4aea866117950bce2dc857b007e10d41468043001a002ca668469082214ec2a282f30bde10dc27145b9886a002c234840e8af70a2c21a942f00161d44234875a886b00fc145800f001615ec21a85b9068e0d1410181410fea1d44403812118aa122a2dcc57b086a00fc0d7828d0516010c006800b0b5e23ac1a0830706061a9c2dc8986886b15ec3a484c70af61d2423494cd027e10d23a4d4cd001e002c1a2880f028115ee234828d007e0a2c006857b0b5e53345a38807068e0d14b1a824124a61d2472d8b708e930a345e9895e8af70a3401f828b008600340058749122623ac1a086a70af61ebe44c95d5130e096c9e690ca8af70a3401f828b001a002c2bd92c713f6257a353c4dd0ea2466c8328f110f5e1a9c5e249138e920a2c005834511d7080c3a847498e920a341e1803f0516003400588eb068e0d1410195d517960a340e783ad01be2dc44db861891d7131c3a4c3c3007e0a2c00783ad098a10d41a08df7024231545f54435851a00fc1458043001a002c083831704060d3caea811b1796137447585210e9210d41d348eb851a13741a7811b001600fc1458203020e0c5c23885f10e92148456e422f8b6e08ba187c30f12d91fb63f68d451ab9150eb5b96570ae24cbc2a19690912b4b2c9d146c9889610f478446638ae2225499741798b1205e225ec51327dd12e625c8999052512e625e8bd3097112f625c943b00490ea605885f10e8e1c3428b852b07be19ac9b6895905de27ac1a0829684571b2447f83a90dba2bc411544b993320a4425c860708d512e625c8521097a266414b8291068214a429585f108d6) (ReplayFast.packedGroup 6 0x93c05c4049809201a459f4049851a03942d780690b4a2c7c55c88d1012a2a7c01385f116821bd40ce862d0a060122468cb1f1196009c54f819d0a0a483479148cb8be21bd479748b7986e01a45644253a59a4bac70e81ed04a2094a44dc3470e6d225e1a28942911b0d1c1a085af128522264f38fd28357064427a948f02aa06ac6059341004e17c44af82cb1511218616081cf075a214416546138e0a184a36dc6db17ad20a640c92a48fbb021407b886110524ca43ee4829889a03dc41481a323e605a48f64861834647ea414cdd901ee068c8c247dd83463e92042c0851d6105a64f79261001a003c0b444a38ad21fa43ef8767105221840f5407f80fe032421b4085912e03dc0d18f0b0ba2012c1f683e907ce3cc478e800d001e14f429f89ef05ce10dc98a8f2908aa128c3ee8805010a22623eec75f0ec61c6440c84050a6a4ab2042c247010a255a07bc0f7088a222444687dc912f4ca474a488d8a423c8a444c0f7087a4e1c3ee852123a5221e052952e90c3177caeb47dd81ee111421e844123b24e1c79440f781ee3c4c226920b0a42481207bd205270e470422385212415029607b80a528c11c9e07287268deb239c9f040ab815623422b0c49d0ac118162e48604877f07141df409d8dea027239fc6e90fb90bee6fe82fa88171bdc205405180a21cfa0abc15713b5214e0c08dfd10a520ae1608ce88ffb0c5c44d429d87620a72152c3b11385077e0ef82a48c4f291c48d409d8c4e02723eec6f30fb91fd646589ae8fcf144c2e746ef80864972358c7050e02346a0dfc1bd037e0704510449989321ac43ab84931e3d1ac6248849f1d1d1a5e7a386971e9a124c83146978922127c7a145c5852e0996132826309ab08ac26a426584c61bbc34b82650b8a24ac13b828b01860ecc35881d10a4211a45ac89271fba224444c95d516e605c45b7829a8d2f1a5c34f870d2acd1bbe13185f104c61bba3c4ca0113fe3b8c0b58f788ddf14849ca898d051d1ac6013869784c617c22dfc0250be104b6b28828d039e0eb45fd85f10e8e27ecafc828b0b7e04b46328697279a02fc35846978dde0e4c1bd8b87275e32e2096ccff051630cc2fd95f9062e2c2434b83411a02281c64f893f040a19240968fdf213e0924ad146ef8f12091c3774789aca20eb412389fb0be257e414585bf2a76281c3c48345040a1aba3c4c93f068a281a2b0c43b0ac10c961a3829486470c8c192454da50e135c2a681f7091651ec07f47579f863d3410e8fcd299a08647bf42a784ce1bba03bc5f108d601dc153471b804e17c228bcddf2516145a37cc2c106a51bbe2f8802714250b16162829e8dab170c26b948324d2007424581f90a7e1b34a1646d380961c6ca0e4419a3d2106490c45a7888a3eaa25ac5712a6a169c25a8c288d431e3c67a962916f9199e51b84668cc722d452642b78cc60adc8b546638cc6456424a91408cc74914248913c8cb7061c36b46439cfa1ae473c46239c4644dc89886b7226917b601b8c82870f15c420185ed0b4d0e0e00a848f0eb612ea1bac1d107f255d2141c3870506318c5ea837518ad0a0e35689c907060e3c626407d80fa0a0c61392e08bdb19f433b85ec8c0b09ec3044579841e41ea2b1c30909060a2c1a8454391fa25ba060c3ad0182302a15dc6230575148e291825904ae3aea291d0a104aa3b0a28bc0350496511a261c1bd03822aaa253c5030ed10abe157865a886b1bdc37886eb0016003c21a448f91a6527a241c6f10dd6266c46d44518cf6131a205c6eb060a220a1fac42126924b2c4f64377878a102c1bb83f515f9102e1fa8af48813148436b43f5878a0ea41bb806919710f165c3806915290ea6666806915f9086e27f821a86b71284430431389524c52187c58901f6504425484870a7e1a84b4c846125050a7e187829f224d0c3e10e900c8553195c213429fa01a086487c94cd22410a4e26b811484034ac46fb848283b7381c9278312836f195c703924f018906ce25f80110ab226aa0d6d50111e905ce3028988813f027c253409387ce0fa429d893c804f009c049414f8ae6077204fc09f1316325412482570876439a07ac51d0a3634a2045c069154d009e28b8027032203942358077804e145c0c88267004e1f9c2958517031a053c0a981b30362064463b846900ee52e4386874707be07e43ae808b19160b2c3fa408b87520bc203bc0270fce14ac28b85c3249a0632013c02700ee170c92687e70a56145c045882a81a328e40dd408b804e01dc23480e5091d01de3f380270a56145c03b846925a203940c74077804e1f9c295870d0a2e4afc37786d52756273c34d924d031d00a63fe83e4804f00a401382670125009e28b86d700521f9c28b852b031e053c154808b00ee009c92784c70a863f4a013c0290bd2179c28b87e70a56063c0a782a90366493c04580110e1a009c00584c712d6130ca398ad0804f1f9c28b852b031e053c091808b005200443f3852b0a2e2ddc08d82a9004e493c291809301ea016433580d081eb145c3f3852b0022148c38680cd098e102c100402780521f9c295851716ee046c0458011014e028c43e81db004d022e01480770fce14ac38685170cd6022c08d86d7084e1b4c100829f0d3e16240668e0712450336008889681171f9c2958517251e52e4262882f005219ac03b83c50e1a))) (q (q (ReplayFast.packedGroup 6 0x176467642c3806601044f0428ba88a09a20f3c1cb069100ce01981e705860fa414542c3a82a0a2c1d783b107ce14fc4ca41bf837e53cc53e428b851600cca2c802503cd0a2ea2c82470066352c161828b0c2e1dbc01e8dfd1aa635a46a68d6d1ae209a4171857d0c36088c4398c1e8517091c0198d4b075e0ecc0449211287e1fb41458e791b763a04712841b13e50a2e6a580890fda00dc14582f30d8a0b0c17182171cf90bce6a580890fda36a49c2876111824a9c179841b1ca50bce1618b5b042e190a145cdb51b4a36646df841b0b6a1fc2019c9a1299a00ca138cd8d19bd09be2c58d4084bf520434642538e1226f2096c12d2b7d086e10d8f8b1d2e05c47e3424f80da17b2126d65100ce01a45124225888a0892120cb99261908fe2d784b2844b096c2da806f25d2205cb5940ed894203b210dc21b02de05ac795421b9dea05b48d1405b80b605bc0b68ef280b7016c8d0420182d63cac35c8f2c83df23bc0b589a3232d047608e844e83cb1fcc470849d245903b62b580ed0c3635e20e7d6551475001e35c85650b6e1794408876d0f0e186c00341bd8796160a0d5d4cd1f0906861838910825b04b412b824c825b49ac7f4412b8bfe03da08bc81b01834b343c89162817322244aa40498172012439b80df09c604ac060828b075a073c024871308d2037c1a289b701ca0a34165812d112e06ac1a2871305160a340e78117040a36c4201412d901e2dc208bc0e5051a045c045412b85160eb40e780490e2611a41a2828d168e2ec4a668679025608fc120836d003a07e41c1412b81ca037c0248713299a0a2c1d681cf08d20d144db81a124de0a34060808b12be1abc9b18557041e4112060c28b075a073c024871308d2037c1a289b701ca0a34095926f018204b40d0c4e3059504b65e28c25138e3112060c049025619e4a668b4705160eb40e7871308d2037c1a289b701ca0a34132823f048218dc1b68383091e11b406082f305962f146368c7118d621ac5b0412b85160eb40e780490e2611a406f8345136e0394146812b04ca09bc4a18619178904ae14583ad039e0124389846901be0d144db80e5051a04ac1028203001621845e289fb112d04ae30c87ae822f225c13289868173226c024c46901ca0a2c14685af009202e408b812b025a06840de85dd0c1e209440d87db259a01a459480bd274a260c0f292a116762cdc2f8960515da198438141bd80d22c820d0c04908d202e408b812b025a17ec1458613103e209440d87930fb64b34034916303422c5c7078ae517e638741f78b1b044608946fb862515e9068602484690b5e02e408b812b025a17ec309881b259a207c3c9916301ca01a440e882d104a1f6c41c87050e2a0a342ee81bd0be2232c0d081e515ce2cac2118ad7072a469a0f2c81b259a20943ed937f1c3a0fbc1118b6c8343025454b8aa3274638749758443049e2b6c0d041bd809204ac2ee80b9022e11a409685fb0c2601a440d92cd104a1f4c3ed81bd012a53e40ce41bd804e2a5c9d193a51c3a107c54e82250a221b7c547412d851606f40968069158506f60348aca825b039414589ed104a1f4c0348ac10bba04b4546809529f22b12096c027159a115c62a8ac6825702e4145828d025601a4552412b817211a4146812b00d22ac2095c0b900920a3409587d5103627b4096412b825604b60348aba82574dfc1f78983017a27b4909881b03da07bc9668e1d044601a45548ab52da2160208bc0b90b46012205cc4690092045c0958a07051a137405c828b0b4230e40968a5b03ca0e4c98f8775028f4b3410b92ea825b045c024828d09ba039450385dd017211a409580950516168461c821b110204b40a384710be1051e4468ee6825b087c08bc0490e2a03942d7846905160a340968117062e09c2096c12d19f22fec6198d0113da094c40d412d81ee177420f8c0717fa2ef444a89ec822f02e402480e501be16bc234828b051a073c1d6860f103e209440d879310721f6c9668117025a301c5fe8bbd0e0a59148b193a526fe4bac6008bdb18060fbc0f6813f1bee1204b6882f70376537c100412d812a3cbc1328ef31d9e0924758411799f204b45fd8c331e5e4eb470e40b981ca16bc1468117140e2e1c0968bfb004e210c05c4117809211a4145828d022e009c5c4829b172628245aa8a930b5217743828ed5067e4ee4b12881f104a2dac0f688390fb659149d293a326fe2e345c7841f07de37dcb6882f713c6537208bc0490b5e11a4145828d0be2210c358811714122d542d495f52c49045e02486b1051a039442185f10b5e11a414581cf022e04ac2fc8611104a1f6c0a385a11871051e9d293a31102107c28981552a1a040a095c5a11a11045e30788250fb6315405c8bfd2a162ef205cd1a700c33cbc12a9070809303942d7846905160a3445b804919fe30146838061022e2e4401385f110863cbc62a80b9234d045e1468c050e2a0a2c0e78163012a3bcc1c9839918da3464b4e8ca51b62333a030c28d0516039445b84690092341c05e85fd0a3e345c5888c05139a272c67f83ab00c2087410b8275022e1dfc3c1877d0f02107c21284210fde1e4c3ed87771a264f949bf8ca50aa22e440de825f1a321444a6e8669028e11b43ac84a502561b4a2a8c715039e009c28984bd02aa3b1c21185f11c6215440c540b99a26) (ReplayFast.packedGroup 6 0x2e418d831710b102e6062814f062e039418d80b9137d053e06280e5009226fc7ac818307a2077492b814f0ae221e20c1c3170092201c062885d0022060c132836d0c7d060e18b843301ca0124062885d0cfa19dc14789bf063607a413d873705d50316024818312da195c1998289004e031407281c9062e037ca0f818903921d64aa081af02a65b2c16986af0f0a09a20c4c0e5018a0ccc0138289030626d406f81c90a761514614826914ca06241f581bb177e0c2c528418384e203141998289004e060c61481c90eb205540728317055e006424583172bd60bac80a817d061a27f467787958d1614a43434271804e2f940c1c1c901ca0ccc14480c504d2060c1388153168e27420c1c0e5066609a418b82890022145401380c5039225fca1795eb05d636b408d830b287e06ec169818302aa14f44b98bb5105e49844a989fd14e90cce062828f04fe072407280df07a20c5c21983b7004e14a42f88795029e25544ce88a906651e5618b84330a52148441585af0f2920ae18b8433283e1314358804e8f2b2d24ac989450b462dd2062c3171056579c0138833018a06bcb5385210f2920ce18b96bb2c122d24ac985d915b22d12415c3171fa6039418b84330b5e0314290924e8643326419c832115d5109e45d866b084d205e808844b203d13bea55904088cb138c369846508d513b6276845f09dd20463798de126bd06261308a6503111fc60e3934a8fdf4bcc14a47ed8b52103a3ecccd90e951ebe32995ce8f3b16a43ad43bf8f3a0edc5628c3f0672280c3d48821186a27c42348c3c876f0a240ba41978bf24dca0bac3bf0f3a05d419c8b311616065c1db87a9104211a43f643b7877a521c59a80271531065e19c8b310b461c24adb87110332065c1db81c11532009c59a88e71632576440e882d0aa62cbc25e8469098a2c9442b8b2c82eb11a43ea87af038a07043f68a99104e009c3d6817516691ebe3ec95890f5220844f885a30f5e34723f6cb0b13e22c923eccd050bf22e94afe47d5966201a468643bf8f3a30643848ab3077e1ea44108bff13e211a460b47d188161a7432547af8bba183a3cec049085e01a46684791851210ca30bc52b0c2d084610e883e83e711ac13192f303e506867428e8304223a52019c033034108fe019823e84bf00cc12f454d80661532052c03301491e360198d2286eb00cc1ba46d580661b523c3c03310a1150e01985428f0700cc4b7448f8066123a1c3c033070d12d601984b4861f00cc18743f980660fe23c0c03317911dfe01988f8857700cc15d477d80662fe23bac03312c91dbe01989b88eb300cc4e2474d80662d923a4c0330fa11cfe01988708e6f00cc4f24729806625da255c03309551c4e01989e08dfb00cc4b846f5806624820b2c03302c90dbe019836e830700cc0c146db806620aa338c0330ce1189e01986268da700cc6fd46c580662a1a0bfc03302fd1b0e019873e8d6300cc48d46af8066322a351c03315c103f601980fc8d1b00cc625467980661e322e3c0330b8d19a60198c468cbb00cc5c0464b80663242321c0331891189601994d08c4300cc32e461b806624ca30bc0331121184e01988de8c2300cc48546098066240a2ffc033119d17f601989108bdb00cc45545eb8066490a2f2c03310dd172e01988a28b8b00cc46445b7806620ca2d4c0330c95152e019854a83f300cc0fc45838066259a2c0c0331da115f601992808aa300cc3ce44e380662eaa268c03329e112ce0198620894b00ccb1940ff806603fa240c0332661115e01992e0884b00cc9414423806649f2210c03324e5102e01986fc837700cc0dd43f7806623c2191c0331201077ea2f81de826b04d467f8ccd193e0c8c58440d1806603421eec03302f626c40c0864a876712741d94361a62a0bee01995450c410b4e019949f0489082e2fc932d07ba1f6440d87ef2a061842038c93900e107863f0874f18aa01c614d80710d8506a60198886827300cc03e81e1051e1d3413c827706a60d2433c867f25c20bdc18a86910b9a06bc0d4813b05f6171409c931904722454114804304823214169895104162dfcb0f806923e21ae456f42d38bd613d4169887523e2411472d8257178d0b4e5848d0318ca333442189d8827316ac121407d86c20b4c09c836104f601f209cc03306c20b4c17486050cfe108409c81a703520f0414a9469024104e6019836105a60ba430285c90cfe1084341960d08ca04e41fb8a3505d2514439442d3806619fc17492e114ba1a7c16943f786060c04a768f0085a700cc17480f9081602ac52e82d313710d8601982e901f2102c21183f70606109422b842128c6595c82c836306c21bf40dd84650c11115e174842307ee109435183c328c6221414a4425806623e4b2b933e88470f041a9407d80660ba4147807d09c60a42210c033046209ec52e43f7a8c6494a188c1c115f904260b1810916322fd456a41098212042c63942b3801e0acc18841d58066378422d83ab0b962244257852903a90eae22d89ac83573cec0d583aa879743c43af43b389361d5a0d5c1ab04323dba1d8caaf00d22fea1d7c03309a10eb61159164875708747c443a384fe4d921c9c28f00920a4212ac39304aa40c412c91aa84ab095412d907487273ad41fb8f3287071b6c360436d8746567a19fcddb0e920a6a179ccdd19e2)) (q (ReplayFast.packedGroup 6 0xc3e1f68e5c8263148409842718a3e1474a71413186260344062806d0aca38d41388037089659c472f844b061e00dc09883e11ca21ec40dc871903063912187c417083639141878e748627034403680c5062618cc29082df8a3e36cc957875f0e321eec0a182df1ca10c4e06880c500da159428f93290a4236cc6c382590ee236843af8e510e320b7e0d1943b1c8a100473a40efa83a38fa068c0c50936124424f80ef01a238bc07fd3291b0103be24d9689265238ca068c06d089a031435b85650a3e03bc07f93291afa35d40d180d081ff000428e8e2b1af612a4417874f1a5503be0778d9f089a1adc28f851d01fe38e4a668e0305ba4abc9aa875f0a661c64025840481ff1474a0e80350f861d9c07f40efa65250ec6ba821d1b1103466bf82591b4101b6000806d1c7600046de943b043a39ea036c0011cde03142b5800105be39240368e6303723964068828c80db0004062849508f61f943da80ef00d90b7e00080c50a4239dc077833b0f610b4e226967282db38f40b48e4481ff1c8470a40ed9b4e36cc0b48daa81a3126c036c5211ced001628f8d1c80034d8c00082df018a05b41538d590a4238d4221966d06261f3a000c2df02da0344062856b00020a340988495093600141388e5f082e3914a0884a90a8e155420984f10ea9001629082de80030a9c062806d02da0b7c0768d430002126c0024001800200162908d668003147c28d851d087600043d887b50e321eec3ef87ff085610a423d850b000a14cc6b086ad080a03fc6ad4001887615ac28f851b07ca00042158d550f961aec3ff82d285bf05b49b182a7018a0b7c719856b2d160a346b242df818a0a9c9b1816d05be38cc7218d650ad604c420a83af1cd50b7e9b18e3300da031415380ed02da35942b5822b051a125472e8d850be2180c366836e82db0344062806d054e357c9b18e2d01da35fc0b68e510a420344727416d81de1ec438c816d030638f20b6c3ff093603bc3d887df08f6392c3568e4f01ff17cca0840eda6c6034403682a7018a146c07680ff1c5a12840828e5101de11240b641058a42393a07fc0c526c60a9c03680d105be157c076836d01fe127c1c340ff85be157c076836d01fe1d8c08240ff81da0b7c2af836d0ffe03fc1c3c21f1c690c4e3b381059c2a03cc6cf40ff8a36110cb3540ed85be35646af80ed0f6a15841278d6681db146c3f2847f1ac21e2c39e8819094200ec07f8d5b0e8e355417280ed1a9e3594082831285bf0b7c6b58571124e27ec30185c1084a359216fc38705be10c472a416d82da1ed2218c571124e27ec30185c1084a393a1c3c4a1093e38e471a8e330ae212d41c3867713f6180c33442df85be15ac14642df80de0b7c71c416d82da143216fc5710a3e146c2f889270c061ab42d985c12cae10c433284570f96380c40c82df0a610db6250828c81a3170c03682a7018a249c1b691650aea17c435680d11ad638e41ff85211ce90ffe28d80ef0892126c77e40d180da0314153836d22ca15d46f2853f01a208746cf43d188f61fa41d6c76701e63852068c0d1075a126c24a85211cbd0eb61e88d5b075a351a1e8c03701fe368c71f847b0fca1ed429c85211c89034636a80d11ab6359c6a3849b075b00f407f40d18daa17c4356851b006e034407f8e4501de112477e40d18daa170c24d82711c8a4c9420a84e500ee15fc07380d086db01b41d6428d887e59b43e3900a837312a41d540ff882a02cc95a8dca80db01b415380ff0372093e2908d64837301b407f81b90a42386a0dcc06d018a03fc9b181b901e6087c131875f051a1f7c23d87bb049d0a363dd8495049f14846f68e5d2d021b54727421f8a4238ca0dcc5211b5d03fe15380c501fe4d8c13181b91b3e356401a821e8373091c13180250372126c127828d02e25a1c6af82e32cb906e66b38db31ca210fc0dc40ff854e03149b1846b08b6117c22e80ff1ace36cc70f8e351c8a03cc3af833b8e32060a07fc33b093612447198e2f0a5214ac07f8626867700941318247049e0a340b88d592d0e356c171841716cd0a3670a8d551b3637fc2248bde849f0a3470a8d551bce15ac224824e851b146c35d850f10021ffc3b387b5051a351c0778d9e851b0b8c0798da91ab107a63b38800837300d410f81b91ca237bc0f48e1e843f37a47168e1503d307a440141b981de126c3d88f4b0f760b8cb368e1680db01b4153828d04ca034c9b180250372087c28f851d08d2074419d89a9098a2c9c19c8ce6843f0a9c069826503720ebc290868b128a217423485911e2106e628f8e031c0a378c6cb8d51087e145a036d363004a031415380d304ca0db40dc8de31b2e35446ff8e0900da15b41718171101906e62e1821f037216bcae8866b0e1611a43e8421f8432087a1b6c36d1b2e0ebc10fc21f1b6d0db61d78219043a3832199c4c50e221962169c51b0876142a138c49b0942361a102c6a926bd07a694d9680818b03146e04189806e159c70941838a3e1474025841707fd053e21e966e818b087473f82191c22533473940b98392039406280b9004e0a24146814f0bfa08140a881550a8a251c4098c2908722efa0a7c0b9018a0a34190802717360c5caf388130bb22f94b0440b9862e053c7e9814f018a072418b804910ba02e406f8189298e4f640c141898b2628320c1c0c50092) (q (ReplayFast.packedGroup 6 0x75613182652c35043e085810f15a50436085810d16c104de24388230da6005c09b95e10629039e2e88ed480d70fc43e2841c804311a40ea80e50b0a1814ae7895f176216bc01083b70de61bb4ab988070b0a573c30280e50092037c07386f700d6533429084c50cf2496415b864b02062d7a035c0270de61bb437b93f7097a01ac32595af2b764f5c42188750b5a24ea010cbb12ae616bc2c295cf0c0209ac02485f70b3207a410f829b0986093cae083170042265c5f7424f900e16bc072804901be039ca668521098a0efc33c82b715c62d7c3de8b9c843f1614ae786050c7107a62c295cf0c0a03944af81e5980a01a455c41d585122ec20b2c81102c906e613e8750834b174c7eb418b8de219543c041839e8a1284834417982c206ea0b6c40b0a921a8a0a7c49109261d5a0a1c03f01f20bb4ad341318ad6580a08ad2a90f9904164cd92c681ff0c342c98209002e154207ac461081903ce135816705f103b61a481fd0c7d000600085b081c7000493840dd80020692068c5eb04110316436885a81671fcc0f283b31f79012e15d82ca806f59846fb403580221882014c4df03ea149c29285a90c2500162c595ce8007144c0aa81cd031500060028001000650ec6a3821d1ad5000e9c38001800a000406280370166000c0148d591c7638d424f84911c6635ec7178d9f006a1d7cb3c40358e321eec01a8e2d088259ba01ac0fb007e222c1dc81b905da38ac1388dce8053000c01b8001018a126c24a968b1cee397c6d980290ebe1c643dd8183029e03b472240298e4a387a001c0b3006e0004062804b006203cc00180dd006a00a40718e5908760342071c03f0002031428d888b0772091c0b18e270d760b8c28781e91b5100d601b804b006203cc059800301ba00fc00080c51cee00d4728888b048e387c39282e30ebe2d9c3dd87df082e038a068c0c50ad60f943da87ff0002146c014850b0d76389a001c037009600c406280d1000604143dd87df01c7038c23d80f30002031428f851b01fe00a47378e63037212a472c843b2d0210a407a8df30b661b7c130939081ff000473b8e671cbe00d4076c1b91ca1000e01b804b006203cc062856b01661cec3af87b107c6000c06e40e38002031472280291c91037600080c51b6600a46de400385ce201403482472cee000a068c001018a361c0148d8a809702cc01b80050002031428d8d591c7638d435b80e31c5a012c3af87fb0a1e058c1dc80b101da35ea025c0051ab203140008e3b006e38d40718e2d0d6e02cc28d80dd0a1e058c1dc80b11af6012c12380d11061037606280011c7620043b380dc8097031438c80011c7600dc71a80e31c5a1adc28f851b1af6012c715845b1a6a1d3c69b404b8a3e147402584050a6a4ab41738d9e81a31d9c06840e3888259a2059c037000a02cc08a40ddacf2367a059c005018a04c4059849b01ca359a059c0ff00620314079803501c603740148e5103aa391420b8183256a02ca014c56b005103fe01880c52d1603fa098c005000203946b7411581ca3562082c41703064ad41ad40ff81ca03ce062856b000a00046b78d670053111c0149672806f00dc10f40ef84c23312076c24701a320146cf406d830e06a201bc521006e031401880ed1b0a01b406892e706b639743d884d70e324b4c0c1845b1c85034620b841b1c86034473540ed8062000473780c501de105c20d8e431cd61624a888e5d092a00d472783c708b6038c07640ef818a4b9ca888e5c81db137c2db40d188b605e426f85270b5101b600080c51cde3614727803b094200d201bc005049d00d60a787c729c10016062806d0aca034401a8037089659c41f287b50ffe0b4c0028e5f0a423972002c0d1006a0314036856508960a340768005020903b601b856508960f943da87ff05a61ee43b380ed01e6387a076ce670a4236ca01ac0ef006a04c4068806d018a03fc99480ed1aea361c16988010ece03cc0d540ed818a01b40688131006a03bc07f9329028611b408a80ed05ce0b7a08ac0d100da000406286b7089a0b4c40087ff0ece20543b88df11b2204543a78d268287369c7288d7f05a607a43b840ff88da147c27a932902d203b46bf943b07ce0fa43b88e550a7e003c3af93150e3210040b684a9062503be01a813101a201b406280ef1c9611ec3f48767265235fc3b88da681df00d409880d100da03140d180ff0a3a50ec1f680ef1cc103fe3e187bf0ece1f943ff847b05a603b43b880fe806b04c471680d100da03146cf8143089a38d401a8e2f09ae096c5378df884b703146cf806d01a204c47168143006a38bc2268e35052637a431e8e14806b00d423d84a305c638520a1c14307a238ba0a1c0051c6a59cc1d68800800b146c26b800519fa11a40338a7e82630344062806d088a147c0a187cb0ffe59cc0988e350a3634842888d270d723852098c4450a3e050c3e587ff2ce61f9423d825b0a4204c212dc51f02861f3c3b393291b5e1dc46c241319cbe36cc28f81430f9e1d9c3978445006a09643b892af1b86361c16081630ddd034606280d10262096cb459697265238d212dc13100da0314187825b0627147c719932902d236bc6c28e4f07961dc212dc4a11b0a03ec12d85650a3e14941898da11c9e135c93481f886271ae470d425b84b6386a187c30f1c6600dc72e844b2ce1) (ReplayFast.packedGroup 6 0x6f2129c6e904a503d62c680f48567007415943738a861e1a1b5cc9b0db507fe00881fe86d30b0454d431187e60daa139c29310ed094e37983f8845b00441b4421f89560fda0bac75d02e908463c682ee83df26ec52b41e9857e023c04a8a40838f2f649a7419984f6090c34d840a832f57fc6994195acbe29520adc4f717462ea2088c3c5076e263c69340e7815221f40c0878681732094931408d9612044457e80e7011a2c8c45e824d05122b0405c838b06f20e4456a8af5078a14540a989e9014e5a9c2348b17147a0f940ad88250dea1f6c4c18b1a81732c7c073824d05122b042fd811115fa02e42348b168173168c4f88be3104e0f143d680b91b7105de0a982ab2519044602480671449039e58c808d16462c7c55785a301ce2c8431681770222207c41c969f009905de590808d16462c7c2ed8afd2b260e3c0f440e7963e168c0468b23155e176c58c80e7078a0e64283817715fa0c44abc86e3043d05de0468b231632039c1e28507155e0e6458f85db02222074416846f0c6638a456a4111963e168c0468cc91645039e58f85a3011a2c8c5578b1901ce2bf4b238ad50c66044440e8cc8822302345918395163e176c3bb882d2c6e11bc2a7808909ea1a549cf8af481d31f240ca886881cf02345918aaf071e2c7c2ed85f101ce28942348b170bf203a4a24934f287620940cc87db265a116458d83ef098a47c2074c08d16460e3c58f85db0bf251249a78111104a066418b87db265a236458d40e78e2207340468b23155e0e3c58f85db0be22c6438081c70e961a3c3ec962b0f4a2c5c2cc86e30bee17ec416821f0d822b0427a84f9093612440678b1d101e05541fb8b012399023658c80e7155e0ffc57e8b1f004e0f141c6808d09f62c743a785d1032e2c5c234824c811b039c55783ff15fa2c7c01383c5290e1eac1c680e9144a023495e40e981ce2abc1ff8afd163e009c1e294870f5220841f140e782ee039c36b84f507fe03a4ac98b1f15fa1c24013874f179e0f1458e8af506ee094c41a87a3020e1e648ab82ee82ef03a41ff959306a60842073c3ff15fa2c7c0749593004e0f1412987a91042039c59040e987fe03a44da8177004e26640f74211804e07be1e2812107a105de1ff80e9136a2b5458f8b090b461c2c1238afd0e12229c36b93690d3e13d458e8af506e636e43d587a30f521e843cc882127964dac4f880731bbe16f43e78773257208b2074cb090e160ffc13988a70dae4da434f84f5163a2bd40748317068605dc013837682ef2bf458f8db90f561e8c3d487a10f3220849e5936b13e2107c1118b1704d2039477040e98e1609cc9b48b1d114e1a7c57a814d0dae13d4a658b1f07fe2bf4384802704220f141bb83112b6a03a404487ab0ea60ccc0bb8b190da6041c0f74273963e2c242d1870b07fe2bf445e85d1004e17a42f38999084e0f1434495c903ba15f418886910d3e2bd41bb8273032e55e41118b170bf633d456043ff809209321fdc7051d950f9658f83e388d22c244f88b1687c3010c3c143d1821204c2108c3d10a420f4426283e9001e0f9c29f931528761c4434386572b3e0fb4994803907c208441f182f100d22b521f1c2c111063cfa108c2f11106084463243e1a086417c34b8fca87a350ec345418b83161a12014c45b0051070e0e381c316050f2e29084631e210f1e29088c4876f141c2808d20875b17242e68456870f3c4426383838e2222821b8c4c507f50dbe26293f686db00c4017802b1d49004e23b870b0de2161c009435b8cae0f4a169c97b05a50cee2ec87010c5e0d6ca51860b0dc20cea1adc62f0dca1b8c41b89d486774bb4360408b81162f1218ac44d07890c4e659806180c20c3e12b8b5c861b09dc1c942f9934e3352170c8b90241023e047809105350b7e090813105bb043c63042d39db23b141248ea0857f0f1449b829a844b163c09041a38346458438f8d8e834716644a5414f975e0dc4539411f829e489c24f8fb681fb053c914849f1f71012e160804b05a9029617882ef01fa0c0c15f4093814a047a01cd43b012600e41f6936320c20874912409985c20b8c3ab40938952024a01cc3e70a760fa40058413095250ec99483ed270e089401c821d244d00e69c383ed26520f9c29d83e90016104c25482250dce115416980391dda068c95783cb230d00e69c383ed26520f9c29d83e90016104c25482250dce11542ad82570d7200e47478da103463ea201cd38707da4ca41f3853b07d2002c20984a9044a48f439087650e5a1d7c3dd82572876068c16e80990072148478d42dd843a47fa112ceab20c63d0c81381a3044a413a01cc03904ae0b8442a42d385ce0b8c7c142c5920a0d4a149c2dd05890a36005894884e312fc25d813d0eb5092e26c84e10f3a12ea0ead16f043a4082098c1310a423dda098c24b1ee609c40988e8703aa3ce43c481910536083c2ab8f4f2d1a09a2138c2711e71092e0988e8703aa092c7bc8f7108923dc479c841705aa4e12125cf39049609c610e8f7a849715cc0ee8ce283ab3ce412c81d51ef904c615393871ee23ce401e8f791efa111c3ab81310f721d9c3908f6e83ab092c0ea8f5e84b7072c9b6410f821a043c54941e38b1615c40f1424f801600546e483d2843f176c4c241e98e0207a441c83830cda2134372949883d31c0440f884b27cd))))) (q (q (q (ReplayFast.packedGroup 6 0x12a425784c502aa009c19f811b049e21744619329034624ec2734345851e1a84121854511e50cfe0e68027098a12c40ad93d9050616bc4bf415b851e030c14b411182b60442185c30107820f0c76041a38346148416c43078fae14841d342f5835623a41bb42f39d724254225908c85b3130416c80050ae2077430a84492036083c8484005a5ba001470542c5a876459a0b2c1651b8d009601292f281b70124150402580920d1c1a28683004a50ec06d8193057b113c15041e7805e07aa06dc049068e00941658194804b50ec9798683068a0d1c09085ab28a201740f380db2ca60124150846b168e201c15e8287004a0914b4d93251b2a308c0ca42bd8d06017c1c980cf0c0e33d422b93dd04a6197cadd8d9504ae36546118cf2855b57dc67042a580ba48fa148c2fb0cf10a2e13d873684df205c750422b897a04820b0c5690bc1053e0a78130805b00b479e40ad8ae21b5c148853f004e02b411582eb183a0bc41858161045602b40139365001657b2115c0ad054a02b42b886d7052214f4013948905de49fc1158161851209dc134803f0a4e1c4a056c5711c02532c148853f0a7a0ab40b080ad04574d9400a82450515058629f82910ae2162c02886d702c20af43578017099251ec13441618ae23804115826e815b15c436b852724fe15c413b82690a7e0a44a658e01055a162c0288027015a13440dd94cb02c21a7416242ad8b16009c143870326ca49bc37e801700aa0f0464742a5850e0d0493740ad8ae2003c00e801726ca132414480ad04d10a462b88bce845716bc144835882f30bbc05282ad09a205e2108c3410421082e25784508267109c459412f8042037c1df806b0b3204bc5858b31164a04cc05e88250fb64cb40ff8b2c825f0efc035859900d23434086c5fb0e6101ae0868a6d01ca037c2d7859919da10bc1df85fb19a20c3c2348ce5017a008438881ff19d65a64097806b29520fc41058c970d920bcc32b87d083ff1c4432a84c504e20dd4205410d80ce3342078c269052102c65fe874517dd01de5028b4f11ba128424f873480bf2664086802700be1d1c25c807706a60d3c0e9936305420484571829108e20a9203bc05f08d62f4c03b822b09aa2fdc2f786570b8623da03bc10d004e017c25c8121098a148403b805f08d6043401380b113f62f4c14b8291068a11c416b872b113101de9b18bd300ee0cfc07889fd09120bd2086c9990be104061808ec081db0174090405f9332017a038cfdd1132110c1fe405f80920994147826b01860d9c31f871b00be01c4a5681d1037617c43a385830d960b1439985630bfe04041df93630eaa19545bd407180be099402483670c7e0a3c07685930cba100a02fc26500920d9c31f828f07020d440fe81fb00be0e042d78071072a275a038c04904ca0d9c31f871b021a0e042d78351071a07441838071118e2dcc5a8870d08e2167c39f837701ca07fc1d3439580920d9c1c08351051e030c0e884c71bee14a410f438d84ca583c2f843819a7e0d9c13280490c7e04341a1871b051e09ac1df89fb0dd21bc400882090b8a1d542ba82ef150a1d72086c26500920a3c1b380ed2b9e18fc1a4830906a62fdc1c6804904ca0d9c31f834906021c6c1c081ab05960a3c07695cf06a609ac00885ff0b8217b42ba817507ae006c569810d077d0e3638d812086cf574437b80490be20f7c2c78bb306a50d660d8832b914e1b5c29084ca836306c4ae7858b04b34bcc0f9829683634bcc0088427052d069e34b8259093104060d881a708420404177430f9c8e0232150c2a100d2019c51442bfabaa095c86542bb87820aea15cc1cb04b60174987428d868a4bca113c0a90146286a0cfd4d3033d07be328862a83d3002c00a81fb07a506d62e683668247048c5bd41878ad248ea0c0c28928760f9c1f4853b051905b660e82b882b734ec0ad416584322bfa042c0851e5d052607c93d2813f144c04f413f8a12191208cd30f00ba4db2078c2bf03d207ba057c5f51ce102866078c19181e306c2ec8c0c813f4bcc0e581550fd601740c6407ba6c2534c9ac407990ba0d440d1405d81ca027c03c807b0022061c0c0803f015e50dc297835306a21bac936887d00b9027e03d818727ed01e605180a100f201ec2d584b9013d036e03e8148813f256c1cf407b80f6131c072809e814f118c235409f8d06027c05393870aee028c33d8681007e49b403d801108d6036c08c887d07ba03240788165090d036e0c0818708d61a0c04f93870cb600fc93693a90f0e514423180cf01b64b1c30c8a55117e223c5f640db807e49b40538181030e11ac0088683013e4e1c2bb93a9146e17fc3c3817b014613b4a28865b01b64bf2078ca370cce03c40b640db84c208b2053c07b007e24a4057870f0686234a04fcc77004e16fa03dc0a7030200fc03d8787036a036c387407b804e131405381870302041c11380a100f601e42689387096212b409f84b9299a0c3c150832b013e0e7a187c8bf003639045a7888f1ba1089e008817b007e089c2f289b0814f00440bd8181007e156405381bb252a0d64262838d02320c3a1c6c34f079e5abc6fb435980221564053818102f606ec01f80fb061f03242354025804a09a2166c6b90741001e1668006849f093c1ac425f861e2fa207fc6eb01fd00ce0d7803283b3194c12f41bd83b2) (ReplayFast.packedGroup 6 0x26e04d8f1107da106204dca53094901c65858d0519a20714501833d0f5634443ed8867274a342a00fc1d1006e011402f800301ca01242348071001a005400e801f017e0fa4207839301363c4405885ab002a00342a08269021e49e411a82f48163017c1a1848f04d1026e403844f02460d0c1b94071808a017c00180e5009211a40388599168e50ec21b85ad0161021604d808c80e300dc022800301ca01242348071010902c60468069013730cc666810d19fd021602f871101a6329c52986852b7623b4227865f05821294241880b027209a41079279136501c602280370e22000c1f48a53001604143a84045806e1c4400180e508d214842628683008a4ca41f383e90a7614f4005800d001e4b1c21b836100e203cc187407781be19e2022c037098a1484388800308d2011403b808501f60d82042c09b061d01de187800303a211a457180df05210116290805f006e1b5c341867b098a1c4400180e503a201242348e310d1a0eac3258437118a31542e784810d4a00cc7788cd2806f017c00180e5009211a42d7835106a60b0401b85210a52047c03b82e908e601147188b7524f2257c13484dc808b017c36b8353058216bc0e880d3140e0a3c1349279010a23340c78045019a17242418080810b0f145b18ae902e223fc65740778a4216bc00180e508d2034c0c8839304d249e47188a07078a2d8c02d8908806f01240728003051e0d4c16085af00be11a4069826924f22f04503811f1159000e0e880e5018602c403b8003051209ac0248469077e00dc21985210a52087c263864d10ba0b4c13282b72652069c45240378162000c0e880c3009211a41a880fd0a52087c2638037010903f6072805f10f601da058c07701ca02c43c8805f10f502c638880770006030c13580e503a2148426283f7077e02c41ec932926c60fb40d380fd166502c6058826b077e1c440e880c3000613141fb8521009f013c15b40b184d60efc38881d10186000c26283f70a42026e34189fc80ef039414481d1018601dc00180490c7e09942349279013610cc290852904d60efc10f8fd3287638c45af82b6813711a400180e50512012403b863f24f2099406980b1013616bc26e835305822f0204dc0b104d60efc00180e503a20a2402480c300ee18fc13284690e2205441fb809b14a6129409c812b089d04e652993292b763c44453884281371c440e880c3000605441fb80b104d60efc23480e50512012403b863f24f20994069874d287606d41b6856f15c6197c47681bb084204e4160834303d605043b287550e5a058c2d6809a82a3000c061846903fe203a095c9a90e2250ec1f383e914a61a1429e800d086a090c0dd934102be229c28c40b1800603940e882890092030c03b863f0a42533404284c50bfe06d4058890d080e0a6a058c1bb084205441a1818f0eaa0502042c04905fe056a03bc1d100ee1e4404280b11352047e994815a816301dc3c8808528761494994815b1936294c93d8608810b074407280770f22017c14483b108d2000c04280b10e9a03460fa85ac816307440728289009207941d880770f22021402f831708d2598413581670aee3c445f78bfd155a07142fc80b109d6210c0958c071422031c14e84df0a8a0342042c05f135216bc26e8b7480ef0124072828903ca0ec423496610a42021418b805f299a047c08188c503922fbc5fe8aad00ee302208fc1d101ca030c04294cd00be14a429082890762000c135932902b613141fb83bf07da1a5c10e8bb8810b14a4290804901ca0a241d88003023e05d4a1d817b133a13748b68085089a0b120bdc89307d2002c32141758092039414481d1076214842948003018609ac16c899d098a0fdc02783be823f4d8c2f88bd305b2267415489be80ef071419e400384fe0084135823f0a42000c9948077101e0fa41f383bf001e14fc98a80f38d2e3f7410e811e80ef000c994827f0042056c7e94003847e14840728021051209ac024846901e605d4497800302b60efc03b894511c5056e024805f064d000e135828902ea0744061827b04fe1bcc407817b2c7e0efc271848900ee000c48f86a5077503ce11f80e5018609ec13f80210de60a24024815b101e567c0bd94cf01e60544174863903de20bc0f095d482a304842d5815082b70a240ad85f10e3608920adc04901ca008411f833f0a4209ec234938d02b6564c4a287fd1189056e29080e505121304169815a867f09fc17fc2ff06a508fe072827b00420a2402484690f22329c0a2805f06a208fc17493290c7225345ab84dd29a90c9e11f835284170cccb4c41c98e1a1d3c23496150d9d05460a8863f039214841058b4727b9082e0a885210a520a3c135932903920efc10f89fc82a30a3c135816702a2570c13f8297265255942908021041601141df8fd30c8e13c44fe420b839203320bdc05f2b3d056e3118c1482a3056c0bd8715049e14849cf833f296a4bcc0e681bb02a20124193835904150c9e02f83270689082e97987150416102a1acd2f300be07340dd824f036a0d164af839e867f148401385470a96504497e8ec702aa116c30b417b82b605ec127c05d25e505ee290924882b707340bd815b0c621fb20adc17b039a12c40ad81ba82f70a3c135816702a2054c1a284c502f6191c1a882e9136207ec17b417b82a2054c0be817b068a)) (q (ReplayFast.packedGroup 6 0xe00180d28067000c01940b1800602c205ac0030169020e001808280e3000c03841e180060c620edc00305790656001819481e3000c07841b1800606c2053c003014d076600187ee8023004443f41d7800607ca0e8c00308c9073e00182a08393004419141bf800606fa0e2c0111361070600182c280ff004403f41bd8006073a0dac003064906b60018662810f0044043415d802205720d3c0110de9032600880c88347000c4fb418f80061fda0c6c0030e85061e0018a788307000c47d418180061d020bdc003116905d6008855882e3000c9bc416780060e7a0b0c0031ae5057e001833082b7000c6a441518006516a0a7c01104b9052e0088228828f000c5144139800628ba09bc003142d04ce0018a448263000c521412f8006299a095c003143d049e0018a268247000c519411f800629aa08ac00314f5043e0018a22821b000c527410580062a0a07ec00314c503ee0018a8081e7000c50c40eb800628aa072c0031439038e0018a3081c3000c52f40df8006285206ec0031441035e0018a2c815b02b40ee4097a12e0ab201ec03d0d6e126c04b40d580060a5a069c05f01e200ce13b8483052a0d041e083c30502584401940d1839a055428980d1277a0632068c18f031a2ddc17681da806f048401b40cd8a0e44c2061cb110006018c53b407b83820ad403d8391088a1f2205fc00308d502f602f800304b102e6122801d0f7a2e82037ca4b05e1001e128800680b740a402d93871d45016e9949363205e1484044902b0322395c18a403b848e0e4a015c9a5226600ec02f91a7005645f4225804780060932015d329007600ac04489a52266017c8d38e210356016c8c580f7079a01bc2da902d04be075c8d482e7100a202c6e993550ebe1d9406b80d50f76011c3969667085a370c0a585f901ba02e202dc0bd035600ec04489a52266017c8d3805b234102f60b483ed232900ee8cd8ef3134a44cc9c3917d00be469c01d84470a42468201dc003134a44cc01d80b1035602f49c3854d22fa465424b830e817b46844d291330076000c05881ab270e45f424e830e816301741dc403b80764e1c8be403b816200ea05ac05d250900ee05a81ab007614848cd40b5934a44cc039c05d035100ee8d090d7134a44cc02f91a701ee462c710803b093a21243d887b30f764a9c6ef8dc5099e13344b4876d00e6159c2da85e316b608bc41d85f90d6a02f493180e3104a206c3ed92cd0f324dfc13a93f30c3a06f202dc05b03220c52058c26100061d0c1ae95d4812f04544244081829e0c3a023c04701d61c5a03bc72100ee1d8c29b8828806700cc04081ba8117558420d8734810b15b40c34083803a003404b8233052d01c653583391445016603880491eae0874582805901060214937827706ad0216af58083889e02cc042808b06124e2c041827f074604dc26d85eb0782026e001829481170214227926f2ca609fc00b80830c761ac202cd2570092087458280592bd6021633f83c306a501662ca80512d1a081c02c873324ae4b54a17844f0166102c12995eb059e017c306819501c20a2474e808a8107113c05984b3081613640d6407784ae1ae40b04071841e01c4024821700ee533481e40778092085c0f68077299a02ba03bc049042e1284a668f4880e343140984049830640e201bc2dd035500860148f10803f1764046401b8756040a009c2471285000e00980030725004e01b807100ee00dc00180e503a20124234801b0b5e50ec388808324de004c2908677098a277401083db04262f82009c0770092020c00d880708d2007c2d7943b041600dc0e889a900260ebc5cd91f10bb20c82041c01b0b5e11a400f943b04161c44022953d00062eec2448521009202c2022c0450b5d006e00f818100ee00dc00f80e503a201242348083169225b442e85911e2214841e385a3060e22bc2cd8809031e560c00d84711321020e03b8037003e039402484690e2223640418521010a0f1c1c389dd01360044099409b91b21e143ca86f1042a223a042c469003e1c4448340839e224c1c252407780ee007c0728181034501de01b807180d2023201bc003009211a401b808d186633e46668cff010a11d40a387a2806f0124001828f0092000c01b807708d2007c038808301be14840e88f59002225143e084c5283e195c1579315013604cc058c04f025d026e5f28794810707444a28f5913520ebc6544077a6c600da038c03726c6007c07281a2806f01c401b801f01ca01244a281a280e3007c001804903020a3a01bc01f00921c4401b807128761a1c32b8f5880e300dc02480711eb211a40728af724f2037c388801f000607442c88657283e54f4022864b0b8e14840418361024e01dc8368eb3089240fa03bc269108501c610c8036808b195c9fd403781be1c4400f800301ca0744234803709824554137852103ea137c0ec80b5041e599430882f2806f1c4400f81d128761a2cacf821f07da405c10e915a8043192c2e3843711a6120200fc00303a201242348037008a007c038802108ae01dc1a485d52a7a11cc1b2879c80ef074401b8045135201c4403801f0caa11a4138802108ae092c9928c8c80e300dc407801f88d2000c01b8711003e0bec0e88076803f074401b804513521c4402f831701ca0124234801f077e0c3c3ea807101360084a1d80d108ad) (q (ReplayFast.packedGroup 6 0x4ec075800f01c901560e69341038a560c11a82691852082405e4011839a054c94693c702ee08c415886f300de4f641428055298e0044614826880df032c008848c80db04e438080e901b901ae2d084f5286e4bcca66831700561af435d954f1da900e618b938304620c6c37882b303d2004413440378c920ca42d08672803b112c9c2400f8c9e0002004d2f3051a0d1c06d80250012003c407852101da4e1c0e98715003a027c0e8844e803b14849c380bf03a61c540068519006e056c95d80ef02821f841be83cb1e2206ec2708780801f0a341a3804701b600240769387004a074c38a800d286e13143ae80c506d2064c0e8809f2d362474045837c80130a341a3804700be1c540049437098a19ec00793290b560484081809f0d45003e0069437017e074c38a8191001e117422f804b0329003e02f872b02060f6401c83e907da0f9c00e8c85001e14f429f872909e6121408880ba80130d1c01287150a4201ac00483e9001e0dac0ca406b8a420a341a38047004a017c0e9932928a2048404f817d101e01d42c040098a4202fc1468047004a036c1a3805f03a61c54571880f028a064c1fb819508be002200ec05f19ea03c2006c0270e1a003427a85110a420074035806f00da104403c80290da21a6c34c80810166094c1d84081804e0074037870d001a1b4434c869b00521484208807900da01ac040825302cd0206006801d010201bc01385210a4e01b406a809b04d209e41f085ac810301bc00e800d0a221c340138e010f7a1a8a03ccbcf00df003429081f480d70034290824700d6017c219406b801a00741238c9d12be1c340138bcf1c021ef40cc401d803a01e402f800d0a22149c386802700d60bbc5e786d129961a6c34c806f010209a4ab492550149020603c805f0e1a00342938521003a01ac5e786d10d3250ec06a821103720e4a037d2bb03820c0c2a8406b80f2017c00e800d0a421444293870d004e01bc187806b2d3a18dc17786d129964ce433892bb00eb07dc2d6406b804e0034288807900de007402f8bcf01aa1c3436886990d36532c1778029037e1f5418b8527010209a404492bb0aa205e404d8075016e033c2cc806b0e120f543f88104810302e4ab49255060606ea037c01d001a1444037407985e20072037cc8d15c500869e18146803b007401485ae803b003429081f50a221c3401381db003a042416e802107ce0fb41f4853f0016003c245841905ba1c740fa83ef031603ec2cf87dd24490086013801d05ba0034084852103ea076c01081f50b590086006852100410076006852103ea076c00e867504160fb40b48fb2803b003429085110a4e1c34187801d028a203c06381d100de0fb47d9401d801a14845038fbe801b1b5c0ff8471004e1b5c0cd80bf0c0e033c1538203005216bc9b185e90bce08f4979870d03be321421c800d002a00740e486fb029e060c03c810b0f0602020cdc0d5047a4bca085c797111e324a07dd45514b501e6295807881670c3c04683c502160ea41bb819b1a5e03ec66380b284a75a74979828701e202e605c828706a109461ed917a849b4bcc06a424b875a595a122c1230bb604e2121c33705a243da11fc26b013507e62cf833a80eb01d411f81f880eb017c2bb870d0da2517c238870d00be1b4434d929d29961b5c01380bf0e5601d4180817105de076a0fcc05f2196532c38680270e9e2f3495d81f90d36274c94e80f7061d08fe036823d80be1b5a119c2c9053d07ee00a81fb0489085610a90ca845f19843b782f68453083c29142258c5e095210ac6b9015f39c410e80ae83e307c435990ba80270d0400941ad9d7e3b0c21e8ebc834b019c03480dc82f7186c108413380d2019c07140f7834a087407b4131835a05ec09883790265022e136808a84270874015420b9d22169c7e0420783c2080612380d4836309a401280d482b300942d74113843a42ba059c70912c5006e00d88c4815b0c5c02c408185b20202037c70b089e2dec1a586d302b25372014c02903620caa014c05f0dae229c34d80b31162532c3859369068e01bc013811314a606d406a80ad0106080492a80bf039e0a8c29380470052119a100ccf5017d044e02f840880df02cc089802700dd044e059805f114e22c434c8343132a0fa2059c113114e1a7c01381210402132c5298025287603541a480ad2c8602cc0e7420182261022084c109078900deabd803680f713fc03d403d888e00f207fc6f701fd07f61308ace82df0984466412582de080208ec125062102ce08e80b2805300a423084630c4a113c3ba85ac83af078405f85f103ae07d42d7805f04ce026c0fe86070a4214a4295936318521e14103831f1416495c2eb82d918c9081e30380cf040e131c10f8df6840f1e3ca5a84af0e924a7a0fec2030135075e0fe81d68407098c67a41fd8be24d8c13381f5098a1e3c02f87112676078405f809b2b9e32141c182d7063631540fe41ff83c2026a0fec5d705bd044e02f81b0818b031408941f583ea017c0fe87af27f507f62d781f580be252a0f0c05f25e5075e2f8805f03ad060e0fe809a81c3060c0f0832f063a03820ccc1990479029605281ba822b2c54031811483b7009c9c392bb247e144438694cb03f214840ed41f3871200da0f7c27f013500c61a08287040500b6018802f0059034e10e820f176d) (ReplayFast.packedGroup 6 0x4d2044c0b500ba1a840da8120810f017c00dc01b008d01a6006812128a24c3c62a92fd0825019e04c8c7a8003019c034800081030864705406d834a047c0318afa80d71a8411886c480cb03541e4809a80c3211c86f404d815a007a01dc89f05e100e63fc809a80570f0c15d40138076003e03680790cca081c2d785a50026003c189938700d5004e03c806d0b4a19942d7802b040e004c917825711a9004e03680790cca16bc2d293870056081c030400f84f201e43328081001e0f04009804d098d004e00782070072004c040404d80aa091c3be834e801f081c01c83130102091c006804d010e022400780650a4214ac0c0930f02610226006827900f219941238935030a258411c8981039a4c3c0d384c6809b0034123804d0506021e10b8086809b01e4332834d01120134263408980f219941a68055060a1c1a043c20700aa148c7ea404d84f609e402a824713be1df41b1852d081500e613c8081016a09ec12380d500720132040c0551fa501fe66582731bd501e603c8009040101ee17590f3032901e6099806c80eb00e4025406d801a20f4123806d01a901be0ac80d480db081c02a81592195015602a806d040e257a036c247061901ae096841b12d200ac87782492099015612380d5072600d401c827f04fa013600f83c30782012e025817b032900e60108035849e554a010c021198a148412d40218866331401a8195004201740e58009069e00dc3bf82ce806f09e41c9403580420e4c13c8021072608ec15c817f00ba00341778161068206340a0889d03fa0f0c1c98129062e078414c86c3051600d432084b70aee249422780a10b321f54307881f0f260bf403180fc804307844ad8166803f0b541788194801f0234000800f03ca024400685f11682177c00f8a9f198a4e7200fc00f00322cfc0f2800d1682177c0008091003e027c59c84fd0d26067431686ff109e1f4ca8a80c2803f003c00c8b3f03ca00345a085df0002070c58183bd071e1e9441694e90fa9003e000800f006e008401c804d003e2a4402a800d160d01563808509073204fc412884f2699007e0108039009a00dc0078cc50002023c00680090be22a849ce801e809b2aac0048aba804300dc0108039876a035201bc5d90bba003455e4021804200342f88001001e023c662819d006e2a8c282950e806f067400685f10002003c0478cc50a06543a010c00f00022a440068b070fea04fc42788630041003e06a8039001e17740008091009a003402a8af91daa207c4138779107201ac0ca969d006e2bba035c37b2c6d015600785dd00720134006809f167a1c549ad85f1039600040488119072613d476a83f5033a209459587d30db2114c29095b8809b1c5400781cb007219949618317032e332440f8839009a067201cc0190002019c589401f801a2d0a007c00f1576006600480d4801f003455e85d91daa207441680d50e02027c0358ab70d261afc3168ab280030034091801f0002037c00c8137001e0e5c0ca828700aa03ca007c00d0246007c00480e3011a04e42ec800f01ae154c42688212802043a00fc08d001e035c00080df00f6037200cc00d0246091409c87010002037c1cc800f01ae14049df884d1042002476a80e2801f006400681230002037c0468509001e04dc1228399007204e200cc00d0246000406f808d001e331409b82450be202540a3800901c618b4799400f82720034091800f01e6000406f8019032a015406e8391003d015609c800901c65a741fd811701c9006600080df001a048c1cb8139001e03cc00c80dd003f007c9ba40198272002407183fb0b4218bc19a954e801f003c0068122801f0064007403981ba06fc0e34019821e000406f808d0a1204e42ec83850ed2213441095d90271003ea3e812a8003003c004800d0002065409180e30c5e015409c810f0b3e330c09b92f3050e0c5c61580f2801f051c00681230002065406e838b00aa003c00c86330072035c27c80d9062e057c1b880e08073144c0068123000200641b7803880ab0034091869502561a4c06b809f001e051a000c06f011a04e400681230bb201d402a8711028e00642818001001e1954262812b097a1a5425380d7109e2114036814d0f421e64236835f279616740d98223083e05d408d808680eb04e4b23969d050e038c07280f30b4217ec060881b10c901be0468139026e1774006812301aa591cb4e92f301c6039418b86490c3e18b40a3405581c6051c09c808d0bb2000431694e91096213441c8821041a043a01cc0e3000204e40ca815f021e07e4046401981d6003c0958001039a04e40468503094e213c3d096ab01ae144c0aa810f16020942007c0d500020374007947d01ae13e40a993c70d221ab4008819503ae18cc01c80d8801f000409c80f30bf6023400792f101ad003e0a982370a2605bc3f0400181ba0de4095838f026e0e2c0ca86ad0272073404685d9002203cc000800f2682315400c811b01ae03242698126801f02340a98237027202a400780c900fe049c269820501ad003e05481950e4e055a000c1390d5a0e2c0ca838f026e0de4095801101e617ec04685d9039a0e9438093d9001e02a40518175029603ac3f380e50c9e035c3498000801f07341bc812b27b204e42fd838f026e02342ec838b032a0e9438086ad18aa035c3498055027a)))) (q (q (ReplayFast.packedGroup 6 0x13200cc00505de14840148343068e00e40f7887d007e02c40b885ff02b6499c0ae8d93003100ce0058195000a00cc028806080d3432c043938516ce03dc22380b11fba15340694061800216bc026c247003a0654002932905dd00ce0058195006609a400280610099015e0518056809b002c0ca8033009a09a2028c07305dd00be017800b032a0014030805080af026c02c835104fa060c0e685ca80a3002c017804d832a00140d482ee805f01440058195048e09a4019802f068e06d4014823104f6013402b84570cfe201c25e8dd680af000400e404d831e4272017c19504d2091c000802f0ade07ac3b1879f000a015c1438a51009a16b49c24057832a091c134803300020074a31802f0ade07ac3b287b7000a0bbc1a882f726361ce48618b67031216ea00ed0cb113200740434051801601440ca8057000a018602e82ee80b357a404d405780820654002815b00d20bba028c26928760654025c0330ea1002e00282c1009603b4134804f0496003c107857b04ee13242c5927f00720144937800b03f60f049ec8422809f003c109404b800a235a003c02f045215bc9c281eb00de1b1c0038eaf0ec61ae43cf83a1073a058c1aa8d1e806f0354a1d821300460f041da839304d6432c44c801b108e4abcae28763006e1e7c02583e0800f00142bc806f0b2e1b1c0038eae809b00cc03786c7010e3abc35c946304960b0412383b5068201e41ce816306aa02e2025c16307410116007820f0af500b6aa18b0c801f00141718232800b003c0028149000a50ec00781950132084a00fc30b0ea1003e00793870009003e16080052876007c1c980d5076a093402f82e907820f0c91e80850046084c0f587630f3e0084019827f04fa012c1aa93410c6e1f841cd839d0a32003a010c085247a008c016401f85820014a1d8247003e0ed414381e100420ba4001923d010a00b60f5821300fe006c44c876302d639a2010c01f050e076200fc01f000a50ec02f8039003600040068114803f026c00282f128763f4c80a87f8801f086c09286b90ead001601085af000a0084016800f0042009406a8077005200140eb87f904fa007c07c80e7247d00b601480050042075c0ca802d008a01f494a81b0808b02640d582e708f100b617c82e3012d003e2dc81dc800b0014174800f004f01340e7400f800a5334010400580ee003c0168077000a10cc143802105e216bc40395c1099605b49c180270eaa594a016c005008a0082002c02d0042148416081590b5e035401480011eb204543118267000a0b649c2402d8556008429082c100ee05642d78029005a0864000818f022a06f406682da805b16bc32b81e90cfa056406a8521044e06dc02b826904fe078a010c0210047081c02a82be804301dc0118021032a00b406a83c30426013c02c80ab04fe1dea02cc0990329013e010819504260b8c0118301015d00b6010802300ee0a1c0ca834906020222010c02300be0c5c03b826b05820ba402780d5076a0f041e18341000200b4019827d04fe012c010806116ce274c10f805880c30874030404f80460ba402780770102274c0e74081991a51f4a19404f8046017c2ae82c105d2079c3b092a70eca1edc18090cb010e02bc00d800103122d6c5b383b30942068453889d30a9a3f72011c24d00ee0a1c011819500da0cb44bf82e303a9008e4a582f10582020c29080230c52013a011c5210102008c4b9804f0286126ca088165169e11249c24083858202040008b6680ef01dc0ec805f010603e4045807d054a03c2045c07703b2026c185819501131decaea4087841e044a041c1d901360c2c1c9824700ee065404c8173000206ac420847880ff08745bc40799d5e1b1c166806e80ef07640da805f05820ba40008393048e026c1da8341061616bc016406f841e42c2016c56f03ce1d8c3cf8819005a5754865801b015e0e741aa943313a62d9c03b85312bae314a035c1f1035901a6049847d038901868ef80611e05019604d87f901a9018e008804280af09dc29081b6808f067cb5540438002010c0318abe8087000408640278136035451f806480370854aea40178b42061a00ac521024214ac294800d0036005400b81d7032a51442639473096212bc254840b017e029c22d8853013a3b1c13490f32d1a08bc1a7401b82424ca40ca85210036017ca66805d0cde1b5c02b80468037148400b8195004e075c02185af100e1e6c04d8069003603e482c94a5046206dc17681b080d3009c0eb811500d2188a021c02703ae14840ca8b83008601a666b879b0f81015e08a838b06fe014c9cf806c80a704bc0318af2808f29a402340438dae188c2eb8114803701fc20b801b0526090a00dc4ef20260b1c7ff4019a5fa082200bc01901aa00d403781d3002e148400d804305c1006e00681d7032a19bc08a801b044a01e200dc00d03ae0ec4462965b1086245a00bc00d03ae074c01a8195002e10849e980bf08b62dfc00983b0802f14843534015898a1c4400d80690e22006c3c7800b002a005c3aa805700a60d6c0e693d901ea154403d4069a81e267c343401b8cf653345d980890cf6533402f878f0e22002400681070a5603d42ff8069036a0d0c06a80830d4208c413c801b18aa1a8c97d83eb010e022a00dc52b084230840dd871100120034083806b07c2006c274808b8206) (ReplayFast.packedGroup 5 0x16bc0148159047e201c5a38005017e017462a8021001a1aac22b400580be000c2d78015100e0094929802902b25334a1d8027016a00fc3aa800b24ce08b40028634804f017c00185af0052056411f94cd0362003c0c7800a804b017c001943b299a009a011c2c1045500860318194803f03440ca401d858203b2002c0050cbd006e1608cd6803309ec021401586860652009c00520390046002900e801f08c4021400d8c0e010a003c32d00d9000e000800d022a001c00182c100220054007401180060b0400380130035001e00180110032001c29080050582005416596ad098a208c34b81ce80330004003802900060b040f9400f85820b2c007801c8027003c72d40118ea2004c00c805d0021006603287508027000c1608013002a006400ec0052baa019c057821705ca3cd200cc0030582004c00a8019001e0b2a00cc2c106920c0416080150595004e00182c102421c8c001401180060b044e082ce801f0c2c13e827f0055001e37c8003832a001c00780010032004c0b3801d050e000c02e801105dd00660ca8007001e0004009816700320076290800d1c6e045200cc2870006056c018401187860f04080828704fa09fc03a400f80220064007801101aa026c036819500020d440bb80c32baa432c00681150bb20de465c400f8022003c00cc0290036000408a400f832a0044aea80d501360d4400782ab046204740d7928c8023035404d8007032a09f413f87f9270e006443e801d06861a0401482ef039a0044338401d813603540ca87f9000e4e1c00c80a900ad006600281ed00da0c5c0a88019068600a492b86dd018656243d387930039006600080192ae21daa00ec3170002068c0de811527da01b418b84c5005a073a00cc0050186005c1104007800e00643a84007832a012c3a88007032a09a402e801d0eaa00c200ec005000e0654134805d05d2026c00e802914a6217c0c79028803b001c0ca8269007e01741748059045a002c007c00d031d001e0ca804b000a001c02481ce801700148144007832a0bbc003826b003e026a003c00500860a1c134804100b60bbc006800700161c44529868527ae03fc3a8400b80761d42003d293031e541c9918a5306a10016003805f0009001e0038005800a01ea003c00b01aa001c1a38025009e0652003c0d5000a000400c800f2876595c02283b5000a06541778035000e0074120895f02cd0076107806a801f084c0078023003200040108069003900860ca80d5000a008401a82ee8043035400c83b5006e008200cc05502cd002e0058195005e00cc3418521003202bc8658fdd007209849c395c5007a021a01cc6830002)) (q (ReplayFast.packedGroup 2 0x1b411f8001022a002c0088379072206f401080528017001419980290002045411f806d1eb201c419c8b0d1616002c010801f15e6011c587400b80da0ce4038811501862a4c3f1952c800b0094002801d004a017c00185af00520564002867f047e201ca6681b10032003c22b80231bad0016012805f0006) (q (ReplayFast.packedGroup 1 0x1c000801b0019001e004800b000a01b40038001005200441c58114801700140058001001a4bcc4a2400d818616bc00b8012801700149798029000a) (ReplayFast.packedGroup 0 0x800500be05640014005a5e6000606a80050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31988 : (runProg 6 (evenMask 217) (s31988,get4 s31988 0) p31988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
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
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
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
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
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
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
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
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h20 h44 h76 h82 h84 h88 h94 h100 h102 h104 h106 h112 h120 h122
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s31988 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3749,(R Z7219 u82 82),(R u1 Z4 1)⟩,⟨Z963,Z4676,(R Z7807 u122 122),Z963⟩,⟨Z1788,(R Z5376 u100 100),Z1788,Z1788⟩,⟨(R u127 Z2847 127),Z6454,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4008,(R Z7321 u94 94),(R u65 Z237 65)⟩,⟨Z1167,(R Z4874 u102 102),Z1167,Z1167⟩,⟨Z2121,(R Z5571 u106 106),Z2121,Z2121⟩,⟨Z3116,(R Z6710 u122 122),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z449 65),Z4186,(R Z7584 u94 94),(R u65 Z449 65)⟩,⟨Z1369,(R (R Z5005 u76 76) u106 106),Z1369,Z1369⟩,⟨Z2358,(R (R Z5759 u100 100) u102 102),Z2358,Z2358⟩,⟨(R u63 Z3266 63),Z6997,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z708,(R Z4460 u120 120),(R (R Z7696 u94 94) u122 122),Z708⟩,⟨Z1508,(R Z5145 u120 120),Z1508,Z1508⟩,⟨(R u49 Z2609 49),Z6147,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3540,(R Z7118 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R (R Z7237 u82 82) u122 122),(R u65 Z30 65)⟩,⟨(R (R u20 Z992 20) u24 24),(R Z4740 u76 76),Z7838,(R (R u20 Z992 20) u24 24)⟩,⟨Z1873,Z5419,Z1873,Z1873⟩,⟨(R u113 Z2952 113),(R Z6521 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z275,(R Z4050 u76 76),(R Z7351 u94 94),Z275⟩,⟨Z1247,(R Z4919 u76 76),Z1247,Z1247⟩,⟨Z2156,(R (R Z5610 u100 100) u106 106),Z2156,Z2156⟩,⟨(R u127 Z3162 127),(R Z6905 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4292,(R (R Z7626 u44 44) u122 122),(R (R Z508 u76 76) u106 106)⟩,⟨(R u20 Z1399 20),(R (R Z5027 u76 76) u102 102),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u112 (R u104 Z2491 104) 112),(R (R Z5797 u102 102) u106 106),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3324,(R Z7027 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z737 15),(R Z4504 u120 120),(R Z7727 u94 94),(R u15 Z737 15)⟩,⟨Z1526,Z5170,Z1526,Z1526⟩,⟨(R u20 Z2665 20),(R Z6198 u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3613,Z7139,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R (R Z7256 u82 82) u122 122),(R u65 Z68 65)⟩,⟨Z1072,Z4785,Z1072,Z1072⟩,⟨Z1932,Z5509,Z1932,Z1932⟩,⟨Z3018,(R Z6582 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z331 79),(R Z4090 u76 76),(R Z7389 u44 44),(R u79 Z331 79)⟩,⟨Z1288,(R (R Z4957 u76 76) u102 102),Z1288,Z1288⟩,⟨(R Z2240 u111 111),(R (R Z5673 u102 102) u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3199,Z6929,Z3199,Z3199⟩⟩,⟨⟨(R Z562 u76 76),(R Z4336 u102 102),Z7648,(R Z562 u76 76)⟩,⟨Z1421,(R (R Z5055 u76 76) u120 120),Z1421,Z1421⟩,⟨(R u113 Z2528 113),Z6030,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3420,(R Z7045 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4561 u100 100) u106 106),Z7745,(R u15 Z761 15)⟩,⟨(R u88 Z1649 88),Z5328,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2731 113),(R (R Z6231 u82 82) u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3649,(R Z7165 u44 44),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z155 4) 20),Z3911,(R Z7281 u82 82),(R u20 (R u4 Z155 4) 20)⟩,⟨(R u88 Z1105 88),(R Z4828 u100 100),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u104 Z2009 104),Z5540,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3063 127),Z6663,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4132,Z7451,(R u88 Z393 88)⟩,⟨Z1305,(R Z4980 u76 76),Z1305,Z1305⟩,⟨Z2331,(R Z5723 u102 102),Z2331,Z2331⟩,⟨(R u63 Z3237 63),(R Z6977 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z669,Z4404,(R Z7679 u44 44),Z669⟩,⟨Z1490,(R Z5105 u100 100),Z1490,Z1490⟩,⟨(R u49 Z2544 49),Z6079,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3491,Z7095,Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4610 u102 102) u120 120),(R Z7767 u122 122),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1735,Z5352,Z1735,Z1735⟩,⟨Z2775,(R Z6290 u122 122),Z2775,Z2775⟩,⟨Z3699,(R Z7186 u82 82),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3767,(R Z7224 u82 82),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R Z4700 u120 120),(R (R Z7811 u44 44) u122 122),(R Z967 u84 84)⟩,⟨Z1809,(R Z5381 u100 100),Z1809,Z1809⟩,⟨(R Z2855 u120 120),Z6479,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z247,Z4020,(R Z7331 u122 122),Z247⟩,⟨(R u88 Z1211 88),Z4897,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R Z2133 u106 106),Z5580,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3120 u122 122),(R Z6890 u94 94),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z471,Z4260,Z7593,Z471⟩,⟨Z1376,(R (R (R Z5012 u76 76) u100 100) u102 102),Z1376,Z1376⟩,⟨Z2368,(R Z5766 u100 100),Z2368,Z2368⟩,⟨(R u63 Z3273 63),Z7001,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4470,(R Z7708 u94 94),(R Z718 u94 94)⟩,⟨Z1512,(R Z5149 u100 100),Z1512,Z1512⟩,⟨(R u113 Z2623 113),Z6159,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3557,(R Z7125 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z35,Z3842,(R (R (R Z7243 u44 44) u82 82) u94 94),Z35⟩,⟨Z1038,(R (R Z4744 u76 76) u106 106),(R Z7842 u122 122),Z1038⟩,⟨Z1892,Z5429,Z1892,Z1892⟩,⟨(R u113 Z2958 113),(R (R Z6530 u94 94) u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z290,(R Z4062 u76 76),Z7356,Z290⟩,⟨Z1260,(R Z4939 u76 76),Z1260,Z1260⟩,⟨Z2217,(R (R Z5618 u102 102) u106 106),Z2217,Z2217⟩,⟨(R u127 Z3166 127),(R Z6909 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z512,(R Z4304 u120 120),(R Z7633 u94 94),Z512⟩,⟨(R u20 Z1403 20),(R Z5034 u76 76),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u112 (R u104 Z2497 104) 112),(R Z5802 u102 102),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨Z3372,Z7031,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z743 79),(R Z4516 u100 100),(R (R Z7731 u94 94) u122 122),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5177 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z6210 u82 82),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3617,Z7146,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3875,(R Z7262 u82 82),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1081,(R Z4790 u102 102),Z1081,Z1081⟩,⟨Z1942,Z5519,Z1942,Z1942⟩,⟨(R u63 Z3025 63),Z6595,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4098 u76 76),(R Z7394 u122 122),(R u79 Z341 79)⟩,⟨Z1293,(R (R Z4963 u76 76) u120 120),Z1293,Z1293⟩,⟨Z2295,(R Z5706 u120 120),Z2295,Z2295⟩,⟨Z3203,Z6936,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z621 15),(R Z4358 u120 120),Z7652,(R u15 Z621 15)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5077,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2532 113),Z6038,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3437,(R Z7050 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z786 79),(R Z4572 u100 100),Z7755,(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5332,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),Z6246,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3665,(R Z7169 u122 122),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),(R Z3974 u76 76),(R (R (R Z7286 u44 44) u82 82) u122 122),(R u20 (R u4 Z161 4) 20)⟩,⟨(R (R Z1127 u82 82) u94 94),Z4848,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u112 (R u104 Z2065 104) 112),(R (R Z5544 u100 100) u106 106),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨Z3086,(R Z6678 u44 44),Z3086,Z3086⟩⟩,⟨⟨Z406,Z4140,(R Z7481 u44 44),Z406⟩,⟨Z1317,(R (R Z4984 u76 76) u106 106),Z1317,Z1317⟩,⟨Z2341,Z5730,Z2341,Z2341⟩,⟨(R u127 Z3248 127),(R Z6982 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z685,Z4420,Z7683,Z685⟩,⟨(R Z1494 u94 94),Z5114,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2548 49),Z6090,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3508,(R Z7102 u44 44),Z3508,Z3508⟩⟩,⟨⟨(R u20 Z879 20),(R Z4624 u106 106),(R Z7782 u44 44),(R u20 Z879 20)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5360 u120 120),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z2797,Z6311,Z2797,Z2797⟩,⟨Z3706,(R Z7192 u82 82),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R Z7228 u82 82),(R u65 Z22 65)⟩,⟨(R u20 Z974 20),(R Z4728 u120 120),Z7815,(R u20 Z974 20)⟩,⟨(R Z1814 u100 100),(R (R Z5387 u102 102) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6491 u122 122),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z263,Z4028,Z7339,Z263⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),(R Z4910 u76 76),(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨Z2142,Z5587,Z2142,Z2142⟩,⟨Z3124,(R Z6896 u44 44),Z3124,Z3124⟩⟩,⟨⟨Z482,(R Z4274 u100 100),(R Z7604 u122 122),Z482⟩,⟨Z1390,(R (R (R Z5018 u76 76) u100 100) u120 120),Z1390,Z1390⟩,⟨(R u112 Z2377 112),(R (R Z5773 u100 100) u106 106),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7012,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4480 u102 102),(R (R Z7718 u44 44) u94 94),(R Z722 u94 94)⟩,⟨Z1516,(R (R Z5154 u100 100) u120 120),Z1516,Z1516⟩,⟨(R u113 Z2634 113),(R Z6175 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3572,Z7129,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3849,(R (R (R Z7247 u82 82) u94 94) u122 122),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1051,(R Z4749 u76 76),(R (R Z7847 u44 44) u122 122),Z1051⟩,⟨Z1897,(R Z5457 u106 106),Z1897,Z1897⟩,⟨Z2981,(R Z6550 u44 44),Z2981,Z2981⟩⟩,⟨⟨(R Z297 u102 102),(R Z4070 u76 76),Z7360,(R Z297 u102 102)⟩,⟨Z1267,(R Z4944 u76 76),Z1267,Z1267⟩,⟨Z2224,(R Z5656 u106 106),Z2224,Z2224⟩,⟨Z3188,(R Z6914 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z524 15),Z4314,(R Z7639 u94 94),(R u15 Z524 15)⟩,⟨Z1407,(R (R (R Z5039 u76 76) u106 106) u120 120),Z1407,Z1407⟩,⟨(R u49 Z2511 49),(R (R Z5815 u102 102) u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3392,(R Z7035 u122 122),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z748 79),(R Z4528 u106 106),(R Z7736 u44 44),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5186,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u120 120),(R Z6218 u82 82),(R (R (R Z2699 u84 84) u100 100) u120 120),(R (R (R Z2699 u84 84) u100 100) u120 120)⟩,⟨Z3632,(R Z7151 u122 122),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R (R Z7267 u44 44) u82 82),(R u65 Z126 65)⟩,⟨Z1085,Z4813,Z1085,Z1085⟩,⟨(R Z1948 u40 40),(R Z5525 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z3045 127),Z6615,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z349,(R (R Z4110 u76 76) u120 120),Z7432,Z349⟩,⟨Z1297,(R Z4968 u76 76),Z1297,Z1297⟩,⟨Z2312,(R (R Z5710 u100 100) u106 106),Z2312,Z2312⟩,⟨(R (R Z3225 u94 94) u122 122),Z6944,(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z646 79),Z4374,(R Z7662 u44 44),(R u79 Z646 79)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5086,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2536 113),Z6055,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3455,(R Z7057 u94 94),Z3455,Z3455⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4584 u100 100),(R Z7759 u44 44),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5337 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2753,Z6258,Z2753,Z2753⟩,⟨Z3672,(R Z7175 u82 82),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3986,(R Z7290 u82 82),(R u1 Z206 1)⟩,⟨(R Z1151 u24 24),Z4858,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2086,(R Z5550 u100 100),Z2086,Z2086⟩,⟨(R Z3095 u44 44),(R (R Z6686 u44 44) u122 122),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4152 u100 100),(R Z7487 u122 122),(R u1 Z423 1)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),(R Z4991 u76 76),(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨(R Z2345 u111 111),(R Z5737 u106 106),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3253 127),(R Z6988 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z691,Z4428,(R Z7687 u122 122),Z691⟩,⟨Z1499,Z5127,Z1499,Z1499⟩,⟨(R u113 Z2568 113),(R Z6098 u122 122),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3524,Z7108,Z3524,Z3524⟩⟩,⟨⟨(R u20 Z923 20),Z4648,(R Z7789 u44 44),(R u20 Z923 20)⟩,⟨Z1770,(R Z5364 u102 102),Z1770,Z1770⟩,⟨(R (R Z2803 u102 102) u120 120),Z6338,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,⟨Z3722,(R Z7198 u82 82),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R (R Z7233 u44 44) u82 82),(R u65 Z26 65)⟩,⟨(R u20 (R u4 Z984 4) 20),(R Z4736 u76 76),(R Z7834 u44 44),(R u20 (R u4 Z984 4) 20)⟩,⟨(R u4 Z1828 4),(R (R Z5400 u106 106) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u49 Z2920 49),(R (R Z6514 u44 44) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z270,(R Z4040 u120 120),(R Z7343 u94 94),Z270⟩,⟨Z1235,(R (R Z4914 u76 76) u106 106),Z1235,Z1235⟩,⟨Z2146,(R Z5605 u120 120),Z2146,Z2146⟩,⟨(R u127 Z3151 127),(R Z6900 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z491,Z4282,(R Z7618 u44 44),Z491⟩,⟨Z1395,(R (R (R Z5022 u76 76) u102 102) u106 106),Z1395,Z1395⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z5787 u100 100) u120 120),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3318,(R Z7022 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z728 15),Z4492,(R (R Z7723 u44 44) u94 94),(R u15 Z728 15)⟩,⟨Z1520,(R (R Z5162 u102 102) u120 120),Z1520,Z1520⟩,⟨Z2647,(R (R Z6190 u82 82) u94 94),Z2647,Z2647⟩,⟨Z3589,Z7134,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R (R Z7252 u44 44) u82 82),(R u1 Z43 1)⟩,⟨Z1063,Z4757,(R Z7851 u122 122),Z1063⟩,⟨(R Z1922 u102 102),(R Z5471 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2988,Z6559,Z2988,Z2988⟩⟩,⟨⟨(R u15 Z308 15),(R Z4080 u76 76),Z7374,(R u15 Z308 15)⟩,⟨Z1283,(R (R Z4949 u76 76) u120 120),Z1283,Z1283⟩,⟨Z2235,(R (R Z5663 u100 100) u102 102),Z2235,Z2235⟩,⟨Z3195,Z6920,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z551 79),Z4326,Z7643,(R u79 Z551 79)⟩,⟨(R u20 Z1411 20),(R (R Z5048 u76 76) u120 120),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2524 49),(R Z5838 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,(R Z7041 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z754 79),Z4548,(R Z7740 u122 122),(R u79 Z754 79)⟩,⟨(R Z1628 u24 24),Z5313,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2713 49),(R Z6225 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3641,Z7161,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R (R Z7271 u82 82) u122 122),(R u65 Z130 65)⟩,⟨Z1095,(R Z4819 u106 106),Z1095,Z1095⟩,⟨(R Z2002 u40 40),(R Z5532 u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3056 127),Z6623,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4120 u76 76),(R Z7442 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1301,(R (R Z4972 u76 76) u106 106),Z1301,Z1301⟩,⟨Z2327,(R Z5715 u100 100),Z2327,Z2327⟩,⟨(R (R Z3229 u94 94) u122 122),(R Z6971 u94 94),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4388 u102 102),Z7674,(R u79 Z657 79)⟩,⟨Z1455,Z5101,Z1455,Z1455⟩,⟨(R u113 Z2540 113),Z6063,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3464,(R Z7063 u44 44),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4593 u102 102) u106 106),Z7763,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1712,Z5341,Z1712,Z1712⟩,⟨Z2767,Z6278,Z2767,Z2767⟩,⟨Z3683,(R Z7180 u82 82),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3996,(R Z7296 u94 94),(R u65 Z226 65)⟩,⟨(R u88 Z1158 88),(R Z4866 u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2096,Z5564,Z2096,Z2096⟩,⟨Z3106,Z6702,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z440 65),Z4168,(R Z7577 u122 122),(R u65 Z440 65)⟩,⟨Z1362,(R Z5001 u76 76),Z1362,Z1362⟩,⟨Z2354,(R (R Z5753 u100 100) u102 102),Z2354,Z2354⟩,⟨(R u127 Z3259 127),Z6992,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z695,(R Z4444 u106 106),(R (R Z7692 u44 44) u94 94),Z695⟩,⟨Z1504,Z5136,Z1504,Z1504⟩,⟨Z2594,(R Z6126 u94 94),Z2594,Z2594⟩,⟨Z3534,Z7114,Z3534,Z3534⟩⟩,⟨⟨Z937,(R (R Z4664 u106 106) u120 120),Z7794,Z937⟩,⟨Z1782,Z5372,Z1782,Z1782⟩,⟨(R u63 Z2814 63),Z6411,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3741,(R Z7215 u82 82),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R Z7221 u82 82),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R Z4684 u120 120),(R Z7808 u44 44),(R Z964 u84 84)⟩,⟨Z1789,(R Z5377 u100 100),Z1789,Z1789⟩,⟨(R u127 Z2849 127),Z6455,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4012 u100 100),Z7322,(R u65 Z238 65)⟩,⟨Z1171,(R Z4876 u106 106),Z1171,Z1171⟩,⟨Z2125,Z5575,Z2125,Z2125⟩,⟨Z3117,(R Z6884 u82 82),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z450 65),Z4188,(R Z7585 u94 94),(R u65 Z450 65)⟩,⟨Z1370,(R (R Z5009 u76 76) u120 120),Z1370,Z1370⟩,⟨Z2365,(R (R Z5760 u100 100) u102 102),Z2365,Z2365⟩,⟨(R u63 Z3268 63),Z6998,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z710,Z4464,(R (R Z7700 u44 44) u94 94),Z710⟩,⟨Z1509,Z5146,Z1509,Z1509⟩,⟨(R u49 Z2610 49),(R Z6150 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3542,(R Z7122 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R (R Z7238 u82 82) u94 94),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z4741 u76 76) u100 100),(R Z7839 u122 122),Z1023⟩,⟨Z1874,Z5420,Z1874,Z1874⟩,⟨(R u113 Z2953 113),(R Z6522 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z281,(R Z4052 u76 76),(R (R Z7352 u94 94) u122 122),Z281⟩,⟨Z1248,(R Z4920 u76 76),Z1248,Z1248⟩,⟨Z2189,(R Z5611 u100 100),Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R (R Z6906 u82 82) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4294,Z7627,(R (R Z509 u76 76) u106 106)⟩,⟨Z1400,(R (R Z5028 u76 76) u102 102),Z1400,Z1400⟩,⟨(R u112 Z2492 112),(R (R (R Z5799 u102 102) u106 106) u120 120),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3325,(R Z7028 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z738 15),Z4510,(R Z7728 u94 94),(R u15 Z738 15)⟩,⟨Z1553,(R Z5173 u106 106),Z1553,Z1553⟩,⟨(R u20 Z2666 20),(R Z6199 u82 82),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3614,Z7141,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R Z7259 u82 82),(R u65 Z70 65)⟩,⟨Z1074,Z4787,Z1074,Z1074⟩,⟨Z1933,Z5510,Z1933,Z1933⟩,⟨(R u63 Z3019 63),(R Z6583 u44 44),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4092 u76 76),(R Z7390 u44 44),(R u79 Z334 79)⟩,⟨Z1289,(R Z4958 u76 76),Z1289,Z1289⟩,⟨(R Z2241 u111 111),(R Z5679 u102 102),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3200,Z6930,Z3200,Z3200⟩⟩,⟨⟨(R u4 Z567 4),(R Z4342 u106 106),Z7649,(R u4 Z567 4)⟩,⟨Z1424,(R Z5056 u76 76),Z1424,Z1424⟩,⟨(R u113 Z2529 113),Z6031,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3432,(R Z7047 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4563 u100 100) u106 106),Z7746,(R u15 Z763 15)⟩,⟨(R u88 Z1650 88),Z5329,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2732 113),Z6234,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3651,(R (R Z7166 u44 44) u122 122),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z158 4) 20),Z3922,(R (R Z7282 u82 82) u122 122),(R u20 (R u4 Z158 4) 20)⟩,⟨(R u88 Z1106 88),(R Z4831 u106 106),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u104 Z2010 104),Z5541,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3068,Z6667,Z3068,Z3068⟩⟩,⟨⟨(R u104 Z394 104),Z4134,Z7458,(R u104 Z394 104)⟩,⟨Z1306,(R (R Z4981 u76 76) u100 100),Z1306,Z1306⟩,⟨Z2338,(R Z5724 u102 102),Z2338,Z2338⟩,⟨(R u63 Z3238 63),Z6978,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z671,(R Z4412 u120 120),(R Z7680 u44 44),Z671⟩,⟨Z1491,(R Z5108 u106 106),Z1491,Z1491⟩,⟨(R u49 Z2545 49),(R Z6082 u44 44),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3493,(R Z7096 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4612 u102 102) u120 120),(R Z7768 u122 122),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1736,(R Z5353 u100 100),Z1736,Z1736⟩,⟨Z2776,Z6303,Z2776,Z2776⟩,⟨Z3701,(R (R Z7187 u82 82) u122 122),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3771,(R Z7225 u82 82),(R u65 Z19 65)⟩,⟨Z969,Z4704,Z7812,Z969⟩,⟨Z1811,(R Z5382 u102 102),Z1811,Z1811⟩,⟨(R Z2880 u40 40),Z6482,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z256,(R Z4022 u106 106),(R Z7332 u94 94),Z256⟩,⟨(R u88 Z1216 88),(R Z4905 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2134 u106 106),(R Z5584 u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3121 u122 122),Z6891,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z472,Z4262,Z7594,Z472⟩,⟨Z1381,(R (R (R Z5014 u76 76) u100 100) u106 106),Z1381,Z1381⟩,⟨(R Z2369 u48 48),(R (R Z5769 u100 100) u106 106),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3291 127),Z7006,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z719,Z4472,(R Z7709 u94 94),Z719⟩,⟨Z1513,(R (R Z5150 u100 100) u106 106),Z1513,Z1513⟩,⟨(R u113 Z2624 113),Z6163,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3559,(R Z7126 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3845,(R (R Z7244 u82 82) u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1044,(R Z4745 u76 76),(R Z7843 u44 44),Z1044⟩,⟨Z1893,Z5430,Z1893,Z1893⟩,⟨(R Z2961 u122 122),Z6535,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z294,(R Z4064 u76 76),(R Z7357 u44 44),Z294⟩,⟨Z1262,(R Z4941 u76 76),Z1262,Z1262⟩,⟨Z2218,(R Z5636 u106 106),Z2218,Z2218⟩,⟨Z3175,(R Z6911 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z513 15),Z4306,(R Z7635 u94 94),(R u15 Z513 15)⟩,⟨Z1404,(R Z5035 u76 76),Z1404,Z1404⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z5806 u102 102),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3375,Z7032,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z744 79),(R Z4518 u102 102),(R (R Z7732 u94 94) u122 122),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5180 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u120 120),(R Z6211 u82 82),(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R (R Z2696 u84 84) u100 100) u120 120)⟩,⟨Z3618,(R Z7147 u44 44),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3876,(R Z7263 u82 82),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1082,(R Z4792 u106 106),Z1082,Z1082⟩,⟨Z1943,Z5520,Z1943,Z1943⟩,⟨(R u63 Z3031 63),Z6607,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4100 u76 76),Z7395,(R u79 Z343 79)⟩,⟨Z1294,(R Z4964 u76 76),Z1294,Z1294⟩,⟨Z2300,Z5707,Z2300,Z2300⟩,⟨Z3211,Z6937,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z622 15),Z4362,Z7654,(R u15 Z622 15)⟩,⟨(R Z1442 u84 84),(R Z5078 u100 100),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2533 113),Z6042,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3451,(R Z7051 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4577 u100 100) u120 120),Z7756,(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5333 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),(R Z6250 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3666,Z7170,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z194,(R Z3976 u76 76),(R Z7287 u82 82),Z194⟩,⟨Z1129,(R Z4849 u100 100),Z1129,Z1129⟩,⟨(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),(R Z5546 u100 100),(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120)⟩,⟨(R Z3092 u44 44),(R Z6679 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z408 1),Z4142,Z7484,(R u1 Z408 1)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R Z4988 u76 76) u120 120),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨(R Z2342 u111 111),(R Z5732 u106 106),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3249 127),(R Z6984 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z688,Z4422,(R Z7684 u122 122),Z688⟩,⟨(R Z1495 u94 94),(R Z5117 u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2549 49),Z6091,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3512,Z7104,Z3512,Z3512⟩⟩,⟨⟨Z889,Z4628,Z7783,Z889⟩,⟨(R (R Z1761 u100 100) u102 102),Z5361,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6330 u44 44),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3716,(R Z7193 u82 82),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R Z7229 u82 82),(R u65 Z23 65)⟩,⟨(R u20 (R u4 Z978 4) 20),Z4732,(R Z7816 u122 122),(R u20 (R u4 Z978 4) 20)⟩,⟨(R Z1815 u100 100),(R Z5388 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6494 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z265,Z4030,Z7340,Z265⟩,⟨(R (R u88 Z1232 88) u120 120),(R (R Z4911 u76 76) u100 100),(R (R u88 Z1232 88) u120 120),(R (R u88 Z1232 88) u120 120)⟩,⟨Z2143,(R Z5598 u100 100),Z2143,Z2143⟩,⟨(R u63 Z3127 63),Z6897,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z483,(R Z4276 u100 100),Z7608,Z483⟩,⟨Z1392,(R (R Z5019 u76 76) u100 100),Z1392,Z1392⟩,⟨(R u112 Z2378 112),(R (R Z5780 u100 100) u120 120),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3297 127),Z7013,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4482,(R Z7719 u94 94),(R Z723 u94 94)⟩,⟨Z1517,(R Z5155 u100 100),Z1517,Z1517⟩,⟨(R u113 Z2635 113),(R Z6182 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,Z7131,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R Z7248 u82 82),(R u1 Z40 1)⟩,⟨Z1052,(R Z4750 u76 76),(R (R Z7848 u44 44) u122 122),Z1052⟩,⟨(R Z1918 u102 102),(R (R Z5464 u100 100) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2984,(R Z6551 u44 44),Z2984,Z2984⟩⟩,⟨⟨(R Z298 u102 102),(R Z4072 u76 76),(R Z7361 u122 122),(R Z298 u102 102)⟩,⟨Z1273,(R (R Z4945 u76 76) u106 106),Z1273,Z1273⟩,⟨Z2225,(R Z5660 u120 120),Z2225,Z2225⟩,⟨Z3190,(R Z6915 u82 82),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z529 15),Z4318,(R Z7640 u94 94),(R u15 Z529 15)⟩,⟨(R u20 Z1408 20),(R (R Z5040 u76 76) u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2514 49),(R Z5816 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3393,(R Z7036 u122 122),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z749 79),Z4532,Z7737,(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5190 u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,(R Z6219 u82 82),Z2700,Z2700⟩,⟨Z3635,(R Z7158 u44 44),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R Z7268 u82 82),(R u65 Z127 65)⟩,⟨Z1086,Z4815,Z1086,Z1086⟩,⟨(R Z1950 u40 40),(R Z5529 u120 120),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z3049 127),Z6618,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z353,(R (R Z4112 u76 76) u120 120),(R Z7434 u94 94),Z353⟩,⟨Z1298,(R (R Z4969 u76 76) u100 100),Z1298,Z1298⟩,⟨Z2318,(R Z5711 u100 100),Z2318,Z2318⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z6960 u94 94),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z647 79),Z4378,Z7663,(R u79 Z647 79)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5087,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2537 113),(R Z6058 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3456,Z7058,Z3456,Z3456⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4586 u100 100),(R Z7760 u44 44),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5338,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2756,Z6262,Z2756,Z2756⟩,⟨Z3677,(R Z7176 u82 82),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3988,(R (R Z7291 u82 82) u122 122),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),(R (R Z4859 u100 100) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2087,(R (R Z5552 u102 102) u106 106),Z2087,Z2087⟩,⟨(R Z3096 u44 44),(R (R Z6687 u44 44) u122 122),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4156 u102 102),(R Z7567 u94 94),(R u1 Z426 1)⟩,⟨Z1341,(R (R Z4992 u76 76) u100 100),Z1341,Z1341⟩,⟨(R Z2347 u111 111),(R Z5750 u120 120),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3254 127),(R Z6989 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z692,(R Z4432 u100 100),(R Z7688 u94 94),Z692⟩,⟨Z1501,(R Z5128 u100 100),Z1501,Z1501⟩,⟨(R u113 Z2570 113),(R Z6102 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3525,Z7109,Z3525,Z3525⟩⟩,⟨⟨(R u20 Z924 20),(R Z4652 u106 106),Z7791,(R u20 Z924 20)⟩,⟨Z1771,(R Z5366 u106 106),Z1771,Z1771⟩,⟨(R Z2804 u102 102),Z6343,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3733,(R Z7199 u82 82),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R Z7234 u82 82),(R u65 Z27 65)⟩,⟨(R u20 Z985 20),(R Z4737 u76 76),(R Z7835 u44 44),(R u20 Z985 20)⟩,⟨(R u4 Z1834 4),(R Z5402 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u49 Z2921 49),(R (R Z6515 u44 44) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z271,Z4042,(R Z7347 u94 94),Z271⟩,⟨Z1236,(R Z4915 u76 76),Z1236,Z1236⟩,⟨Z2153,Z5606,Z2153,Z2153⟩,⟨(R u127 Z3152 127),(R Z6901 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z502,Z4284,Z7619,Z502⟩,⟨(R u20 Z1396 20),(R (R Z5023 u76 76) u102 102),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5788 u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3319,Z7023,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z731 15),Z4494,(R (R Z7724 u44 44) u94 94),(R u15 Z731 15)⟩,⟨Z1521,(R Z5163 u102 102),Z1521,Z1521⟩,⟨Z2655,(R (R Z6191 u82 82) u94 94),Z2655,Z2655⟩,⟨Z3591,Z7135,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R Z7253 u82 82),(R u1 Z44 1)⟩,⟨Z1064,(R Z4758 u100 100),(R Z7852 u122 122),Z1064⟩,⟨Z1929,(R (R Z5474 u102 102) u106 106),Z1929,Z1929⟩,⟨Z2989,Z6563,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4084 u76 76) u100 100),Z7375,(R u15 Z309 15)⟩,⟨Z1285,(R Z4950 u76 76),Z1285,Z1285⟩,⟨(R Z2236 u111 111),(R (R Z5665 u100 100) u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3196,(R Z6921 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z555 79),Z4328,Z7644,(R u79 Z555 79)⟩,⟨(R u20 Z1412 20),(R Z5049 u76 76),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2525 113),(R Z5846 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3412,(R (R Z7042 u82 82) u94 94),Z3412,Z3412⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4552,Z7742,(R (R u79 Z757 79) u111 111)⟩,⟨Z1629,Z5315,Z1629,Z1629⟩,⟨(R u49 Z2718 49),(R Z6226 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3642,(R Z7162 u122 122),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3884,(R (R Z7278 u44 44) u82 82),(R Z139 u68 68)⟩,⟨Z1096,Z4824,Z1096,Z1096⟩,⟨(R u104 Z2004 104),(R Z5533 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3057 127),(R Z6654 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4126,(R (R Z7443 u94 94) u122 122),(R u88 Z382 88)⟩,⟨Z1302,(R (R Z4976 u76 76) u120 120),Z1302,Z1302⟩,⟨Z2328,(R Z5716 u100 100),Z2328,Z2328⟩,⟨(R u63 Z3232 63),Z6972,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4392,Z7675,(R u79 Z658 79)⟩,⟨Z1465,Z5102,Z1465,Z1465⟩,⟨Z2541,Z6067,Z2541,Z2541⟩,⟨Z3465,Z7065,Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4596 u102 102) u106 106),Z7764,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1723,(R Z5342 u100 100),Z1723,Z1723⟩,⟨Z2768,Z6282,Z2768,Z2768⟩,⟨Z3686,(R (R Z7183 u44 44) u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3998,Z7297,(R u65 Z227 65)⟩,⟨(R u88 Z1159 88),(R Z4867 u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2104,(R Z5566 u106 106),Z2104,Z2104⟩,⟨Z3107,Z6703,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z441 65),(R Z4178 u120 120),(R Z7578 u94 94),(R u65 Z441 65)⟩,⟨Z1363,(R (R Z5002 u76 76) u100 100),Z1363,Z1363⟩,⟨Z2355,(R (R (R Z5754 u100 100) u102 102) u106 106),Z2355,Z2355⟩,⟨(R u127 Z3261 127),Z6993,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z702,Z4450,(R Z7693 u94 94),Z702⟩,⟨Z1505,Z5137,Z1505,Z1505⟩,⟨(R u49 Z2597 49),Z6131,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3536,Z7115,Z3536,Z3536⟩⟩,⟨⟨Z960,(R Z4668 u106 106),(R Z7795 u122 122),Z960⟩,⟨Z1783,(R (R Z5373 u100 100) u102 102),Z1783,Z1783⟩,⟨(R u63 Z2815 63),(R Z6430 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3742,(R (R Z7216 u82 82) u94 94),Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R (R Z7222 u44 44) u82 82),(R u1 Z8 1)⟩,⟨(R Z965 u84 84),Z4692,(R Z7809 u44 44),(R Z965 u84 84)⟩,⟨Z1791,(R (R Z5379 u100 100) u120 120),Z1791,Z1791⟩,⟨(R u127 Z2850 127),Z6463,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4014 u102 102),Z7324,(R u65 Z239 65)⟩,⟨Z1181,(R Z4884 u106 106),Z1181,Z1181⟩,⟨(R Z2130 u106 106),Z5576,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3118 u122 122),Z6885,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u65 Z452 65),Z4254,(R (R Z7587 u94 94) u122 122),(R u65 Z452 65)⟩,⟨Z1371,(R Z5010 u76 76),Z1371,Z1371⟩,⟨Z2366,(R (R Z5761 u100 100) u106 106),Z2366,Z2366⟩,⟨(R u63 Z3269 63),Z6999,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z712,Z4466,(R Z7702 u94 94),Z712⟩,⟨Z1510,Z5147,Z1510,Z1510⟩,⟨(R u113 Z2621 113),(R Z6151 u44 44),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3543,(R (R Z7123 u44 44) u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,(R (R Z7240 u82 82) u94 94),(R u65 Z32 65)⟩,⟨Z1025,(R (R Z4742 u76 76) u102 102),Z7840,Z1025⟩,⟨Z1875,(R Z5421 u100 100),Z1875,Z1875⟩,⟨(R u113 Z2955 113),(R Z6526 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z284,(R Z4058 u76 76),Z7353,Z284⟩,⟨Z1257,(R Z4937 u76 76),Z1257,Z1257⟩,⟨(R Z2212 u44 44),(R (R Z5614 u100 100) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3164 127),(R Z6907 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4296,(R Z7629 u122 122),(R Z510 u106 106)⟩,⟨Z1401,(R (R Z5029 u76 76) u106 106),Z1401,Z1401⟩,⟨(R u112 (R u104 Z2494 104) 112),(R (R Z5800 u102 102) u106 106),(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨Z3326,(R Z7029 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z741 15),Z4512,(R (R Z7729 u94 94) u122 122),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5175 u106 106) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u20 Z2667 20),(R Z6202 u82 82),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3615,Z7142,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3873,(R (R Z7260 u44 44) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1075,Z4788,Z1075,Z1075⟩,⟨Z1934,(R Z5511 u100 100),Z1934,Z1934⟩,⟨(R u63 Z3023 63),Z6587,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4094 u76 76) u106 106),(R (R Z7391 u44 44) u122 122),(R u79 Z335 79)⟩,⟨Z1290,(R (R Z4959 u76 76) u106 106),Z1290,Z1290⟩,⟨(R u112 Z2274 112),(R Z5692 u106 106),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3201,Z6934,Z3201,Z3201⟩⟩,⟨⟨(R Z588 u44 44),(R Z4344 u106 106),Z7650,(R Z588 u44 44)⟩,⟨Z1427,Z5074,Z1427,Z1427⟩,⟨(R u113 Z2530 113),(R Z6034 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3433,(R (R Z7048 u44 44) u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4564 u100 100) u106 106),(R Z7747 u122 122),(R u15 Z764 15)⟩,⟨(R Z1655 u94 94),(R Z5330 u100 100),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2733 113),Z6242,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3652,Z7167,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3930,(R (R Z7284 u44 44) u82 82),(R u4 Z159 4)⟩,⟨Z1112,Z4838,Z1112,Z1112⟩,⟨(R u104 Z2013 104),(R (R Z5542 u100 100) u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3071,(R Z6674 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4136,Z7459,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1307,(R (R Z4982 u76 76) u102 102),Z1307,Z1307⟩,⟨Z2339,(R Z5725 u106 106),Z2339,Z2339⟩,⟨(R u63 Z3241 63),Z6979,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z676,Z4418,(R (R Z7681 u44 44) u122 122),Z676⟩,⟨Z1492,(R Z5112 u120 120),Z1492,Z1492⟩,⟨(R u49 Z2546 49),(R Z6083 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3495,Z7097,Z3495,Z3495⟩⟩,⟨⟨(R u20 Z875 20),(R Z4616 u102 102),Z7772,(R u20 Z875 20)⟩,⟨Z1737,(R Z5354 u102 102),Z1737,Z1737⟩,⟨Z2778,(R Z6306 u94 94),Z2778,Z2778⟩,⟨Z3703,(R Z7190 u82 82),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R (R Z7226 u82 82) u122 122),(R u65 Z20 65)⟩,⟨(R u20 Z972 20),Z4708,Z7813,(R u20 Z972 20)⟩,⟨(R Z1812 u100 100),(R (R Z5383 u102 102) u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2881 u24 24),Z6483,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z261,(R Z4024 u106 106),Z7333,Z261⟩,⟨(R u88 Z1222 88),(R Z4906 u76 76),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2135,(R Z5585 u120 120),Z2135,Z2135⟩,⟨Z3122,Z6893,Z3122,Z3122⟩⟩,⟨⟨Z475,Z4266,Z7595,Z475⟩,⟨Z1382,(R (R Z5015 u76 76) u100 100),Z1382,Z1382⟩,⟨(R Z2370 u48 48),(R (R (R Z5771 u100 100) u106 106) u120 120),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7007,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4476 u100 100),(R Z7710 u94 94),(R Z720 u94 94)⟩,⟨Z1514,(R Z5151 u100 100),Z1514,Z1514⟩,⟨(R u113 Z2632 113),(R Z6170 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3560,(R (R Z7127 u94 94) u122 122),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3847,(R (R Z7245 u82 82) u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1046,(R Z4746 u76 76),(R (R Z7845 u44 44) u122 122),Z1046⟩,⟨Z1894,(R Z5447 u106 106),Z1894,Z1894⟩,⟨Z2977,Z6539,Z2977,Z2977⟩⟩,⟨⟨(R Z295 u102 102),(R Z4066 u76 76),Z7358,(R Z295 u102 102)⟩,⟨Z1264,(R (R Z4942 u76 76) u100 100),Z1264,Z1264⟩,⟨Z2219,(R Z5653 u100 100),Z2219,Z2219⟩,⟨Z3177,(R (R Z6912 u44 44) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z518 15),Z4310,(R Z7637 u94 94),(R u15 Z518 15)⟩,⟨(R u20 Z1405 20),(R (R Z5036 u76 76) u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u112 Z2499 112),(R Z5810 u102 102),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3378,(R Z7033 u122 122),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z745 79),(R Z4520 u102 102),Z7733,(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5184 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z6214 u44 44) u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3619,Z7148,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3877,(R (R Z7264 u82 82) u122 122),(R u1 Z100 1)⟩,⟨Z1083,Z4798,Z1083,Z1083⟩,⟨Z1944,Z5521,Z1944,Z1944⟩,⟨(R u63 Z3036 63),(R Z6610 u44 44),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4102 u76 76),(R Z7396 u122 122),(R u79 Z344 79)⟩,⟨Z1295,(R Z4965 u76 76),Z1295,Z1295⟩,⟨Z2303,(R (R Z5708 u100 100) u102 102),Z2303,Z2303⟩,⟨Z3217,(R Z6941 u44 44),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z634 15),Z4366,Z7657,(R u15 Z634 15)⟩,⟨(R Z1443 u76 76),(R Z5079 u102 102),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2534 113),Z6050,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,(R (R Z7052 u82 82) u122 122),Z3452,Z3452⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z4579 u100 100) u120 120),Z7757,(R u112 (R u79 Z788 79) 112)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5334,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),Z6254,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3668,(R Z7171 u122 122),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3978,(R Z7288 u82 82),(R u1 Z200 1)⟩,⟨Z1141,(R Z4852 u106 106),Z1141,Z1141⟩,⟨Z2083,(R (R Z5548 u100 100) u120 120),Z2083,Z2083⟩,⟨Z3093,(R Z6682 u44 44),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z414 1),Z4148,(R Z7485 u122 122),(R u1 Z414 1)⟩,⟨(R (R Z1338 u82 82) u122 122),(R Z4989 u76 76),(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨(R Z2343 u111 111),(R (R Z5735 u106 106) u120 120),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3250 127),(R Z6986 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z689,Z4424,Z7685,Z689⟩,⟨(R Z1496 u94 94),(R Z5120 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2550 49),Z6094,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3517,(R Z7106 u122 122),Z3517,Z3517⟩⟩,⟨⟨Z917,Z4632,Z7784,Z917⟩,⟨(R (R Z1763 u102 102) u106 106),Z5362,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2801 u120 120),(R Z6331 u44 44),(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3718,(R Z7196 u82 82),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3814,(R Z7230 u82 82),(R u65 Z24 65)⟩,⟨(R u20 Z979 20),(R Z4733 u76 76),(R Z7817 u122 122),(R u20 Z979 20)⟩,⟨Z1821,(R Z5389 u102 102),Z1821,Z1821⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6495 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z267,Z4032,Z7341,Z267⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R Z4912 u76 76) u102 102),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨Z2144,(R Z5599 u102 102),Z2144,Z2144⟩,⟨(R u63 Z3128 63),Z6898,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z484,(R Z4278 u102 102),Z7609,Z484⟩,⟨Z1393,(R (R Z5020 u76 76) u100 100),Z1393,Z1393⟩,⟨Z2384,(R Z5781 u100 100),Z2384,Z2384⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7014,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4484,(R Z7720 u94 94),(R u15 Z726 15)⟩,⟨Z1518,(R Z5156 u100 100),Z1518,Z1518⟩,⟨(R u113 Z2636 113),(R Z6186 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3577,(R Z7132 u44 44),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R Z7249 u82 82),(R u1 Z41 1)⟩,⟨Z1057,Z4754,Z7849,Z1057⟩,⟨(R Z1919 u102 102),(R (R Z5466 u100 100) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2986,Z6555,Z2986,Z2986⟩⟩,⟨⟨(R Z299 u102 102),(R Z4074 u76 76),Z7367,(R Z299 u102 102)⟩,⟨Z1274,(R Z4946 u76 76),Z1274,Z1274⟩,⟨Z2229,Z5661,Z2229,Z2229⟩,⟨Z3191,(R (R Z6916 u82 82) u122 122),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z531 15),Z4322,(R Z7641 u94 94),(R u15 Z531 15)⟩,⟨(R u20 Z1409 20),(R (R Z5041 u76 76) u106 106),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2515 49),(R Z5818 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3395,(R Z7037 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z751 79),Z4536,Z7738,(R u79 Z751 79)⟩,⟨Z1606,(R Z5191 u120 120),Z1606,Z1606⟩,⟨(R u49 Z2706 49),(R Z6222 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3637,Z7159,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R Z7269 u82 82),(R u65 Z128 65)⟩,⟨Z1093,(R Z4816 u100 100),Z1093,Z1093⟩,⟨Z1977,Z5530,Z1977,Z1977⟩,⟨(R u127 Z3050 127),Z6619,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u4 Z354 4),(R Z4114 u76 76),(R (R Z7439 u44 44) u94 94),(R u4 Z354 4)⟩,⟨Z1299,(R (R Z4970 u76 76) u102 102),Z1299,Z1299⟩,⟨Z2319,(R Z5712 u100 100),Z2319,Z2319⟩,⟨(R Z3227 u94 94),Z6961,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4384 u100 100),Z7665,(R u79 Z648 79)⟩,⟨Z1447,(R Z5092 u100 100),Z1447,Z1447⟩,⟨(R u113 Z2538 113),(R Z6059 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3458,Z7060,Z3458,Z3458⟩⟩,⟨⟨Z811,(R Z4588 u100 100),(R Z7761 u44 44),Z811⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5339,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2761,Z6270,Z2761,Z2761⟩,⟨Z3680,(R (R Z7177 u82 82) u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3990,(R (R Z7292 u82 82) u122 122),(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),(R (R Z4861 u100 100) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2089,(R (R Z5556 u102 102) u120 120),Z2089,Z2089⟩,⟨(R Z3097 u44 44),Z6691,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4160,Z7568,(R u65 Z434 65)⟩,⟨Z1355,(R (R Z4993 u76 76) u102 102),Z1355,Z1355⟩,⟨Z2348,(R Z5751 u120 120),Z2348,Z2348⟩,⟨(R u127 Z3256 127),(R Z6990 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z693,(R Z4434 u102 102),(R Z7689 u94 94),Z693⟩,⟨Z1502,(R Z5131 u106 106),Z1502,Z1502⟩,⟨(R u113 Z2573 113),(R Z6103 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3527,Z7112,Z3527,Z3527⟩⟩,⟨⟨Z934,(R Z4656 u106 106),Z7792,Z934⟩,⟨Z1772,(R Z5370 u120 120),Z1772,Z1772⟩,⟨(R (R Z2805 u102 102) u120 120),Z6402,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,⟨Z3735,(R Z7200 u82 82),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,(R Z7235 u82 82),(R u65 Z28 65)⟩,⟨(R u20 (R u4 Z986 4) 20),(R Z4738 u76 76),(R (R Z7836 u44 44) u122 122),(R u20 (R u4 Z986 4) 20)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5415 u120 120),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u49 Z2927 49),(R Z6518 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z272,Z4046,(R (R Z7348 u44 44) u94 94),Z272⟩,⟨Z1241,(R Z4916 u76 76),Z1241,Z1241⟩,⟨Z2154,Z5607,Z2154,Z2154⟩,⟨(R u127 Z3153 127),(R Z6902 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4288 u106 106),Z7620,(R Z506 u76 76)⟩,⟨Z1397,(R (R Z5024 u76 76) u102 102),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5789 u102 102) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3320,Z7024,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z732 15),Z4496,(R (R Z7725 u44 44) u94 94),(R u15 Z732 15)⟩,⟨Z1522,(R Z5165 u106 106),Z1522,Z1522⟩,⟨(R u20 Z2656 20),(R Z6194 u82 82),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3593,(R Z7136 u122 122),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R Z7254 u82 82),(R u1 Z45 1)⟩,⟨Z1070,(R Z4761 u106 106),Z1070,Z1070⟩,⟨Z1930,(R Z5481 u106 106),Z1930,Z1930⟩,⟨Z2990,Z6571,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4086 u76 76) u102 102),Z7385,(R u15 Z320 15)⟩,⟨Z1286,(R Z4951 u76 76),Z1286,Z1286⟩,⟨(R Z2237 u111 111),(R (R Z5669 u100 100) u120 120),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3197,Z6922,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z556 79),(R Z4332 u100 100),Z7646,(R u79 Z556 79)⟩,⟨Z1413,(R Z5050 u76 76),Z1413,Z1413⟩,⟨(R u113 Z2526 113),(R (R Z5851 u106 106) u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3417,(R Z7043 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4556 u100 100) u102 102),(R Z7743 u44 44),(R u15 Z759 15)⟩,⟨(R Z1630 u24 24),(R Z5317 u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2719 49),(R Z6227 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3644,(R Z7163 u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z149 4) 20),Z3885,(R Z7279 u82 82),(R u20 (R u4 Z149 4) 20)⟩,⟨(R Z1098 u24 24),Z4825,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u104 Z2006 104),(R Z5535 u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3061 127),(R Z6655 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 Z383 104),Z4128,Z7444,(R u104 Z383 104)⟩,⟨Z1303,(R Z4977 u76 76),Z1303,Z1303⟩,⟨Z2329,(R (R Z5718 u102 102) u106 106),Z2329,Z2329⟩,⟨(R u63 Z3233 63),Z6973,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4395 u106 106),(R Z7677 u122 122),(R u79 Z659 79)⟩,⟨Z1470,Z5103,Z1470,Z1470⟩,⟨(R u49 Z2542 49),Z6070,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3467,(R Z7067 u122 122),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4600 u102 102),(R Z7765 u122 122),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1729,(R Z5343 u102 102),Z1729,Z1729⟩,⟨Z2769,Z6283,Z2769,Z2769⟩,⟨Z3688,(R Z7184 u82 82),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4002,Z7304,(R u65 Z232 65)⟩,⟨(R u88 Z1161 88),(R (R Z4869 u102 102) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2107,(R Z5567 u106 106),Z2107,Z2107⟩,⟨Z3114,(R Z6706 u122 122),Z3114,Z3114⟩⟩,⟨⟨(R u65 Z446 65),(R Z4180 u120 120),(R Z7580 u94 94),(R u65 Z446 65)⟩,⟨Z1364,(R (R Z5003 u76 76) u102 102),Z1364,Z1364⟩,⟨Z2356,(R (R Z5756 u100 100) u102 102),Z2356,Z2356⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6995,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z704,Z4452,(R Z7694 u94 94),Z704⟩,⟨Z1506,(R Z5138 u100 100),Z1506,Z1506⟩,⟨(R u49 Z2598 49),Z6135,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3538,Z7116,Z3538,Z3538⟩⟩,⟨⟨Z961,(R Z4672 u106 106),Z7804,Z961⟩,⟨Z1786,(R Z5374 u100 100),Z1786,Z1786⟩,⟨(R u63 Z2826 63),Z6438,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3745,(R Z7217 u82 82),Z3745,Z3745⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3765,(R Z7223 u82 82),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R Z4698 u120 120),(R Z7810 u44 44),(R Z966 u84 84)⟩,⟨Z1808,(R Z5380 u100 100),Z1808,Z1808⟩,⟨(R u127 Z2852 127),(R Z6474 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z244,(R Z4016 u102 102),Z7329,Z244⟩,⟨(R u88 Z1210 88),(R Z4888 u106 106),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R Z2131 u106 106),Z5579,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3119 u122 122),Z6889,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z459,Z4258,(R Z7592 u44 44),Z459⟩,⟨Z1375,(R Z5011 u76 76),Z1375,Z1375⟩,⟨Z2367,(R (R Z5765 u100 100) u120 120),Z2367,Z2367⟩,⟨(R u63 Z3271 63),(R Z7000 u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z715,Z4468,(R Z7706 u94 94),Z715⟩,⟨Z1511,(R (R Z5148 u100 100) u102 102),Z1511,Z1511⟩,⟨(R u113 Z2622 113),Z6155,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3553,(R Z7124 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,(R (R Z7242 u82 82) u94 94),(R u65 Z34 65)⟩,⟨Z1037,(R Z4743 u76 76),(R Z7841 u122 122),Z1037⟩,⟨Z1879,(R Z5424 u106 106),Z1879,Z1879⟩,⟨(R u113 Z2956 113),(R Z6527 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z287,(R Z4060 u76 76),Z7354,Z287⟩,⟨Z1259,(R Z4938 u76 76),Z1259,Z1259⟩,⟨(R Z2214 u44 44),(R Z5615 u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3165 127),(R Z6908 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4302 u120 120),(R Z7631 u122 122),(R (R Z511 u76 76) u106 106)⟩,⟨(R u20 Z1402 20),(R Z5030 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u112 (R u104 Z2495 104) 112),(R (R Z5801 u102 102) u106 106),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3327,(R (R Z7030 u44 44) u122 122),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z742 79),(R Z4514 u100 100),(R Z7730 u94 94),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5176 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z6203 u82 82),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3616,(R Z7144 u122 122),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3874,(R Z7261 u82 82),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,(R Z4789 u100 100),Z1076,Z1076⟩,⟨Z1941,(R Z5514 u106 106),Z1941,Z1941⟩,⟨(R u63 Z3024 63),Z6590,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4096 u76 76) u106 106),Z7392,(R u79 Z340 79)⟩,⟨Z1292,(R Z4961 u76 76),Z1292,Z1292⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z5700,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3202,(R Z6935 u94 94),Z3202,Z3202⟩⟩,⟨⟨Z618,Z4350,(R Z7651 u122 122),Z618⟩,⟨Z1433,Z5076,Z1433,Z1433⟩,⟨(R u113 Z2531 113),(R Z6035 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3434,(R Z7049 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z766 15),(R Z4568 u100 100),(R Z7754 u44 44),(R u15 Z766 15)⟩,⟨Z1659,(R Z5331 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2738 113),Z6243,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3661,Z7168,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),(R Z3934 u100 100),(R (R Z7285 u44 44) u82 82),(R u20 (R u4 Z160 4) 20)⟩,⟨(R u88 Z1118 88),(R Z4839 u100 100),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R Z2029 u111 111),(R Z5543 u100 100),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3073,(R Z6675 u44 44),Z3073,Z3073⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4138,Z7466,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1308,(R Z4983 u76 76),Z1308,Z1308⟩,⟨Z2340,Z5726,Z2340,Z2340⟩,⟨(R u63 Z3247 63),Z6980,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z682,Z4419,Z7682,Z682⟩,⟨Z1493,Z5113,Z1493,Z1493⟩,⟨(R u49 Z2547 49),Z6087,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3496,Z7098,Z3496,Z3496⟩⟩,⟨⟨(R u20 Z878 20),(R Z4620 u102 102),Z7774,(R u20 Z878 20)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5356 u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨Z2788,(R Z6307 u94 94),Z2788,Z2788⟩,⟨Z3704,(R (R Z7191 u82 82) u94 94),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R (R Z7227 u82 82) u94 94),(R u65 Z21 65)⟩,⟨(R u20 (R u4 Z973 4) 20),(R Z4726 u120 120),(R Z7814 u122 122),(R u20 (R u4 Z973 4) 20)⟩,⟨(R Z1813 u100 100),(R Z5384 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6490 u122 122),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z262,Z4026,(R Z7338 u44 44),Z262⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),(R Z4909 u76 76),(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨Z2141,Z5586,Z2141,Z2141⟩,⟨(R Z3123 u122 122),Z6895,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z478,Z4272,(R Z7596 u122 122),Z478⟩,⟨Z1389,(R (R Z5016 u76 76) u100 100),Z1389,Z1389⟩,⟨(R Z2371 u48 48),(R (R Z5772 u100 100) u106 106),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 Z3294 127),(R Z7011 u44 44),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4478 u102 102),(R (R Z7711 u94 94) u122 122),(R Z721 u94 94)⟩,⟨Z1515,(R Z5152 u100 100),Z1515,Z1515⟩,⟨(R u113 Z2633 113),(R Z6174 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3561,Z7128,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3848,(R (R Z7246 u82 82) u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1048,(R (R Z4748 u76 76) u120 120),(R Z7846 u44 44),Z1048⟩,⟨Z1896,Z5453,Z1896,Z1896⟩,⟨Z2978,Z6547,Z2978,Z2978⟩⟩,⟨⟨(R Z296 u102 102),(R Z4068 u76 76),Z7359,(R Z296 u102 102)⟩,⟨Z1265,(R (R Z4943 u76 76) u102 102),Z1265,Z1265⟩,⟨Z2223,(R Z5654 u102 102),Z2223,Z2223⟩,⟨Z3184,(R Z6913 u82 82),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z519 15),Z4312,(R (R Z7638 u44 44) u94 94),(R u15 Z519 15)⟩,⟨Z1406,(R (R Z5037 u76 76) u106 106),Z1406,Z1406⟩,⟨(R u112 (R Z2503 u111 111) 112),(R (R Z5814 u102 102) u120 120),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3380,Z7034,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z747 79),Z4524,Z7735,(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5185,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u120 120),(R (R Z6215 u44 44) u82 82),(R (R (R Z2698 u84 84) u100 100) u120 120),(R (R (R Z2698 u84 84) u100 100) u120 120)⟩,⟨Z3620,Z7150,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R Z7266 u82 82),(R u1 Z104 1)⟩,⟨Z1084,(R Z4803 u100 100),Z1084,Z1084⟩,⟨(R Z1945 u40 40),(R Z5522 u100 100),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z3037 63),(R Z6611 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4104 u76 76),(R Z7423 u94 94),(R u79 Z346 79)⟩,⟨Z1296,(R Z4966 u76 76),Z1296,Z1296⟩,⟨Z2304,(R Z5709 u100 100),Z2304,Z2304⟩,⟨(R Z3224 u122 122),Z6943,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z645 79),Z4370,(R Z7659 u122 122),(R u79 Z645 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5085 u120 120),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2535 113),Z6051,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3454,Z7056,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4580 u100 100) u120 120),(R Z7758 u122 122),(R u79 Z792 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5335,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),Z6255,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3670,(R Z7173 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3980,(R (R Z7289 u82 82) u122 122),(R u1 Z201 1)⟩,⟨(R Z1150 u24 24),Z4857,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2084,(R Z5549 u100 100),Z2084,Z2084⟩,⟨(R Z3094 u44 44),(R Z6683 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4150 u100 100),Z7486,(R u1 Z415 1)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z4990 u76 76),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R Z2344 u111 111),(R Z5736 u106 106),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3252 127),(R (R Z6987 u44 44) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z690,Z4426,(R Z7686 u122 122),Z690⟩,⟨(R Z1497 u94 94),Z5126,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2551 49),Z6095,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3521,(R Z7107 u94 94),Z3521,Z3521⟩⟩,⟨⟨(R u20 Z922 20),(R Z4640 u120 120),(R Z7788 u44 44),(R u20 Z922 20)⟩,⟨Z1765,(R Z5363 u100 100),Z1765,Z1765⟩,⟨(R (R Z2802 u102 102) u120 120),Z6335,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,⟨Z3719,(R (R Z7197 u44 44) u82 82),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R Z7232 u82 82),(R u65 Z25 65)⟩,⟨(R u20 (R u4 Z980 4) 20),(R Z4735 u76 76),(R Z7833 u44 44),(R u20 (R u4 Z980 4) 20)⟩,⟨(R u4 Z1822 4),(R Z5390 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2912,(R Z6503 u94 94),Z2912,Z2912⟩⟩,⟨⟨Z268,(R Z4038 u120 120),(R Z7342 u122 122),Z268⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u120 120),(R Z4913 u76 76),(R (R u88 (R Z1234 u84 84) 88) u120 120),(R (R u88 (R Z1234 u84 84) 88) u120 120)⟩,⟨Z2145,(R Z5601 u106 106),Z2145,Z2145⟩,⟨(R u63 Z3140 63),Z6899,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z485,(R Z4280 u102 102),(R Z7611 u122 122),Z485⟩,⟨Z1394,(R (R Z5021 u76 76) u102 102),Z1394,Z1394⟩,⟨(R u112 Z2390 112),(R (R Z5786 u100 100) u120 120),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3317,(R Z7015 u122 122),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z727 15),(R Z4488 u106 106),(R (R Z7722 u94 94) u122 122),(R u15 Z727 15)⟩,⟨Z1519,(R (R Z5158 u102 102) u106 106),Z1519,Z1519⟩,⟨Z2645,(R Z6187 u82 82),Z2645,Z2645⟩,⟨Z3579,Z7133,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R Z7251 u82 82),(R u1 Z42 1)⟩,⟨Z1058,Z4756,(R Z7850 u122 122),Z1058⟩,⟨(R Z1920 u102 102),(R (R Z5470 u100 100) u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2987,Z6558,Z2987,Z2987⟩⟩,⟨⟨Z300,(R Z4078 u76 76),Z7371,Z300⟩,⟨Z1282,(R Z4947 u76 76),Z1282,Z1282⟩,⟨Z2231,Z5662,Z2231,Z2231⟩,⟨Z3194,Z6917,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z550 79),Z4324,(R (R Z7642 u94 94) u122 122),(R u79 Z550 79)⟩,⟨Z1410,(R Z5045 u76 76),Z1410,Z1410⟩,⟨(R u49 Z2518 49),(R Z5822 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3397,(R Z7040 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z752 79),(R Z4544 u120 120),Z7739,(R u79 Z752 79)⟩,⟨Z1618,Z5192,Z1618,Z1618⟩,⟨(R u49 Z2707 49),(R Z6223 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3639,Z7160,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R Z7270 u82 82),(R u65 Z129 65)⟩,⟨Z1094,(R Z4817 u102 102),Z1094,Z1094⟩,⟨(R Z2001 u40 40),Z5531,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3051 127),Z6622,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u4 Z364 4),(R Z4116 u76 76),(R Z7441 u94 94),(R u4 Z364 4)⟩,⟨Z1300,(R Z4971 u76 76),Z1300,Z1300⟩,⟨Z2326,(R (R Z5714 u100 100) u120 120),Z2326,Z2326⟩,⟨(R (R Z3228 u94 94) u122 122),(R Z6970 u122 122),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4386 u102 102),(R Z7673 u44 44),(R u79 Z656 79)⟩,⟨Z1452,(R Z5095 u106 106),Z1452,Z1452⟩,⟨(R u113 Z2539 113),Z6062,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3463,Z7062,Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4592 u102 102),(R (R Z7762 u44 44) u122 122),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5340,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2765,(R Z6274 u44 44),Z2765,Z2765⟩,⟨Z3682,(R Z7178 u82 82),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3994,Z7294,(R u65 Z225 65)⟩,⟨(R u88 Z1156 88),(R (R Z4865 u100 100) u120 120),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2090,(R Z5557 u102 102),Z2090,Z2090⟩,⟨Z3105,Z6695,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z437 65),(R Z4164 u106 106),Z7569,(R u65 Z437 65)⟩,⟨Z1356,(R (R Z4995 u76 76) u106 106),Z1356,Z1356⟩,⟨Z2353,Z5752,Z2353,Z2353⟩,⟨(R u127 Z3257 127),(R (R Z6991 u94 94) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z694,(R Z4436 u102 102),(R Z7691 u94 94),Z694⟩,⟨Z1503,(R Z5135 u120 120),Z1503,Z1503⟩,⟨(R (R Z2593 u82 82) u122 122),Z6106,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3528,(R Z7113 u44 44),Z3528,Z3528⟩⟩,⟨⟨Z935,(R (R Z4662 u106 106) u120 120),(R Z7793 u122 122),Z935⟩,⟨Z1773,Z5371,Z1773,Z1773⟩,⟨Z2806,(R Z6406 u94 94),Z2806,Z2806⟩,⟨Z3739,(R (R Z7201 u82 82) u122 122),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3828,(R Z7236 u82 82),(R u65 Z29 65)⟩,⟨(R u20 (R u4 Z990 4) 20),(R Z4739 u76 76),Z7837,(R u20 (R u4 Z990 4) 20)⟩,⟨Z1871,Z5418,Z1871,Z1871⟩,⟨(R u49 Z2932 49),(R Z6519 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z273,Z4048,(R Z7350 u94 94),Z273⟩,⟨Z1242,(R (R Z4918 u76 76) u120 120),Z1242,Z1242⟩,⟨Z2155,(R (R Z5608 u100 100) u102 102),Z2155,Z2155⟩,⟨(R u127 Z3154 127),(R Z6904 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4290,(R Z7624 u44 44),(R (R Z507 u76 76) u106 106)⟩,⟨Z1398,(R (R (R Z5026 u76 76) u102 102) u120 120),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5796 u102 102) u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3322,(R Z7026 u122 122),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z735 15),(R Z4502 u120 120),(R (R (R Z7726 u44 44) u94 94) u122 122),(R u15 Z735 15)⟩,⟨Z1525,(R Z5169 u120 120),Z1525,Z1525⟩,⟨Z2664,(R Z6195 u82 82),Z2664,Z2664⟩,⟨Z3602,Z7137,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R Z7255 u82 82),(R u65 Z66 65)⟩,⟨Z1071,Z4767,Z1071,Z1071⟩,⟨Z1931,(R (R Z5491 u106 106) u120 120),Z1931,Z1931⟩,⟨Z2991,Z6579,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4088 u76 76) u102 102),(R Z7387 u122 122),(R u79 Z328 79)⟩,⟨Z1287,(R (R Z4956 u76 76) u100 100),Z1287,Z1287⟩,⟨(R Z2238 u111 111),(R Z5671 u100 100),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3198,Z6924,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z557 79),(R Z4334 u102 102),(R Z7647 u44 44),(R u79 Z557 79)⟩,⟨(R u20 Z1414 20),(R (R Z5054 u76 76) u120 120),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2527 113),(R Z5935 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3418,(R Z7044 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z760 15),(R Z4560 u100 100),Z7744,(R u15 Z760 15)⟩,⟨(R Z1631 u24 24),Z5327,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2727 113),(R (R Z6230 u82 82) u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3647,(R Z7164 u44 44),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3886,(R Z7280 u82 82),(R u4 Z150 4)⟩,⟨(R Z1102 u24 24),Z4827,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u104 Z2007 104),(R Z5539 u120 120),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3062 127),Z6659,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4130,Z7450,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1304,(R Z4978 u76 76),Z1304,Z1304⟩,⟨Z2330,(R (R Z5722 u102 102) u120 120),Z2330,Z2330⟩,⟨(R u63 Z3234 63),Z6974,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4400,(R Z7678 u44 44),(R u79 Z660 79)⟩,⟨Z1471,Z5104,Z1471,Z1471⟩,⟨(R u49 Z2543 49),Z6071,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3488,Z7070,Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4604 u102 102),Z7766,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1730,Z5350,Z1730,Z1730⟩,⟨Z2773,Z6286,Z2773,Z2773⟩,⟨Z3697,(R Z7185 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4006,Z7305,(R u65 Z233 65)⟩,⟨(R u88 Z1162 88),(R Z4871 u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2108,(R (R Z5569 u106 106) u120 120),Z2108,Z2108⟩,⟨Z3115,(R Z6707 u122 122),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z447 65),Z4184,(R (R Z7583 u44 44) u94 94),(R u65 Z447 65)⟩,⟨Z1366,(R Z5004 u76 76),Z1366,Z1366⟩,⟨Z2357,(R (R (R Z5758 u100 100) u102 102) u120 120),Z2357,Z2357⟩,⟨(R u63 Z3265 63),(R Z6996 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z706,(R Z4458 u120 120),(R Z7695 u94 94),Z706⟩,⟨Z1507,(R Z5141 u106 106),Z1507,Z1507⟩,⟨(R u49 Z2607 49),Z6139,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3539,(R Z7117 u122 122),Z3539,Z3539⟩⟩,⟨⟨Z962,Z4674,Z7805,Z962⟩,⟨Z1787,(R (R Z5375 u100 100) u106 106),Z1787,Z1787⟩,⟨(R u127 Z2846 127),(R Z6451 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3746,(R Z7218 u82 82),Z3746,Z3746⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31988 ok31988)
