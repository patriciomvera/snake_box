import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s29262 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342675) (lf 57349) (lf 57349)) (node (lf 8486285992611741450374) (lf 123151745351696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465169) (lf 891817738707189768) (lf 5436465169) (lf 5436465169)) (lf 16175194319)) (node (node (lf 13624270987) (lf 286736) (lf 13624270987) (lf 13624270987)) (node (lf 7315234853) (lf 9297942731852075089960) (lf 7315234853) (lf 7315234853)) (node (lf 12618104422856248672278) (lf 115457848393736) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16712130803)) (node (node (lf 1499287) (lf 14631329882) (lf 1499287) (lf 1499287)) (node (lf 9076653868811560468630) (lf 8855446056262632734764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 9003056033251550101540) (lf 139103053766813) (lf 139103053766813)) (lf 139104664395965)) (node (node (lf 221207) (lf 1117024659922944112) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 136354072559706) (lf 1630279) (lf 1630279)) (node (lf 134155989721252) (lf 1098981670956924988) (lf 134155989721252) (lf 134155989721252)) (lf 3490079))) (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 1008926169741606928) (lf 7046766629) (lf 7046766629)) (node (lf 62128917192721) (lf 12819333180) (lf 62128917192721) (lf 62128917192721)) (lf 141303419314385)) (node (node (lf 11745222795) (lf 138551552344080) (lf 11745222795) (lf 11745222795)) (node (lf 855780147877691534) (lf 9150422822457658785832) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16711950549) (lf 7674692292762348781588) (lf 16711950549) (lf 16711950549)) (lf 13872528070710259417144)) (node (node (lf 12416360585) (lf 107214866546746) (lf 12416360585) (lf 12416360585)) (node (lf 11585104750433446281242) (lf 8264961095818015064110) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1827031) (lf 103365502009386) (lf 1827031) (lf 1827031)) (lf 2105591)) (node (node (lf 8191210140627507527822) (lf 92363808899088) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729796874311) (lf 1135020364117164104) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 13959528528) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244331))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (node (lf 128104447385737) (lf 94568469331996) (lf 128104447385737) (lf 128104447385737)) (node (lf 102158438020455122562727954) (lf 1564780) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16443662547)) (node (node (lf 5570453523) (lf 981891932425502760) (lf 5570453523) (lf 5570453523)) (node (lf 1466419) (lf 95669054717996) (lf 1466419) (lf 1466419)) (node (lf 138003407790235) (lf 8560036937906308562980) (lf 138003407790235) (lf 138003407790235)) (lf 9445854497302812360888)) (node (node (lf 10537361555) (lf 138551552344136) (lf 10537361555) (lf 10537361555)) (node (lf 1548349) (lf 116560447045686) (lf 1548349) (lf 1548349)) (node (lf 9445746397716005126304) (lf 115460666966066) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 1056893)) (node (node (lf 1368227) (lf 1080958476085461008) (lf 1368227) (lf 1368227)) (node (lf 1053955576127045770) (lf 8043744299713359953998) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1117024664621465828) (lf 9002956978249003581520) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277117))) (node (node (node (lf 40133315338245) (lf 3219847) (lf 40133315338245) (lf 40133315338245)) (node (lf 102815948431499) (lf 9298140883638609985564) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995624981) (lf 6936723444023752441864) (lf 51132995624981) (lf 51132995624981)) (lf 139104933028083)) (node (node (lf 1243039678521843730) (lf 878301994572759086) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 31339772796967) (lf 117659287601196) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321749) (lf 846766897147379748) (lf 6510321749) (lf 6510321749)) (lf 2072701)) (node (node (lf 10537361557) (lf 981902379597906006) (lf 10537361557) (lf 10537361557)) (node (lf 1135011022429847708) (lf 15033172040) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892515) (lf 9003002001051137835064) (lf 1892515) (lf 1892515)) (lf 3219847)) (node (node (lf 1026915284114751620) (lf 13825064976) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912858300559) (lf 9150566962934502342742) (lf 114912858300559) (lf 114912858300559)) (lf 1126030764498567338) (lf 3162443)))) (node (node (node (node (lf 90119) (lf 3408215) (lf 90119) (lf 90119)) (node (lf 2751782949) (lf 954876376337989648) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192783) (lf 11006631972) (lf 62128917192783) (lf 62128917192783)) (lf 16040911055)) (node (node (lf 11611119755) (lf 107214866432016) (lf 11611119755) (lf 11611119755)) (node (lf 12684992683) (lf 113260972589096) (lf 12684992683) (lf 12684992683)) (node (lf 14430134423) (lf 134149546344456) (lf 14430134423) (lf 14430134423)) (lf 16577880279)) (node (node (lf 12282159239) (lf 16107724912) (lf 12282159239) (lf 12282159239)) (node (lf 8120639529) (lf 100067235512366) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232520916) (lf 7674692302657953431590) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 1153060609606779068)) (node (node (lf 10551960966120767406094) (lf 774704900767711248) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 56630687899719) (lf 138553498501216) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927719) (lf 120959567364166) (lf 7449927719) (lf 7449927719)) (lf 3227941))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 3825541129) (lf 6420223628153316507676) (lf 3825541129) (lf 3825541129)) (node (lf 15034097870) (lf 13288333382) (lf 15034097870) (lf 15034097870)) (lf 140753663541456)) (node (node (lf 13892968591) (lf 927848736091652124) (lf 13892968591) (lf 13892968591)) (node (lf 8781505959233624260750) (lf 1116985074618269736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136354475983060) (lf 115458653700116) (lf 136354475983060) (lf 136354475983060)) (lf 136905775554745)) (node (node (lf 1319049) (lf 1080966176089964602) (lf 1319049) (lf 1319049)) (node (lf 138001394393267) (lf 927837185985019950) (lf 138001394393267) (lf 138001394393267)) (node (lf 12986944728738600452128) (lf 111062083518506) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 2056439)) (node (node (lf 6509830173) (lf 1080956277062172688) (lf 6509830173) (lf 6509830173)) (node (lf 1477237857751474246) (lf 1080980466318344264) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 62129453998121) (lf 14093746258) (lf 62129453998121) (lf 62129453998121)) (lf 3162419))) (node (node (node (lf 9597689991) (lf 3178869) (lf 9597689991) (lf 9597689991)) (node (lf 1044928033423917192) (lf 10469572636) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 120410819158163) (lf 16375513183) (lf 120410819158163) (lf 120410819158163)) (lf 16846315731)) (node (node (lf 14161191059) (lf 1135014319756378152) (lf 14161191059) (lf 14161191059)) (node (lf 11289920813158002606098) (lf 7822203208151649861676) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029609626) (lf 7674611236765148987428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8255332411)) (node (node (lf 12550627475) (lf 1008919577168183374) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 136351656640566) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 103366441533496) (lf 876647) (lf 876647)) (lf 8657969249)) (node (node (lf 10773096719422698307588) (lf 837765192095219728) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7315628107) (lf 9150593980134220103758) (lf 7315628107) (lf 7315628107)) (node (lf 1117024664621465768) (lf 1044949470007853136) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3440961))) (node (node (node (lf 11342520455) (lf 3441021) (lf 11342520455) (lf 11342520455)) (node (lf 6862972516324592599178) (lf 94569274638376) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1531274456545771540) (lf 8560036922513145774088) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 136905641205973)) (node (node (lf 10537312403) (lf 963877534318641198) (lf 10537312403) (lf 10537312403)) (node (lf 11437512781245968695318) (lf 136350985551916) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 6510321693) (lf 115459727441956) (lf 6510321693) (lf 6510321693)) (lf 68727329366077)) (node (node (lf 14832345243) (lf 1117010368419266646) (lf 14832345243) (lf 14832345243)) (node (lf 1564847) (lf 123159127523406) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 115461338054716) (lf 1990819) (lf 1990819)) (lf 3350935)) (node (node (lf 88859811120685952419553314) (lf 15033171984) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 131405532717255) (lf 9150666042126304673878) (lf 131405532717255) (lf 131405532717255)) (lf 8389501029) (lf 3391821)))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 3825541159) (lf 1117005965339246608) (lf 3825541159) (lf 3825541159)) (node (lf 7583965257) (lf 12819152934) (lf 7583965257) (lf 7583965257)) (lf 1974385)) (node (node (lf 11543855236) (lf 116561319460880) (lf 11543855236) (lf 11543855236)) (node (lf 3154468903) (lf 131952670539816) (lf 3154468903) (lf 3154468903)) (node (lf 135804116164807) (lf 9003001974662858768392) (lf 135804116164807) (lf 135804116164807)) (lf 16577650871)) (node (node (lf 12416376981) (lf 927848737836482614) (lf 12416376981) (lf 12416376981)) (node (lf 16711622825) (lf 116559910174766) (lf 16711622825) (lf 16711622825)) (node (lf 1135030266232471708) (lf 120957419880486) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 1056887)) (node (node (lf 1564833) (lf 85766739034128) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 1116992771199664182) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 114362765934666) (lf 16577798375) (lf 16577798375)) (lf 3162407))) (node (node (node (lf 2483101701) (lf 3228003) (lf 2483101701) (lf 2483101701)) (node (lf 101716168335525) (lf 7600815248872875294748) (lf 101716168335525) (lf 101716168335525)) (node (lf 16107962577) (lf 13959422032) (lf 16107962577) (lf 16107962577)) (lf 7852679251)) (node (node (lf 5435957257) (lf 878297596123529256) (lf 5435957257) (lf 5435957257)) (node (lf 925743) (lf 9150539916047970631720) (lf 925743) (lf 925743)) (node (lf 121510733439179) (lf 134150351650836) (lf 121510733439179) (lf 121510733439179)) (lf 17249018101)) (node (node (lf 1269787) (lf 116561319460936) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 8855392014166615818286) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101305041) (lf 11409391658) (lf 15101305041) (lf 15101305041)) (lf 2023615)) (node (node (lf 1319069) (lf 11543085072) (lf 1319069) (lf 1319069)) (node (lf 7181295691) (lf 1117010363385823304) (lf 7181295691) (lf 7181295691)) (node (lf 108807456308923179341512744) (lf 134155183489116) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326259))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 131951865233436) (lf 1400875) (lf 1400875)) (node (lf 133605361344659) (lf 6272631650169745866760) (lf 133605361344659) (lf 133605361344659)) (lf 2007157)) (node (node (lf 14161240211) (lf 13087637548) (lf 14161240211) (lf 14161240211)) (node (lf 133602945163411) (lf 8855220876281263800364) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510321755) (lf 6936804524210208047140) (lf 6510321755) (lf 6510321755)) (lf 16980599003)) (node (node (lf 14698373275) (lf 1117005970372755534) (lf 14698373275) (lf 14698373275)) (node (lf 11658900734477227884572) (lf 123157785346106) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1892581) (lf 111063023042616) (lf 1892581) (lf 1892581)) (lf 17249050865)) (node (node (lf 10773348923200854310916) (lf 963865983540641808) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1495254456089575498) (lf 8265123246295321624660) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 7315742795) (lf 1099005860212736104) (lf 7315742795) (lf 7315742795)) (lf 3162439))) (node (node (node (lf 2885804043) (lf 3441023) (lf 2885804043) (lf 2885804043)) (node (lf 8633913991695749628042) (lf 95668786282536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330785941) (lf 101164197019656) (lf 121510330785941) (lf 121510330785941)) (lf 1135043461982863572)) (node (node (lf 14295474325) (lf 1116999921649516590) (lf 14295474325) (lf 14295474325)) (node (lf 101717107859607) (lf 954857684640268332) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718556701) (lf 134151425392676) (lf 68725718556701) (lf 68725718556701)) (lf 114852675792889672121417788)) (node (node (lf 12684861589) (lf 1080983770423492698) (lf 12684861589) (lf 12684861589)) (node (lf 1441222253529727008) (lf 123159530176596) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7852597349) (lf 134153036005436) (lf 7852597349) (lf 7852597349)) (lf 3178773)) (node (node (lf 96218610196615) (lf 963870381587218448) (lf 96218610196615) (lf 96218610196615)) (node (lf 8191291231262545068174) (lf 105015306608690) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7584211023) (lf 3457359)))) (node (node (node (node (lf 1597573) (lf 3293533) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 981902372551442448) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583965201) (lf 12819251250) (lf 7583965201) (lf 7583965201)) (lf 8657969261)) (node (node (lf 1171471) (lf 123158389325840) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 819747495990444072) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761493) (lf 91269397528596) (lf 1761493) (lf 1761493)) (lf 66528306077753)) (node (node (lf 1515671) (lf 1080963977066709046) (lf 1515671) (lf 1515671)) (node (lf 33539064487963) (lf 136351119769646) (lf 33539064487963) (lf 33539064487963)) (node (lf 778327) (lf 7748569350945473429542) (lf 778327) (lf 778327)) (lf 974959)) (node (node (lf 1826971) (lf 1080949679992307728) (lf 1826971) (lf 1826971)) (node (lf 963883583311200390) (lf 8265096210403906191418) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911015) (lf 134153975529546) (lf 16040911015) (lf 16040911015)) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3211625) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160359) (lf 8855193845887406506012) (lf 128105521160359) (lf 128105521160359)) (node (lf 63228026216531) (lf 14765514844) (lf 63228026216531) (lf 63228026216531)) (lf 8255332403)) (node (node (lf 1812111379) (lf 107213658587176) (lf 1812111379) (lf 1812111379)) (node (lf 925741) (lf 9150593959243499175976) (lf 925741) (lf 925741)) (node (lf 138003542139035) (lf 6936723459416915230756) (lf 138003542139035) (lf 138003542139035)) (lf 16712114361)) (node (node (lf 6107144219) (lf 123158389325896) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029098) (lf 9150593962542034059310) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890896033) (lf 9003001993354556440618) (lf 123709890896033) (lf 123709890896033)) (lf 2105473)) (node (node (lf 319523) (lf 954857684640038928) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 1135030259721961544) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803301) (lf 7748569368537659473990) (lf 136905372803301) (lf 136905372803301)) (lf 3506487))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 8043735265026314502172) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206032956583854226) (lf 8117306057544056471560) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 68727597867109)) (node (node (lf 46731190509587) (lf 1116999921515298860) (lf 46731190509587) (lf 46731190509587)) (node (lf 1089971177395601554) (lf 102266124582956) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398294557) (lf 8560118002699601379364) (lf 51133398294557) (lf 51133398294557)) (lf 16846250203)) (node (node (lf 51131384569877) (lf 1008922877850550356) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100905906333) (lf 13825065032) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876131) (lf 127555697705016) (lf 1876131) (lf 1876131)) (lf 17248952545)) (node (node (lf 774711505958748292) (lf 1135002771930857488) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 100949364644900102929465358) (lf 9150666041026793046100) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16040943787) (lf 3293511))) (node (node (node (lf 1269899) (lf 1597475) (lf 1269899) (lf 1269899)) (node (lf 7315234859) (lf 7822203205952626606120) (lf 7315234859) (lf 7315234859)) (node (lf 1098999269653364884) (lf 846751503984590856) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2023543)) (node (node (lf 1237015) (lf 1597512) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 8855364991469339918380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218715) (lf 936838889694953508) (lf 139103322218715) (lf 139103322218715)) (lf 139105067049149)) (node (node (lf 8117414157133615939732) (lf 1080987068958376032) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 680003) (lf 123159664394326) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 8117504244514963456060) (lf 7852564517) (lf 7852564517)) (lf 3375389)) (node (node (lf 100617059360903) (lf 1080966172666970128) (lf 100617059360903) (lf 100617059360903)) (node (lf 1712209) (lf 111063492976714) (lf 1712209) (lf 1712209)) (lf 7449731119) (lf 3195219))))) (node (node (node (node (node (lf 90117) (lf 3375445) (lf 90117) (lf 90117)) (node (lf 8486322021408760414342) (lf 131948912115728) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750412361) (lf 12819005460) (lf 53331750412361) (lf 53331750412361)) (lf 16175194287)) (node (node (lf 11476885643) (lf 1335312) (lf 11476885643) (lf 11476885643)) (node (lf 7315365933) (lf 100066832859176) (lf 7315365933) (lf 7315365933)) (node (lf 12618104422856248573974) (lf 120955406614536) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16712130791)) (node (node (lf 1761431) (lf 15033983072) (lf 1761431) (lf 1761431)) (node (lf 1515577) (lf 9298167914032467279916) (lf 1515577) (lf 1515577)) (node (lf 139103322218709) (lf 101166210285606) (lf 139103322218709) (lf 139103322218709)) (lf 1153060609606975708)) (node (node (lf 221199) (lf 1117024662070427760) (lf 221199) (lf 221199)) (node (lf 47834058006599) (lf 138553095848026) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 111063962566726) (lf 1892455) (lf 1892455)) (lf 3522847))) (node (node (node (lf 1335435) (lf 3440993) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 1080987063388209168) (lf 31338833158153) (lf 31338833158153)) (node (lf 101553901350691461298454544) (lf 12617244732) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1153054011731804368)) (node (node (lf 13892706443) (lf 13087506460) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176664260774) (lf 954855485617012776) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1843413) (lf 108861583835156) (lf 1843413) (lf 1843413)) (lf 13872528070710125199416)) (node (node (lf 1220745) (lf 927848738104918074) (lf 1220745) (lf 1220745)) (node (lf 11585104750433446215706) (lf 9150404811357684154414) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1827023) (lf 8560136020396645777450) (lf 1827023) (lf 1827023)) (lf 2105583)) (node (node (lf 1318945) (lf 927833887449874448) (lf 1318945) (lf 1318945)) (node (lf 44535120453641) (lf 963886874261880904) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 134154378182736) (lf 1908841) (lf 1908841)) (lf 3260715))) (node (node (node (lf 2617319431) (lf 3244399) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160329) (lf 95667980976156) (lf 128105521160329) (lf 128105521160329)) (node (lf 102158438020456222074355730) (lf 884831) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16443662515)) (node (node (lf 10134659219) (lf 1008913530189774888) (lf 10134659219) (lf 10134659219)) (node (lf 63225878470707) (lf 6715398563727063498796) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029675210) (lf 6936741473815424745508) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056315)) (node (node (lf 10537361547) (lf 954876383787122766) (lf 10537361547) (lf 10537361547)) (node (lf 4094124077) (lf 117659958689846) (lf 4094124077) (lf 4094124077)) (node (lf 843877) (lf 120958225186866) (lf 843877) (lf 843877)) (lf 8658034801)) (node (node (lf 1400995) (lf 1116987273641295888) (lf 1400995) (lf 1400995)) (node (lf 1053962173196812426) (lf 8265105228598277226574) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9150666052579048063144) (lf 8560280156475442823248) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 3375485) (lf 40134926016521) (lf 40134926016521)) (node (lf 129205167038635) (lf 9150593952646429409308) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327135158293) (lf 91268592222216) (lf 64327135158293) (lf 64327135158293)) (lf 139104664576213)) (node (node (lf 1243039678052057092) (lf 878304193596047406) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 31339772796951) (lf 119858310889516) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057749) (lf 108862657576996) (lf 68725987057749) (lf 68725987057749)) (lf 68727732084845)) (node (node (lf 103914386186389) (lf 1008923977362178134) (lf 103914386186389) (lf 103914386186389)) (node (lf 138551150084252) (lf 16107044936) (lf 138551150084252) (lf 138551150084252)) (node (lf 1990891) (lf 108864268189756) (lf 1990891) (lf 1990891)) (lf 3285391)) (node (node (lf 1368103) (lf 14227767312) (lf 1368103) (lf 1368103)) (node (lf 131405666967751) (lf 8855446079352376918102) (lf 131405666967751) (lf 131405666967751)) (lf 8389501035) (lf 3244363)))) (node (node (node (node (lf 155655) (lf 3424599) (lf 155655) (lf 155655)) (node (lf 31338833174565) (lf 963883575726948368) (lf 31338833174565) (lf 31338833174565)) (node (lf 53331750412305) (lf 765703202493775910) (lf 53331750412305) (lf 53331750412305)) (lf 16040911023)) (node (node (lf 11611119749) (lf 13086818320) (lf 11611119749) (lf 11611119749)) (node (lf 12684992677) (lf 116559507521576) (lf 12684992677) (lf 12684992677)) (node (lf 16577650887) (lf 8117504215927661133832) (lf 16577650887) (lf 16577650887)) (lf 16577880247)) (node (node (lf 14429642887) (lf 16644333688) (lf 14429642887) (lf 14429642887)) (node (lf 12416639145) (lf 102266258800686) (lf 12416639145) (lf 12416639145)) (node (lf 1008927827197329564) (lf 846767996659007526) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 1139548161054572732)) (node (node (lf 1319067) (lf 783712100156669968) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768226848834) (lf 136355548954736) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986798631) (lf 127556637229126) (lf 7986798631) (lf 7986798631)) (lf 3260709))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 92369446043676) (lf 7046897705) (lf 7046897705)) (node (lf 16107839694) (lf 13557555274) (lf 16107839694) (lf 16107839694)) (lf 1153054011731804368)) (node (node (lf 927837190347636870) (lf 963877533110681628) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 385069) (lf 1134999473396187176) (lf 385069) (lf 385069)) (node (lf 1794139) (lf 120956211920916) (lf 1794139) (lf 1794139)) (lf 16712130793)) (node (node (lf 1515681) (lf 1116999922454822970) (lf 1515681) (lf 1515681)) (node (lf 103916399583387) (lf 1008901980485648430) (lf 103916399583387) (lf 103916399583387)) (node (lf 12987084341976450695200) (lf 114360618450986) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2056431)) (node (node (lf 270353) (lf 1116985074618007568) (lf 270353) (lf 270353)) (node (lf 12101532530700077023240) (lf 1117009263874179144) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 66527500509225) (lf 134154512400466) (lf 66527500509225) (lf 66527500509225)) (lf 3195187))) (node (node (node (lf 10134560903) (lf 3277173) (lf 10134560903) (lf 10134560903)) (node (lf 8560118005452542083208) (lf 113260167282716) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 133605361377491) (lf 81372987424776) (lf 133605361377491) (lf 133605361377491)) (lf 16846315699)) (node (node (lf 12013723795) (lf 878297596391964716) (lf 12013723795) (lf 12013723795)) (node (lf 11289920815357025861650) (lf 7895990184446622285868) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956382669815962) (lf 8560054952304818077732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8255135803)) (node (node (lf 14698111123) (lf 1008919579315667022) (lf 14698111123) (lf 14698111123)) (node (lf 4094009373) (lf 138550679928886) (lf 4094009373) (lf 4094009373)) (node (lf 942183) (lf 7674692312553558081592) (lf 942183) (lf 942183)) (lf 1056881)) (node (node (lf 10773348923201055662114) (lf 95662343831568) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7315628113) (lf 9298167932724164952142) (lf 7315628113) (lf 7315628113)) (node (lf 1117024664621449384) (lf 1098992666073202768) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3506497))) (node (node (node (lf 11342520453) (lf 3359103) (lf 11342520453) (lf 11342520453)) (node (lf 8633913991695816810658) (lf 774711499716657192) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14832804051) (lf 93467615510536) (lf 14832804051) (lf 14832804051)) (lf 139104664461525)) (node (node (lf 14295408787) (lf 981891932828155950) (lf 14295408787) (lf 14295408787)) (node (lf 11437512781245968597014) (lf 138550008840236) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 68725987057693) (lf 120957285662756) (lf 68725987057693) (lf 68725987057693)) (lf 68727329235005)) (node (node (lf 10805813397) (lf 1135024766928781398) (lf 10805813397) (lf 10805813397)) (node (lf 499769) (lf 131955220676686) (lf 499769) (lf 499769)) (node (lf 8929278100447367282850) (lf 120958896275516) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211529)) (node (node (lf 88859811084653856798556166) (lf 16107044880) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813078204559) (lf 8855446081551400173658) (lf 113813078204559) (lf 113813078204559)) (lf 8389500973) (lf 3457357)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 2751782921) (lf 963886874261880848) (lf 2751782921) (lf 2751782921)) (node (lf 5436416017) (lf 11140849702) (lf 5436416017) (lf 5436416017)) (lf 7584211049)) (node (node (lf 11544002698) (lf 117660831105040) (lf 11544002698) (lf 11544002698)) (node (lf 7449468971) (lf 136350717116456) (lf 7449468971) (lf 7449468971)) (node (lf 9076798001593970114710) (lf 90169885884436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9150697582724241866934)) (node (node (lf 1237141) (lf 963877534855512118) (lf 1237141) (lf 1237141)) (node (lf 136351858475176) (lf 117659421818926) (lf 136351858475176) (lf 136351858475176)) (node (lf 1826911) (lf 127554489745446) (lf 1826911) (lf 1826911)) (lf 1056879)) (node (node (lf 1269911) (lf 927827290380009488) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 8265069186607118663734) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257863) (lf 115462277578826) (lf 15638257863) (lf 15638257863)) (lf 3211559))) (node (node (node (lf 2483200005) (lf 3309923) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 7822176177757792567324) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728595) (lf 14966980688) (lf 1728595) (lf 1728595)) (lf 7852679219)) (node (node (lf 10035389081661512728584) (lf 13087604776) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 7583686673) (lf 9298113868637915480104) (lf 7583686673) (lf 7583686673)) (node (lf 138003542139091) (lf 8117504222524730900500) (lf 138003542139091) (lf 138003542139091)) (lf 141303956283577)) (node (node (lf 1946378259) (lf 117660831105096) (lf 1946378259) (lf 1946378259)) (node (lf 138001260109979) (lf 9150548926545760272430) (lf 138001260109979) (lf 138001260109979)) (node (lf 17248821469) (lf 134151828045866) (lf 17248821469) (lf 17248821469)) (lf 1958111)) (node (node (lf 15100813469) (lf 819749693805658128) (lf 15100813469) (lf 15100813469)) (node (lf 5302214667) (lf 1135024762163740744) (lf 5302214667) (lf 5302214667)) (node (lf 136905372803303) (lf 15570141288) (lf 136905372803303) (lf 136905372803303)) (lf 3359031))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (node (lf 58827831861259) (lf 136349911810076) (lf 58827831861259) (lf 58827831861259)) (node (lf 8929206034056162730178) (lf 6789140484234552836104) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 68727597867123)) (node (node (lf 14161436819) (lf 1080958479508570156) (lf 14161436819) (lf 14161436819)) (node (lf 133603213598867) (lf 9150368781461153497132) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057755) (lf 101166076067876) (lf 68725987057755) (lf 68725987057755)) (lf 16980598971)) (node (node (lf 8043618171440365453450) (lf 1135020368882270286) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399599773) (lf 131953878499386) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925349) (lf 114361557975096) (lf 1925349) (lf 1925349)) (lf 17249050849)) (node (node (lf 95119098552453) (lf 1008901980485435408) (lf 95119098552453) (lf 95119098552453)) (node (lf 1695823) (lf 9298140914424935563348) (lf 1695823) (lf 1695823)) (lf 7315742763) (lf 3211591))) (node (node (node (lf 2885902347) (lf 3506559) (lf 2885902347) (lf 2885902347)) (node (lf 1417261) (lf 6862972514117985091624) (lf 1417261) (lf 1417261)) (node (lf 16443482325) (lf 7674674271766769500168) (lf 16443482325) (lf 16443482325)) (lf 1117027414004498644)) (node (node (lf 14295408773) (lf 1135014320159031342) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669479) (lf 1008900880974020652) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369885) (lf 891802893421166628) (lf 8389369885) (lf 8389369885)) (lf 114852675792886373586534460)) (node (node (lf 14832345237) (lf 1117012567442522202) (lf 14832345237) (lf 14832345237)) (node (lf 1597507) (lf 131955623329876) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 891816087560699964) (lf 7047258149) (lf 7047258149)) (lf 3277077)) (node (node (lf 127005338443943) (lf 981884780365135888) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092566125297806) (lf 105015709261880) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7449960495) (lf 3490127)))) (node (node (node (node (lf 1138823) (lf 3342685) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 1008923970718318608) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192777) (lf 11946156082) (lf 62128917192777) (lf 62128917192777)) (lf 7584194641)) (node (node (lf 3154255887) (lf 131952334995472) (lf 3154255887) (lf 3154255887)) (node (lf 131403384971431) (lf 7896026211044618059816) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711950551) (lf 93468420816916) (lf 16711950551) (lf 16711950551)) (lf 13872528070710259515496)) (node (node (lf 10805747849) (lf 1080971125167358006) (lf 10805747849) (lf 10805747849)) (node (lf 67623924949035) (lf 138550143057966) (lf 67623924949035) (lf 67623924949035)) (node (lf 778319) (lf 8117504232420335550502) (lf 778319) (lf 778319)) (lf 974943)) (node (node (lf 1237135) (lf 774711497837576208) (lf 1237135) (lf 1237135)) (node (lf 1035941177349128326) (lf 963883575726948424) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 115462680232016) (lf 16577781959) (lf 16577781959)) (lf 3326247))) (node (node (node (lf 1220741) (lf 3309929) (lf 1220741) (lf 1220741)) (node (lf 128104447402121) (lf 9150341751067296202780) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438020456222141603906) (lf 14764728412) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 7718199347)) (node (node (lf 3422724115) (lf 927848736896958504) (lf 3422724115) (lf 3422724115)) (node (lf 335889) (lf 9298167911833444024360) (lf 335889) (lf 335889)) (node (lf 138003407855819) (lf 91270471270436) (lf 138003407855819) (lf 138003407855819)) (lf 17249018089)) (node (node (lf 3959644179) (lf 131952334995528) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150620029082) (lf 9150666020136072118318) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248821457) (lf 1044928579286925354) (lf 17248821457) (lf 17248821457)) (lf 8658067577)) (node (node (lf 352291) (lf 963864884028997648) (lf 352291) (lf 352291)) (node (lf 120410416439435) (lf 1135039055815114824) (lf 120410416439435) (lf 120410416439435)) (node (lf 132506789388457) (lf 9003002008747719229510) (lf 132506789388457) (lf 132506789388457)) (lf 3359035))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816082665643) (lf 8265096193911231774748) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929206034056095482002) (lf 8560027915313891016712) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 68727597867093)) (node (node (lf 46731190509573) (lf 11678277678) (lf 46731190509573) (lf 46731190509573)) (node (lf 1089973376418857106) (lf 11543314476) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8389369947) (lf 828752498637864996) (lf 8389369947) (lf 8389369947)) (lf 16846250171)) (node (node (lf 10478020867438799962132) (lf 1080980471888609364) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 103916332482716) (lf 14227767368) (lf 103916332482716) (lf 103916332482716)) (node (lf 1925351) (lf 12348915768) (lf 1925351) (lf 1925351)) (lf 1157563659344281824)) (node (node (lf 1026915284316102818) (lf 12214255632) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 100949364644900102929432590) (lf 9298276022413756923988) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16846250187) (lf 3342663))) (node (node (node (lf 1400971) (lf 107213658325008) (lf 1400971) (lf 1400971)) (node (lf 33538124898341) (lf 8264925063722461151272) (lf 33538124898341) (lf 33538124898341)) (node (lf 1761367) (lf 108860778528776) (lf 1761367) (lf 1761367)) (lf 8121147479)) (node (node (lf 5838921751) (lf 13826023502) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 8855392013067104190508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890977949) (lf 8560280132286187012132) (lf 123709890977949) (lf 123709890977949)) (lf 141304224719069)) (node (node (lf 270359) (lf 1117015865977405536) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 131955757547606) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 936852083834486844) (lf 16443580645) (lf 16443580645)) (lf 3391773)) (node (node (lf 127005875364007) (lf 113254932742160) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465225) (lf 127556167467103) (lf 5436465225) (lf 5436465225)) (lf 110620845065368920025317422) (lf 3227987))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 136347495497744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843434569) (lf 9932890132) (lf 62127843434569) (lf 62127843434569)) (lf 16040943823)) (node (node (lf 13624369291) (lf 1597456) (lf 13624369291) (lf 13624369291)) (node (lf 59927477723173) (lf 102265856147496) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430134471) (lf 127552476479496) (lf 14430134471) (lf 14430134471)) (lf 16712130775)) (node (node (lf 12282159251) (lf 16107044899) (lf 12282159251) (lf 12282159251)) (node (lf 3825655849) (lf 9150666019036560490540) (lf 3825655849) (lf 3825655849)) (node (lf 139103322218653) (lf 7674674288259443916838) (lf 139103322218653) (lf 139103322218653)) (lf 1153060609606975676)) (node (node (lf 188431) (lf 1135043458626453624) (lf 188431) (lf 188431)) (node (lf 56630151028807) (lf 131956428636256) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047274567) (lf 114362497499206) (lf 7047274567) (lf 7047274567)) (lf 3178789))) (node (node (node (lf 1597579) (lf 3473761) (lf 1597579) (lf 1597579)) (node (lf 57728185999397) (lf 1117024657037197328) (lf 57728185999397) (lf 57728185999397)) (node (lf 132506252353743) (lf 1004423675799896124) (lf 132506252353743) (lf 132506252353743)) (lf 140753663541480)) (node (node (lf 11745222791) (lf 878301993364799516) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664260750) (lf 1008898681950765096) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2040021) (lf 111060607123476) (lf 2040021) (lf 2040021)) (lf 136905775554793)) (node (node (lf 1515669) (lf 981891933633462330) (lf 1515669) (lf 1515669)) (node (lf 103916399648939) (lf 9297978763947629002798) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 846770195682263082) (lf 1843297) (lf 1843297)) (lf 2105567)) (node (node (lf 2214830097) (lf 954855485616750608) (lf 2214830097) (lf 2214830097)) (node (lf 57729259986953) (lf 981901273039798344) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 120960372670546) (lf 66528037642313) (lf 66528037642313)) (lf 3309867))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (node (lf 828755251310133384) (lf 8855220867485170778140) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 120410953392339) (lf 1826924) (lf 120410953392339) (lf 120410953392339)) (lf 16577880275)) (node (node (lf 10403094675) (lf 1080971124227833896) (lf 10403094675) (lf 10403094675)) (node (lf 63225878437907) (lf 783720897994670124) (lf 63225878437907) (lf 63225878437907)) (node (lf 8191345281055680184474) (lf 93469494558756) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8389615707)) (node (node (lf 12550643867) (lf 963883583041880142) (lf 12550643867) (lf 12550643867)) (node (lf 4094124061) (lf 123157516910646) (lf 4094124061) (lf 4094124061)) (node (lf 876645) (lf 127555295051826) (lf 876645) (lf 876645)) (lf 8658034785)) (node (node (lf 1466531) (lf 1135001672419213328) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 8265123242996786741326) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080992019110461608) (lf 990906274479308880) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3375425))) (node (node (node (lf 9740061023700435124228) (lf 3391869) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129204227498123) (lf 9298167905236374257692) (lf 129204227498123) (lf 129204227498123)) (node (lf 64327672045589) (lf 7674593206973476683784) (lf 64327672045589) (lf 64327672045589)) (lf 139104933028069)) (node (node (lf 10182981046450943836164) (lf 107214061240366) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 123156845821996) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555767837) (lf 111061680865316) (lf 53332555767837) (lf 53332555767837)) (lf 68727731888189)) (node (node (lf 121506572230805) (lf 1080981569252753494) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564859) (lf 16643981384) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 111063291478076) (lf 1925315) (lf 1925315)) (lf 3293443)) (node (node (lf 56628540203047) (lf 14362001424) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912858267791) (lf 9150593984532266614870) (lf 114912858267791) (lf 114912858267791)) (lf 8389533805) (lf 3342667)))) (node (node (node (node (lf 155659) (lf 3473751) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 1008919572671741968) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843434513) (lf 801731999512805414) (lf 62127843434513) (lf 62127843434513)) (lf 16040714415)) (node (node (lf 94568470102148) (lf 113260637044752) (lf 94568470102148) (lf 94568470102148)) (node (lf 103365704237220) (lf 117659019165736) (lf 103365704237220) (lf 103365704237220)) (node (lf 14430036119) (lf 8560226073697495678984) (lf 14430036119) (lf 14430036119)) (lf 16577781975)) (node (node (lf 14429905047) (lf 16644595832) (lf 14429905047) (lf 14429905047)) (node (lf 136901614297257) (lf 11677532206) (lf 136901614297257) (lf 136901614297257)) (node (lf 1135030266232520860) (lf 114360350015526) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1153060609204125884)) (node (node (lf 1319063) (lf 10469212176) (lf 1319063) (lf 1319063)) (node (lf 98530627489893313900199942) (lf 138554572243056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912794663) (lf 13288439878) (lf 6912794663) (lf 6912794663)) (lf 3309861))) (node (node (node (lf 1089541) (lf 3162467) (lf 1089541) (lf 1089541)) (node (lf 7046766601) (lf 6715371533333206204444) (lf 7046766601) (lf 7046766601)) (node (lf 131956429430990) (lf 13556768842) (lf 131956429430990) (lf 131956429430990)) (lf 140753663492304)) (node (node (lf 1140973577) (lf 1116999920441557020) (lf 1140973577) (lf 1140973577)) (node (lf 385065) (lf 8265096200508301541416) (lf 385065) (lf 385065)) (node (lf 104576584825608357357961242) (lf 127553281785876) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16712130745)) (node (node (lf 1515657) (lf 1135014320964337722) (lf 1515657) (lf 1515657)) (node (lf 138001394393259) (lf 1116988373153153070) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471084095471648) (lf 120957688315946) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 2056383)) (node (node (lf 6509830161) (lf 1134999473395925008) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 981902372551442504) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820872) (lf 127558113624156) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3227955))) (node (node (node (lf 11208302727) (lf 3309941) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962468488) (lf 116558702215196) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 120410953375891) (lf 7674512142180183867400) (lf 120410953375891) (lf 120410953375891)) (lf 16309182643)) (node (node (lf 14161207443) (lf 11543085091) (lf 14161207443) (lf 14161207443)) (node (lf 102816619585683) (lf 8043564137036567134252) (lf 102816619585683) (lf 102816619585683)) (node (lf 1810525) (lf 765702103854563364) (lf 1810525) (lf 1810525)) (lf 16980599027)) (node (node (lf 12550627467) (lf 1080977171206242382) (lf 12550627467) (lf 12550627467)) (node (lf 8389107757) (lf 12482838586) (lf 8389107757) (lf 8389107757)) (node (lf 942187) (lf 846777892263657528) (lf 942187) (lf 942187)) (lf 1056865)) (node (node (lf 88255274378863047984037892) (lf 927837185984806928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 182525104881738) (lf 8265105231896812109908) (lf 182525104881738) (lf 182525104881738)) (node (lf 1925227) (lf 1044956067077619804) (lf 1925227) (lf 1925227)) (lf 3522881))) (node (node (node (lf 92368171745412) (lf 3383707) (lf 92368171745412) (lf 92368171745412)) (node (lf 8633859947400709554314) (lf 7600833269868454576168) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16443416787) (lf 765686710691774472) (lf 16443416787) (lf 16443416787)) (lf 9298276040563618513108)) (node (node (lf 117108525670547) (lf 1008913530592428078) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 8855256905078282829868) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369941) (lf 127554355527716) (lf 8389369941) (lf 8389369941)) (lf 68726792364093)) (node (node (lf 12684894365) (lf 1008926174237950042) (lf 12684894365) (lf 12684894365)) (node (lf 466977) (lf 136353267253326) (lf 466977) (lf 466977)) (node (lf 1876069) (lf 127555966140476) (lf 1876069) (lf 1876069)) (lf 3293449)) (node (node (lf 88859811120682653817520134) (lf 16643981328) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405532717199) (lf 9298167939321234718810) (lf 131405532717199) (lf 131405532717199)) (lf 110016824881924623630630956) (lf 3359055)))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 1008922871206674448) (lf 7046766631) (lf 7046766631)) (node (lf 7584096337) (lf 12819185706) (lf 7584096337) (lf 7584096337)) (lf 62129722695761)) (node (node (lf 94568470102148) (lf 119859854393360) (lf 94568470102148) (lf 94568470102148)) (node (lf 25841409253391) (lf 138549740404776) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101255893) (lf 7674584206371291693076) (lf 15101255893) (lf 15101255893)) (lf 2039929)) (node (node (lf 12416376969) (lf 981891933365026870) (lf 12416376969) (lf 12416376969)) (node (lf 1531963) (lf 123156980039726) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 134151559610406) (lf 794719) (lf 794719)) (lf 1056863)) (node (node (lf 1269903) (lf 954848888546885648) (lf 1269903) (lf 1269903)) (node (lf 127007486173319) (lf 8265096208204882935862) (lf 127007486173319) (lf 127007486173319)) (node (lf 15638257831) (lf 120959835799626) (lf 15638257831) (lf 15638257831)) (lf 3227943))) (node (node (node (lf 1122437) (lf 3342691) (lf 1122437) (lf 1122437)) (node (lf 128104447402149) (lf 8043537106642709839900) (lf 128104447402149) (lf 128104447402149)) (node (lf 50033618231379) (lf 14094426194) (lf 50033618231379) (lf 50033618231379)) (lf 7986896979)) (node (node (lf 1204243) (lf 878301994170105896) (lf 1204243) (lf 1204243)) (node (lf 368681) (lf 8265123222106065813544) (lf 368681) (lf 368681)) (node (lf 138003542139083) (lf 8560226080294565445652) (lf 138003542139083) (lf 138003542139083)) (lf 16712114409)) (node (node (lf 1946378251) (lf 119859854393416) (lf 1946378251) (lf 1946378251)) (node (lf 138001260044443) (lf 8265123225404600696878) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101304993) (lf 891806191956049962) (lf 15101304993) (lf 15101304993)) (lf 1958079)) (node (node (lf 1843361) (lf 94562832187408) (lf 1843361) (lf 1843361)) (node (lf 6107521035) (lf 1008926169741606984) (lf 6107521035) (lf 6107521035)) (node (lf 132506789404841) (lf 134155988795496) (lf 132506789404841) (lf 132506789404841)) (lf 3408183))) (node (node (node (lf 11208417415) (lf 3408249) (lf 11208417415) (lf 11208417415)) (node (lf 90068884532267570048622626) (lf 138548935098396) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8043744303020015894674) (lf 90169080578056) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 66528306159701)) (node (node (lf 7748434236364146507923) (lf 1080971124496269356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 837769598262853778) (lf 9297942734051098345516) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332555816989) (lf 7305739405685070168100) (lf 53332555816989) (lf 53332555816989)) (lf 16846315739)) (node (node (lf 1286173) (lf 981901280086278228) (lf 1286173) (lf 1286173)) (node (lf 139100906021037) (lf 136351925076026) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990885) (lf 115461069619256) (lf 1990885) (lf 1990885)) (lf 17249018097)) (node (node (lf 125905692598437) (lf 1080959575597105168) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535523139655) (lf 8855446078252865290324) (lf 44535523139655) (lf 44535523139655)) (lf 7181262891) (lf 3227975))) (node (node (node (lf 5033517067) (lf 3539327) (lf 5033517067) (lf 5033517067)) (node (lf 3020251173) (lf 783718698971414568) (lf 3020251173) (lf 3020251173)) (node (lf 14832803989) (lf 8560117987306438590472) (lf 14832803989) (lf 14832803989)) (lf 1135041812513980628)) (node (node (lf 117108525670533) (lf 13087719478) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 1080958476085690412) (lf 100617327796375) (lf 100617327796375)) (node (lf 105181121531399715726983196) (lf 8117504231320823922724) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 139105067245789)) (node (node (lf 121508719730837) (lf 1135026965952036954) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 136353669906516) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 9002902924058358759484) (lf 7852630117) (lf 7852630117)) (lf 3293461)) (node (node (lf 100616656707719) (lf 1116992771199516688) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092566125265038) (lf 105015977697340) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7449927759) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 3825541157) (lf 1117010363385823248) (lf 3825541157) (lf 3825541157)) (node (lf 53331750363153) (lf 12819300408) (lf 53331750363153) (lf 53331750363153)) (lf 7584161873)) (node (node (lf 5301739535) (lf 131954482479120) (lf 5301739535) (lf 5301739535)) (node (lf 131403384971407) (lf 8264961092519480180776) (lf 131403384971407) (lf 131403384971407)) (node (lf 1843415) (lf 101165002326036) (lf 1843415) (lf 1843415)) (lf 13872528070710259515448)) (node (node (lf 12416458901) (lf 1116999922186387510) (lf 12416458901) (lf 12416458901)) (node (lf 11584825526706189451290) (lf 6863008546213539004462) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1843423) (lf 101166478721066) (lf 1843423) (lf 1843423)) (lf 14093889000144529899614)) (node (node (lf 1564823) (lf 783718697226534928) (lf 1564823) (lf 1564823)) (node (lf 1035945575395639430) (lf 1008919572671742024) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 120960238452816) (lf 16577781927) (lf 16577781927)) (lf 3162411))) (node (node (node (lf 1351813) (lf 3178861) (lf 1351813) (lf 1351813)) (node (lf 101716168319113) (lf 9297915703657241051164) (lf 101716168319113) (lf 101716168319113)) (node (lf 102157552558725185994768402) (lf 15570821224) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16577896691)) (node (node (lf 5570207763) (lf 954870334661230632) (lf 5570207763) (lf 5570207763)) (node (lf 925737) (lf 9298239969427482083368) (lf 925737) (lf 925737)) (node (lf 120410684874907) (lf 7674593222366639472676) (lf 120410684874907) (lf 120410684874907)) (lf 17249018041)) (node (node (lf 3959644171) (lf 131954482479176) (lf 3959644171) (lf 3959644171)) (node (lf 9224227824150619963546) (lf 9298239972726016966702) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101206689) (lf 7674692309255023198258) (lf 15101206689) (lf 15101206689)) (lf 8658067569)) (node (node (lf 417827) (lf 981879282806915088) (lf 417827) (lf 417827)) (node (lf 1053962173398212802) (lf 7896161339924160348238) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136904835899561) (lf 8117513259410799607882) (lf 136904835899561) (lf 136904835899561)) (lf 3391803))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 96218878664843) (lf 9298113862040845713436) (lf 96218878664843) (lf 96218878664843)) (node (lf 1744981) (lf 738665112927502344) (lf 1744981) (lf 1744981)) (lf 13724936103172250681444)) (node (node (lf 1243008891726479364) (lf 11677491246) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 8929061901273685835922) (lf 113261241024556) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241869853) (lf 103365099356196) (lf 6241869853) (lf 6241869853)) (lf 16846119099)) (node (node (lf 10478164998020239958042) (lf 1117009268907638868) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 138551150198956) (lf 14362001480) (lf 138551150198956) (lf 138551150198956)) (node (lf 1990887) (lf 134152767569976) (lf 1990887) (lf 1990887)) (lf 3162371)) (node (node (lf 8412490009117514285188) (lf 12482723856) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912858300615) (lf 8265123247394833252438) (lf 114912858300615) (lf 114912858300615)) (lf 16846250155) (lf 3424585))) (node (node (node (lf 1663115) (lf 107213926793232) (lf 1663115) (lf 1663115)) (node (lf 59927477723179) (lf 8855220874082240544808) (lf 59927477723179) (lf 59927477723179)) (node (lf 65426781003799) (lf 111059801817096) (lf 65426781003799) (lf 65426781003799)) (lf 8121147447)) (node (node (lf 1237139) (lf 14228676692) (lf 1237139) (lf 1237139)) (node (lf 9076653869361651925142) (lf 8855401020266358947884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766869) (lf 9003001990056021557284) (lf 139103053766869) (lf 139103053766869)) (lf 141304224719037)) (node (node (lf 270351) (lf 1135030262339436640) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 136353804124246) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 9002947960054632546364) (lf 15638241445) (lf 15638241445)) (lf 3359007)) (node (node (lf 6715398561535624495238) (lf 116553870278672) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6510223439) (lf 12818907144) (lf 6510223439) (lf 6510223439)) (lf 16175194347) (lf 3277139))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 286725) (lf 286725)) (node (lf 1384489) (lf 138546787188752) (lf 1384489) (lf 1384489)) (node (lf 44535523123217) (lf 12819136548) (lf 44535523123217) (lf 44535523123217)) (lf 16040943791)) (node (node (lf 13624500363) (lf 107214597963792) (lf 13624500363) (lf 13624500363)) (node (lf 11611234469) (lf 11274879016) (lf 11611234469) (lf 11611234469)) (node (lf 16577650899) (lf 9127690248) (lf 16577650899) (lf 16577650899)) (lf 16712130743)) (node (node (lf 14429642899) (lf 16107044931) (lf 14429642899) (lf 14429642899)) (node (lf 8120639543) (lf 9298239971626505338924) (lf 8120639543) (lf 8120639543)) (node (lf 139103053717661) (lf 8560118003799113007142) (lf 139103053717661) (lf 139103053717661)) (lf 9445872513900345000124)) (node (node (lf 778263) (lf 756690501989793808) (lf 778263) (lf 778263)) (node (lf 43435608825863) (lf 136354475212896) (lf 43435608825863) (lf 43435608825863)) (node (lf 7047274535) (lf 115462009143366) (lf 7047274535) (lf 7047274535)) (lf 3195173))) (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 1135039055815114768) (lf 57727112224777) (lf 57727112224777)) (node (lf 131956429430990) (lf 13289119814) (lf 131956429430990) (lf 131956429430990)) (lf 132507124957392)) (node (node (lf 13892706439) (lf 878304192388087836) (lf 13892706439) (lf 13892706439)) (node (lf 1071961176664227982) (lf 1080956277062434856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2040033) (lf 114359142055956) (lf 2040033) (lf 2040033)) (lf 16712130805)) (node (node (lf 12416458889) (lf 1008913531397734458) (lf 12416458889) (lf 12416458889)) (node (lf 103916399648923) (lf 8855274920576303972398) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976450695248) (lf 108863060230186) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 2105535)) (node (node (lf 270365) (lf 1008898681950502928) (lf 270365) (lf 270365)) (node (lf 57729796874249) (lf 1008922871206674504) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642281) (lf 127557442535506) (lf 66528037642281) (lf 66528037642281)) (lf 3326251))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962468516) (lf 102265050841116) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 133605361361107) (lf 16376127604) (lf 133605361361107) (lf 133605361361107)) (lf 16577880243)) (node (node (lf 12013707411) (lf 1116999921246863400) (lf 12013707411) (lf 12013707411)) (node (lf 11289668611578869858322) (lf 7600842279266732589100) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9224371956933029675162) (lf 7305676355290286866468) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8389615675)) (node (node (lf 14698127515) (lf 981897981551394894) (lf 14698127515) (lf 14698127515)) (node (lf 8389107771) (lf 131953610063926) (lf 8389107771) (lf 8389107771)) (node (lf 942181) (lf 134152364916786) (lf 942181) (lf 942181)) (lf 1056889)) (node (node (lf 1351717) (lf 11677319184) (lf 1351717) (lf 1351717)) (node (lf 7315529803) (lf 8855446074954330406990) (lf 7315529803) (lf 7315529803)) (node (lf 1117020816129425576) (lf 9003002014245277368400) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3408193))) (node (node (node (lf 9740205152082650513412) (lf 3416479) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 102816082649227) (lf 6420241649148895789096) (lf 102816082649227) (lf 102816082649227)) (node (lf 1531287651155091538) (lf 8117315064743311228936) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 139104933028053)) (node (node (lf 1243039678521843716) (lf 927848737299611694) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 65424633258023) (lf 131952938975276) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389402717) (lf 114360215797796) (lf 8389402717) (lf 8389402717)) (lf 68727329366109)) (node (node (lf 12684861595) (lf 1080981571400237142) (lf 12684861595) (lf 12684861595)) (node (lf 1564855) (lf 16912449608) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 114361826410556) (lf 1990851) (lf 1990851)) (lf 3326211)) (node (node (lf 88858040197222780681601030) (lf 14630469648) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131405666967695) (lf 9298167937122211463254) (lf 131405666967695) (lf 131405666967695)) (lf 7584194605) (lf 3375437)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 1080977167783411728) (lf 57727112241189) (lf 57727112241189)) (node (lf 6510223433) (lf 846767995786592294) (lf 6510223433) (lf 6510223433)) (lf 8855513644349823500462)) (node (node (lf 10470113412) (lf 113262784528400) (lf 10470113412) (lf 10470113412)) (node (lf 1433647) (lf 123156577386536) (lf 1433647) (lf 1433647)) (node (lf 16577650839) (lf 8560280116893024223240) (lf 16577650839) (lf 16577650839)) (lf 16577781943)) (node (node (lf 10134659209) (lf 16913031292) (lf 10134659209) (lf 10134659209)) (node (lf 16711622839) (lf 113261375242286) (lf 16711622839) (lf 16711622839)) (node (lf 1135028616763703452) (lf 115459861659686) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 1056891)) (node (node (lf 1319055) (lf 819740897712504848) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 138555109113976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040927463) (lf 134153707094086) (lf 16040927463) (lf 16040927463)) (lf 3326245))) (node (node (node (lf 1409359877) (lf 3195235) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999369) (lf 756690504137375772) (lf 57728185999369) (lf 57728185999369)) (node (lf 131956429430990) (lf 14966931530) (lf 131956429430990) (lf 131956429430990)) (lf 1990771)) (node (node (lf 2214731785) (lf 1135014318951071772) (lf 2214731785) (lf 2214731785)) (node (lf 385041) (lf 8855392010868080934952) (lf 385041) (lf 385041)) (node (lf 104576584825608357357895706) (lf 9932996628) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 141303956283625)) (node (node (lf 828750302433935496) (lf 113262784528456) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 102816351084699) (lf 9150512897748741242926) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450596896) (lf 127554758180906) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 2023663)) (node (node (lf 794657) (lf 783720896249823248) (lf 794657) (lf 794657)) (node (lf 6107553867) (lf 1008923970718318664) (lf 6107553867) (lf 6107553867)) (node (lf 108807751488355205487820840) (lf 14764834908) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3277107))) (node (node (node (lf 13355786375) (lf 3342709) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962452104) (lf 123155772080156) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 133605092909203) (lf 6125057697579801018376) (lf 133605092909203) (lf 133605092909203)) (lf 9224480056519836713138)) (node (node (lf 12013756563) (lf 11543273516) (lf 12013756563) (lf 12013756563)) (node (lf 133603213631667) (lf 8264925065921484406828) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555817045) (lf 97867541135396) (lf 53332555817045) (lf 53332555817045)) (lf 16980599019)) (node (node (lf 14698111115) (lf 1080977173353726030) (lf 14698111115) (lf 14698111115)) (node (lf 8389107741) (lf 116560715481146) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 108863999754296) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249050873)) (node (node (lf 10773348921001831055364) (lf 954858784151683088) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 182526178623562) (lf 8855401042256591503444) (lf 182526178623562) (lf 182526178623562)) (node (lf 7449976939) (lf 1098999263142969436) (lf 7449976939) (lf 7449976939)) (lf 3547567))) (node (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 8633913990596238000266) (lf 8855211866882985787432) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134705007206611) (lf 6936804508817045258248) (lf 134705007206611) (lf 134705007206611)) (lf 1135043461982863588)) (node (node (lf 10537312389) (lf 1080971124630487086) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669491) (lf 927836086473392172) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241820701) (lf 11006738468) (lf 6241820701) (lf 6241820701)) (lf 114852675792889672658288700)) (node (node (lf 14832378013) (lf 1008926176385433690) (lf 14832378013) (lf 14832378013)) (node (lf 1056825) (lf 119860995244116) (lf 1056825) (lf 1056825)) (node (lf 7315726437) (lf 12617351228) (lf 7315726437) (lf 7315726437)) (lf 3457297)) (node (node (lf 100617059377319) (lf 16912449552) (lf 100617059377319) (lf 100617059377319)) (node (lf 8781650092566125297862) (lf 105014769737770) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1957999) (lf 3440975)))) (node (node (node (node (lf 1335429) (lf 3178845) (lf 1335429) (lf 1335429)) (node (lf 31338833174537) (lf 1080980466318344208) (lf 31338833174537) (lf 31338833174537)) (node (lf 6510223377) (lf 11409285162) (lf 6510223377) (lf 6510223377)) (lf 7584194665)) (node (node (lf 11544002692) (lf 123156241842192) (lf 11544002692) (lf 11544002692)) (node (lf 61026049810471) (lf 6863008542915004121128) (lf 61026049810471) (lf 61026049810471)) (node (lf 16711868629) (lf 8560027921910960783380) (lf 16711868629) (lf 16711868629)) (lf 66528440393785)) (node (node (lf 1237129) (lf 1008913531129298998) (lf 1237129) (lf 1237129)) (node (lf 33539064487979) (lf 131953073193006) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 7674737338654227218470) (lf 778331) (lf 778331)) (lf 1007727)) (node (node (lf 1564827) (lf 963856087935844368) (lf 1564827) (lf 1564827)) (node (lf 1035945575865442498) (lf 8265069188806141919290) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911047) (lf 127556905664586) (lf 16040911047) (lf 16040911047)) (lf 3260711))) (node (node (node (lf 10000343173) (lf 3178857) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335497) (lf 8264898035527627112476) (lf 101716168335497) (lf 101716168335497)) (node (lf 63227757764691) (lf 14093639762) (lf 63227757764691) (lf 63227757764691)) (lf 7986896947)) (node (node (lf 1543675923) (lf 878304193193394216) (lf 1543675923) (lf 1543675923)) (node (lf 368657) (lf 9298140890235679752232) (lf 368657) (lf 368657)) (node (lf 121510733373595) (lf 6789149506826970382372) (lf 121510733373595) (lf 121510733373595)) (lf 136905641238713)) (node (node (lf 3959660571) (lf 123156241842248) (lf 3959660571) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 8855446057362144362542) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 141302345474257) (lf 936842188229836842) (lf 141302345474257) (lf 141302345474257)) (lf 9445859000902036996286)) (node (node (lf 303139) (lf 927836086473162768) (lf 303139) (lf 303139)) (node (lf 99740291233317385788735498) (lf 1080987063388209224) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835915945) (lf 16375513196) (lf 136904835915945) (lf 136904835915945)) (lf 3424567))) (node (node (node (lf 13355901063) (lf 3424633) (lf 13355901063) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 8265069172313467502620) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8929188018558074372242) (lf 7674584199774221926408) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 68727329415253)) (node (node (lf 1220629) (lf 1116987276527599660) (lf 1220629) (lf 1220629)) (node (lf 1089973376620322978) (lf 100067101294636) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6241869909) (lf 7674674287159932289060) (lf 6241869909) (lf 6241869909)) (lf 16846315707)) (node (node (lf 33537319477269) (lf 1008922875703066708) (lf 33537319477269) (lf 33537319477269)) (node (lf 139100906021021) (lf 138550948364346) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876163) (lf 120958627840056) (lf 1876163) (lf 1876163)) (lf 17249018081)) (node (node (lf 125905424130181) (lf 1116988373152940048) (lf 125905424130181) (lf 125905424130181)) (node (lf 100948774286038799349235726) (lf 9298167936022699835476) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16040943819) (lf 3260743))) (node (node (node (lf 1171595) (lf 107213658325027) (lf 1171595) (lf 1171595)) (node (lf 4094009387) (lf 7600842277067709333544) (lf 4094009387) (lf 4094009387)) (node (lf 16443416725) (lf 103363220307976) (lf 16443416725) (lf 16443416725)) (lf 1135043461982748884)) (node (node (lf 954848892909928580) (lf 13087752250) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968418983) (lf 8265069181109560524844) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890978005) (lf 8560226089090658467876) (lf 123709890978005) (lf 123709890978005)) (lf 139105067245757)) (node (node (lf 14832607389) (lf 1080987066810892384) (lf 14832607389) (lf 14832607389)) (node (lf 614467) (lf 138552693194836) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 909830486070214716) (lf 7315693605) (lf 7315693605)) (lf 3326229)) (node (node (lf 127004935774343) (lf 1135007169977434128) (lf 127004935774343) (lf 127004935774343)) (node (lf 8781650092016033906830) (lf 1564767) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7449927727) (lf 3162451)))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (node (lf 2751766537) (lf 1135024762163740688) (lf 2751766537) (lf 2751766537)) (node (lf 62127843385361) (lf 12348809272) (lf 62127843385361) (lf 62127843385361)) (lf 132507192074449)) (node (node (lf 5301985295) (lf 136352529055760) (lf 5301985295) (lf 5301985295)) (node (lf 131403384938639) (lf 9297978760649094119464) (lf 131403384938639) (lf 131403384938639)) (node (lf 2040023) (lf 103364025614356) (lf 2040023) (lf 2040023)) (lf 13872496543863466164280)) (node (node (lf 1319061) (lf 1135014320695902262) (lf 1319061) (lf 1319061)) (node (lf 11585104750433446281258) (lf 7822239238048180518958) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1827035) (lf 7305739408983605051434) (lf 1827035) (lf 1827035)) (lf 2105595)) (node (node (lf 1564815) (lf 11274616848) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 1117005965339246664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 127557308317776) (lf 15503777959) (lf 15503777959)) (lf 3195179))) (node (node (node (lf 11074183301) (lf 3244397) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160357) (lf 6420241642551826022428) (lf 128105521160357) (lf 128105521160357)) (node (lf 102158438002440724053245970) (lf 15570108511) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16846332147)) (node (node (lf 5570256915) (lf 963877533915988008) (lf 5570256915) (lf 5570256915)) (node (lf 925713) (lf 9298275998224501112872) (lf 925713) (lf 925713)) (node (lf 138003407855771) (lf 8117315080136474017828) (lf 138003407855771) (lf 138003407855771)) (lf 16712016057)) (node (node (lf 6107389979) (lf 136352529055816) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 12214403126) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17248821409) (lf 114361155321906) (lf 17248821409) (lf 17248821409)) (lf 8658067553)) (node (node (lf 1351843) (lf 1008900880973791248) (lf 1351843) (lf 1351843)) (node (lf 981897982089117834) (lf 8265096221399022469198) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905372803241) (lf 8560235120479169036368) (lf 136905372803241) (lf 136905372803241)) (lf 3440955))) (node (node (node (lf 40133315338247) (lf 3187075) (lf 40133315338247) (lf 40133315338247)) (node (lf 129204361732267) (lf 8265123215508996046876) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327672045651) (lf 6789149491433807593480) (lf 64327672045651) (lf 64327672045651)) (lf 13724936101522781798484)) (node (node (lf 10182981046450943836164) (lf 13087653934) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499191) (lf 116559775957036) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 7674692301558441803812) (lf 68725718605853) (lf 68725718605853)) (lf 9298289549712696230074)) (node (node (lf 10478164998020239958036) (lf 1135023667417153620) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 138551150198940) (lf 14630469704) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892547) (lf 7674737348549831868472) (lf 1892547) (lf 1892547)) (lf 3187075)) (node (node (lf 1026913085091496068) (lf 589840) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 131405666967755) (lf 8855419057754612645974) (lf 131405666967755) (lf 131405666967755)) (lf 15772246187) (lf 3457353))) (node (node (node (lf 11476787339) (lf 107214061027344) (lf 11476787339) (lf 11476787339)) (node (lf 4094009381) (lf 9150368779262130241576) (lf 4094009381) (lf 4094009381)) (node (lf 12618104422856248672326) (lf 114358336749576) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 7986667575)) (node (node (lf 1237127) (lf 14362894422) (lf 1237127) (lf 1237127)) (node (lf 9076653869361651826838) (lf 8265123224305089069100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733455517) (lf 1044925280752042020) (lf 121510733455517) (lf 121510733455517)) (lf 141304224522429)) (node (node (lf 778273) (lf 1135030264486920288) (lf 778273) (lf 778273)) (node (lf 1728707) (lf 123159932829786) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 1044938474891575356) (lf 16443547813) (lf 16443547813)) (lf 3408159)) (node (node (lf 8486322024707362447522) (lf 117653516124176) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7583965263) (lf 9127583752) (lf 7583965263) (lf 7583965263)) (lf 16175194343) (lf 3293523))))))
set_option maxRecDepth 524288 in
private def p29262 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39de0df8e769d0317547404e4986fa3922725c37d1c9539563268e549c7b0df471e4e23809e388a0edc1bf03b5390e1be8e429c130da47044def8a0237ba700c57d1c010a8e1b482a285530da415441df837e077a0ecc1bf03b10fde29183f684d3070c134426d838609b2135c1c304d5130e28f84c2878b0df41e243bf86fa0efa1dec37d077937ae0e28dea87e3148c1f843ef8a460fba1fac52307e90bee1b382fa85ff0d9c17f430186ce0c02229c37f08a50cfe1b2833e86730d9419c433786ca0cda101c1c1040507fe0e081fe840b0704102426f838609ba6f4c07f1bd10b560e282d485b3071416c445b86fe116a22ac37f08a907f60e081fc873b0dec1ce44938a42124a17cc36705f10bf61b382fc8cef028433b42dd838a0b7216bc1c505ad0b6e0e282da84e3070c138439f86f60e7a1cdc37b07350e5e1bd839687330dec1cc43c186fa0f021e1c37d078511661bf84588997147c26544c78a3e131a262c51f0989132628f84c89bcb0df46f245418a3a1502765c37b1d953b161878ec49d370dfc74d4e8983863a2272ec57f1cb938ce0e28e329c2f0d9c70b462d838218b276ec57b0cdd3b6e301862a8eff1dfc0c44ed98aba19ba407c829101d1ede42c87b69daf01440d04ed58c061892769c25b066d343e6878d149da31dd44264ecf8b3a16543604ecd8e6e0a7c0d04ecb80b2167c1cf4ec9814a02840154ec78abe007c1004ec586ce1a1c08082fc9d8714543a6852a9bbf05346ef445786fe115a687cd0f08c6326204bc551012d3b062318da49d7f118c6d34ebd8e8a146475d84351022204c4368867103e2024295817b09013aee09f86cb086a12b275ccce919261184675452f8a2a14ba75bc5950b8d3ad62ff85fd0ad53ace1b3810105f13ac60a0802a9d5f208c42bc85910ad3ab62ca85c29d571c84394870288af193422b4ea98ea21c1222bc0d308ad3a9e27784e114c53a961be85df0ad50cee1b2833a9d47062c0c9812e8f4f1f0c3d34ea19d2e3a7e0d8819302f13a7606484589d37147c29084529d3316742cc8736859306f41644e97836204ba74ac6d3067538de3a88e369d270dfc22b476d903a1db2748c10105fd3a3e1bd859307350f566c78d9907aa368a746c1c10b2a07fa19ec36506793a2e1b286d306793a262ef808704dd3a1e2828430854f0da415341e1837e15fc0f04e8585463a0e30586070ad53a060dd807504b139fe0df828b1ce939f62bf866e9cf702f401984631c2639e670680e28eeb20743ba4e77807a076273ac03d03c139ce3808e7188e619c23bbc7c30eed39be2ad855d0dbd39b62a985550dbd37b62cf8dec83f71cb4395872903f60c040cd82a88e831d041b84e6b81121c34028802a9cd315d40188e2c9ccf15f46774e658f521dc2731c1dd0e9e1cda730c07504ad397e12e825f07851ea642f87a89cbb06fc01f81de9cb7396c2bc85771b6d396e677857519e1396610f82131975395e6d085751b453956069845a9ca715f404b4e5186f6014c054839e9c9f00ac6f982d105f9393601e80969c9701f41df4e49828e050c1df4e478a4237d4015814103413916410877b90ce1dea0eec6cf0d9a15aa04bc1bf03b9024e0498013012d08060e082009c8701f41e04ded838237b2720c5db07820ef401186d50ad538fe36885010e110fce29180a907e538f603e83c29c771f2c413c829104d38e61b286db1c6f17f439b4e358a3e0d9436e87369c67193406982d89c6318f42b586830ce521862b981ce8ed71e1c430876a9c5f180c3144e2d836e38ae14281d09c531b4c39b4e278ea21c0a712c2270399388e2ab85510735388637384650cbd387e046816102d6068270ec32b0341386e6fe883c907f214441f4e198dd2197a70bc691021a0bf270ac11b021e0682072c463017a0392709c57903a138461bc8631017a1102707c0e51c1b1e2c3b9c8450ee51a9635286af0e6d382e30086289c13180c1534e078da2131a0edc57d03b5381603d808c9a171aac35d873690730df441c462d8b2a08e417880550405189e31387230c5920e62ef8087078103166a682311a15030e06280c303411e4641c879087e718341f942a586d20a926ecc5230c1a0fda386c16102d602240d080c31bb11c2e385871f0e1937660e0808f005605840b58dd89bcf07146f34d298a460fca3cdcdf103411da63b4879a8fb31e6440e87d88fc30f246d647d190be1f823afc75f0fa120e642f88368fd7211c3f5479d90be1e72003c0070006174c12b47fd820606823e9c5d30ba234a23b1c7630ff91d863b088388f5f1d8c3d747ab8ec21f4a3c9c79310c21eaa701c8610f2538062bd8cf085430da41504dff8f2621843cf4dfd90be1e426fdc57d1b2d1eb63d687a190a21e826fcc1bf03c137de412876f908e1dba6fac107021600aa6f9c109020a00aa6f8c0ff01fa00aa6f7c6d1028e131a6f6c059040537ae06382d88cef1c9c391825d054919c633b85550ce137a60e0829904d1379e063864305b137960a18147078507360db81cc9bc707042ae82cf0409377e393871f04c20cf2477cddf11de0abc44e49c985620afc4e443ff87fe37845db841714053786207841307f628321ffc411082a0ffc5ce4ddf85620afc43f4ddd8e4e1c946edc0511bb301540d04dd785620afc4eb4dd5807603da6e9c1af06e1) (ReplayFast.packedGroup 6 0x5e40638ec89e8f1b4c3844b8182be139c2688b8f17023d163a88e3e9e871a2439b4f41875e3cf62fc83d89e4f1b5c19d86478c8e1cda790c03f1bf13c4e3b0878696eb37941fb4b6d828a2dd2529c6db0679140e36884f90e1106967898a5313da057c486890b057e2e2c15d82af15262c642818b8f09e60692281c60306d21d6428e8ed50b7616d40ee87091d521cdc2818b498c7a19ca0d2c9ed14a63c4c15f8b8b084a2db41578b190c060adc57482bb1526027428d8759034a2d247908b5496930d3c09b86c71e4e1de43bd87bb0ece1f1c19083230e820b8c1288b4903de0a8a79cc25b1e3606547454f27826e0d140ae4f1393da3c4c15d8a9286930d247934f1394a62e1c27489ed034a057c486890b08621d3429682af16320da430182b715d23c4c5c787511daa16ec2da81dd08523aa429180a90e6e0a9431e825f0ad53c4e57488210ef606940af834f1e4e05745aa81310272096c5c086dd06793b96275873f0a592df612d871f0e460cf40ca8f1a96eb096c78d872b06792d963ac85408ffb14843fe415f93da3c4c4f68f191e721d640af8f19055e38bc58c47eb856e2ba20afc15f056e2ba43f58359171d1fae78c84250fd60abc58c86031e323b943ac8b6d16ca128c24e8b7516fa13b41c186250b6a0e5c6c447eb9e3210945b6815f099a13ec5c083af056e2ba41a98b55027e3ccc40a87eb07993ce60af81b113da2e1c79c8f3c9e7f1f7c4124f3d82be0adc5748359171e3c641578b190c061d340d68ee50682243448584e70a5a20ac3e68dd3060638bc313867702e20a2404582a31be208ec0974f3993da0adc5748f19055e2c643018f3905120a9279dc0ef01d200aa79cc0a908513cde40584829e6b0a84153860704dd057e049815f13d93c8e0cd812e82bf3c8c5c3851d02be3c643a88a53034e0d545aa8ee50682243448582af16320da43018e2f1daa16ec2da81dd0e6e3cd426684ef09ba1c0c5ba8b810c7a15ac12f82a5054606540f78e07088a1a4a79ac42516da1d4409b815d0ef220447998b8109f21c0c31e84a30ce53cce36583af095d3c8e20b815f06aa2d5452984e91e453cc612f85e09e471d347918a529e5f37cc17f4f2d813e0f6a791c137034e0d0477a476f836a15020afc15f06c5060e36e84ca82bf3c545c58a53171e3c8c5c384eb0e7e06a41a089ed06be105c29682af104220944158b190ef61dbc3e6860302ba057c3a08f1b0306035c181818f033602cc02e812e9e2f3c5c2494f2b87063ca633f80fb09053c9e09b84eb03523bea792c10105f93c8e1b18f190eb23b941af89ed055e2c643018f219e36063c3018f1b0142066c12d860305463b5411c823b025e3c7e01d808e9e3b1b5c0a482d3067d3c6e12d82a49e333c545c54f179c660cfa78ac2bf13d93c4e2098b649e2304fc2574f0f882e27b2786c04d04013b36766852c9e1716541004f09836614142a04f0787f22d941fd8e0b16d93c160a384c89e07118c6cd4f018b3e0e7277fc1510dba13223e5c7cb104e14ba77ece3b0a593bee410877b02b93be62bd85c69def01f404a4ef582ba39142964ef38da21322778c0391d093bbe08981a09dcb3b945494eed87060eaa775ce7b00d912b609c86c5086a12b2774c60305493b9e30682a49dcb0aec4f64ee38b26171a770c28b1ced3b4e36284ac9d9b1bc475ec84b10413aee4138ec28f4f1e9c3c14e91807e3a162be81de9cf7012402581a09cd71d943c04e61831220d272fc6010c55393e39f84eb1dbd390630182a29c6f034c32682da9c431bbc2ba86f09c3f00ec7354e1386d23b3243ac03b1c3d21ce1b38e4e90e319ec75e486f86ce3a42436c3691d0914ae3a2852a90d715d471048678af23862432c3651da5218628b8eba90bf1b3c71b4859836e39ea428c5d51cc1211e1be8e5e905300cc709481d836e21823f9c37d1c811f3e01a806c858f06f416341c9836e072212ac1bb04a909660dd825884af06ec12b43b786ee0eda296c5150a590e2e1ba838a83db06e40f641e9837207a20f5c1b903d5079e0dc81e6839f06dc0e741cb836e072a0e8c1b703a10b2e0de82ca887f0de421f438d86ea0e321c7c375071d10ee1bc843a88870de4221443d86f210f2257c517095d0f6628d83d88efb1f3c3be47cd8f9e1f320c4c82903111f0e41487f2801f1f0c007478f8f861e3a3d8c7c30f611d9640e87649033207440c47ff903a1ffa3f8c8470fe11f7e42387de900b2164402480b90b2202a3eec8590fb9212e43388649027219c40947e990ce1fa23dec8670f7920c643688308ecf21b43b3481190da2042403c86d100d1fb643687ec8f7721b43dd47b390da1eca422c84510951f0642287c08bf721442fd47f590a21fd23f1c8510fc520b642f882c8ebb217c3ae47f790be1fda38ec8750e39210e437871c906b21cc38e483390e21c72418c86b0e3917ee42185fa8a9f20c42a7482f905e153a416c82d0a9d1e0e41a854e8f0320cc2a741898f0206223bec78303111d9e3be8188801f1d9c00747658eca003a3aec75d001d38ae0db85751c5512b628b84ac88ff146423f44818a321202241c51909050f5e28d83d687b7146c1ed444186f2110276fc5150a55149e28a85268a5314542944ec3835e3b0a703c51f1c0d3a960e18ea49d2b0d9474a4e9d86fe3a7273ac1bf1ce9)) (q (ReplayFast.packedGroup 6 0x30d4800827310b23fce1608ff2a0033f3460a827510b23fca7ffc36506ce3d6a7fec209039d3fe61b283691f753fd60aa8fab802a00840474f138b0a16c2608c6411d25160e31485c080cf30442c1806690771ad42e0458386ce0da47468239047606442c1836706d21654102801b0022023c0b8836b18411e9e3b680648b070d9c1b48e8d04723072033cc1100ce160a0f0c46d1d25025e2ea87a71d01019e0338c3d1f563f846138bfd074a3fd460c828b050e30847898c1480cf30f47d58fe104d2025c1038231184e2ff402283a51ff220ec3b681e1005a019a0f0cc15183a1cd4393873103c2311c36086991882189430b827916093fe67f08c271f562ff41d28585040e3fe42d886171881025e1b3836903fa004404b4ffb8afe39d27eec9b1055e2b0204bc36706d2025c0ff426986ca0d9c1b4826b1fba09a27fccc3d0ade31027d5c2331f55160e2c18c3d0ae6301a2c1c5831821299e1578a669fdf1a640af4f1386ca0c5c5a645af8ac619ba2c1c5831fc2309c61e8c07188216142d78bfd074a089c0188fef039d16be7f08c270b0a3eac11b8207183a0a0430b869903963c4c2d74ff782ee023a2c1c5831fe53fd61b2836706d20b5c16a855d003a08127f9c36506ce311c7e58c189fcf09c414645838b0630f27ddc07b04e130060bb828c903b14c4218458386ce0da440e8c070b06311c5fe8c411f56013410382050502185c2a8855d03961e1c3b085af0d2a19cc22e8477180600cc7dd45839fc20d9c1b485830b0a08140268c00903b20741138c06903b3f846138c0700620e940228fe710393fc61b283691f853fbe3c387611fdb185c2d84fc380fa3f0a7f5cfe703993fa62ad83c09fcf1dac0334fbb81763eea7f2c7650f193f8e4fd8de1173a10045004fe186ce0da47efc59f00b208127eec55b003608127edc01b011d3f663708510871716141c54fd7896238f27eac04f073919763c588450cb93f4e320866c9fa30d941b380d30c9a0b727e7c83f0bd93f361b283691f7906761578b16832306740c8812e9f97190c16b4fc994aa0d145ab4fc780fa023a7e2c31705953f0e2ef82709f8315ec3394fbf82e63752523ca47068e29527dec07b04d13c562d28f149f77038c706881c9f6700cc7d94fb9890a3ede2c9839c9f6b18ec060843e9f6739e40e74fb1908a1e2a7d7c0391f5b15fc0ef4fab86ce0da402681fc9f531b1c4184fa7868e2d32227c55d0736113a7d2c1c303820a8a227c44f0925192e3aa85bf0c49191e32586468de31b1c3784fa38a6210a2787c02b1d923c3a7d0c03303913e7e331866b1d053e7615282a704be07cc2b54f3d813e3cf2406c7210e5e1892403c36903411c4e04e880d100e1fc440f83db0e263e427cdc0671f331dac0e74f9782a21b742634f598e7e3d627cac68f06013e4e3a68f909bbb1c8c6ee82a69f2306b420e852e9f1f19fc07d82ea9f1b13ac0ae4ebd9d7a1bca7c5cf8b045a087c66c4f8b98ea08846294f89807a093a77dcefb1dbd3e1e08684929f0b1b147664f838cf61a72066c0d1019a06827c0c4e709d213445304f7f89ce13a42708a5c9efb16ec3134f7b86ca05140d04f7989f615027bbc14506793dd638f8628921b378c4864f738c1a02a41fa4f4f81f63d3a7b8c07b04d9242e1ab890a9e231b2c78849fb87fa105c20789fa9edf051474a45cb8c8619ca2e4c5c90aa2172a574c14515d1211e3068b8701520a9c42381f103e60e741fb47b98f720ba27b6c0a503f20a9a7b5c0eb01e600aa7b4c0f102f13d463068f509ecf2e1c2154f658542066c1804f638bba09ba7b0c1a9082a3b92531c4e709e6298a7afc10505f13d763f888249eb7031c16a4f599dbe3af4377409b813a026c5974f5788b611e2766c73f1d993d5676482a69ea70dfc1be84c49ea302a41534f4f8cfe0ba279bcf370fdd3d3638f872309923d2e0ca8d289e4f1c843918f069e3300ec0464f0f84ba0a92190c7bb0ece0c8407c82c105f93c260ca84c89dcf07bc15182a10e5e3b9a783c1ef054e3b9e0cd82fe827704ec1904b8b84b62e1e0548ee682bf3c545c58f09170e1d64783815e9e133c3c0af4e4d8e5a1c225b2c1b316c92e3e1b28f2696ab00dc73d802a9633154c2b1867293db076472680130aa609b23f5c80b10450696409882082bf27b43f589ed034a057c15f82af17162c647458b8f1e322d541a38f089e33180c5be86289e13057c0d28d669d631d4c7844e8b8ea238ba612cf2b100e2e0640f852e96db040c2494b498afa171a574c25b1d152a4e0a081430055243617a82d892170514745479b828203b40bc470d8e421ca438441a5834a27b40af890d12161e6c28e81b305760afc15b82af15262e2c5748b190a62022c38681951d92219607481788e1b022404583691c121c340f88eb102f11e6e4f681a502be24344858f1905760abc5498b1906d2180c3cd8b8f0ea218942da85bb03ba10a475487090a46141c5a487368f37057c0d289ed056e2ba41578b19121a242c045879b17022d545b6818f10c92e060d28f1913da057c15b8ae9055e2c645c3874d03562e04296881f0f761e6c045860306d224343638347184a10a40548e09054a1c3412881b102f204c4191479b8112022c486890b02d205bc1b484290a4602a43cd4f498ce2193a7a3c7531e8d21960a2886516da) (ReplayFast.packedGroup 6 0x1cac39187050f2932e606582d898f30cf47bb814d01291e56575834715b103160eb8207060603143ca8d7b0c3a2b9a3cac7951a4a1e8603d80908f2b0a4463c87950f422144048807d1aed076673b90a30c2e29bc10a8ae7050609e465c81d9198529be537828319b9428e73b8ceea0f30f7c7214d73857235ca711c04f073535ce1a68b8c98f340d483c8c79008e35cc1f18e2283b3154c2a890a2807f00fc0ec50638176418a852c29b1ee1428e14d8201003609b284ac72b06720cec14d808304d93b460a080d49c3f070470f47a780621e9a74dc4631da10a5e31d829683c33a6c0f0409786ee025a787cfa51e1d3e767418f9c9eeb1cac7ba48738ace21ca295c73b0a553fb62b78fec9f0b134c7c24713880e1c4a486c05512193e360d48f8ca0eb033c83a50438ae6410a7a0c033039d38a61b28e289bbb02946ee4f33813e3d0226cc13f1e6512b626c84aca00f08ec84a41f5821207d2712c0311c493de6080900695d30d545744ee583663de2729c1a91dc921460dd8850905306dc4144dd38e9a374a6f7c0391ca5147e28f8deea1430e84671509f86ba42761b18145067d3e2e7c5821d0456316a84dc0350121426625883c2a12f030c07b50958af61ad475b50938b1e164439b50918cfa0ba2847c2450afa0932846c4fb16c9422e03d908980ee0a927b0c52d1eba0f6a75ec7490bca3af47b05087804200540b7808e9ca709047295085828e131a841c72f0e56193c75a50818abe155c2e0444f80ae0e62083c01d020e113a20dc41d0836100c507507f8b2e0e6a83ec053034141ee20784130822288a0fac1f505fd362e1148f8a98f731ec83d83a51b1541ee63d8c7f0742321263dcc7b1b160e9c6c24d8b9b16367a83cc58703d541de6c68d8f0dce36226c5c3a70746362a778c2411de11e9e10687a6a0eb06640cb90738c8e0b6a838cd6b079235925f2c5150a322f92837c345149d41b6302856a831715040c5818f09921cac694506b810a12dc1e1506980f609ba833c7230e561c0a832c7451f05418e31982c8a0c3190c601505f8c8619ba707c0331c1e073a82ec0bd1f65416e2bf823103bd4166026823300d9415e2bf823120ab00f40ef500d8afe4032829c3570e0d414606380f6a09f3834820504d8a3a148c214504ba01e074278cc1711e31412601a807b011d411e1198faea08b02f423180e2a087089c0e74fb19f62073a820c03301c540fe1278202a07b06ec13b829110a140ee0b88dd49f37010c7cd503985da0b5a392c7330e4a1894291851d084e0ffc619503785b20cfa74dc46d1d3540d62c38043043607aa712c5731c4940ce3219031818e0b6a817c0391bf13b463188ed101c940b675786a0a057055480f502985163fea813c1770e0940962ae82d8a047158c22d50218c860b6a80fc6e10a19407642b86a0a037038c768ced10cbd406628f85231c95405e1ac870882f705ec2975015852207aa74dc6411d3539561bf8e54a027013c1cc50118dba054419e5009838206fc1234f0180b23c02295c51509c6196c2958eaf0d3938a63a88e28a00f0c2c17f5001817618cc0718e650595078606681e09fdb08b47f64ffd808e07aa7fcc72f0c453fce36884c29f0f177c1e14e798c2210c2739c12b02320682730c509028e1442623c5090a2230d60a384ca984f1b4c3824c0385da0b6246ed00710011f063488f868f47006c1e0426184c2053419b429781820b2c16181d083d300cc18b80bb04b21e8c3ce87af0f0a0b2c2a381d082af184440e40098012301c7e88c030066055c7fe85771881055e60c8c03017600cc22e8e788013301c7e8806702ae30646018297006602ec60a800920020a440f4479380420242173c5790c66073c16482c38f521e120f4c2c30f0a073c2a3854305921e4c0f442c39bfa1ea47f94009980e398414b8c151fa230640198bf700ce06e41b2836706d20b841738c1d0f82002462386b911ba2c2c189815f06360b0c103874718821a742bb85d310a6073c41887850b1220b2004c067052e30540dc846308ca30d461c81771ce609cc4148c410f0a174c104879d1bfa214412b8c2b00123f5c25881eb0ac6114c2c68485184d39ce1b2835a9cc31f041b48b108f830a5c3a5cc150522019a31cc6b91ce518de2bd86410d6a19ca1a8c2e105222c22163cb1105562b7a14bc2891f990a5605d8e7883cb1c041af41579842301c601815704e609ec7e68c1482af3f4460c806706ca0da40ab90091829055e05d80330e5a1c9c7f88ff9185631042e685530ac60ddc2bb8ffd0f0a1e243c787a9107e079437087050bda055c30b86b51879079603381b906d219d462386330dd21e0c16481e51635055e0198bf70aee0a147fe87850f161e243ce87a90f8220fc0ab8c151ff217342ad85ed0c2e18442e08c3c82af02ec03383170ba6095412c82cb06a20b1c2f68297052a01cc31b86390e96055c1728e609ffb3ff4033500f8f1a1dd406e500d8d7219ca805c7cd10b9402618b82911615401e3bb80e29fff154c2b1866c9fe707a42a582c89fa33f446038ff306ca0d9c16a82d70aaa158c1b4802104e231047ff80670e5a1c9c60a8e7f0e0a308414886e9163540166fe81eaa007006c04850018412019a3d3c1cd0f4e1e327ffc36506ce3f2a7e8cfff1fa2300a70cc4630c6238627e8c2c11fa2))) (q (q (ReplayFast.packedGroup 6 0x196c377510781560682882c60121d543c629290f0965314942078b28a2070adc4e551018c4e18042928428a1e3105c87850ff80fe09b25d0c40f07fa2e8287ecadd1e662b8a595c4cb0326124a594cb2b07fa2ca267cc28119f13cde1fd809f1a6f03ec79b46f38e761bca67ccd3704ea33e253bca7707f629d287dc65b15150c7e363831e9e6f0e0c33f8f3694db11ac265485590aa0ab41fd8ac694d729b45354af7844208246344aef95de103c1fd8af6a16b42d47118248a1f336d41d08d8e95df2bcc1fe8aee94db0ab4562485594da0fec53546f38cb61bcc42a8f82a1ef08b4109821f19811bce39d865b0de543d615589d2a1e714047824acf855e2b3a878c9b707fa26fa387c70f064543be192826aa1db180421450eb8852189a874c7450a5d439e010801d0155299e533899b056a0ab44d7499b94ce266c155899c94cf0aec15b8a66a1cb043418050e3899611ac28850e181f612023c8c7911e69437e0f78246999b33344e04e459c8a3b7a79bcf3707b54376275834f1c75436e1838e0099b742ec66d50d999da087c6424c8d991a08b41108c56a1af1324261814b1d25323667b821f19193bf63a68efd1ba543561c1867b090521564258854a1a71d242974ad1a176336c5684559874a338a062c559018942c685881a09f333e64032432f865e0682379c4ed0de5432e06781a0a18716341c750b982a2052422c50ab821a0bfa853c12d048d401680287849f9f27ac2038b6a9bef10743a28df6941f0d5c38448419f9e1e22003c83d10821e743c78007039903160628cc321860a0485d860d085642ec30690bd141e36826fbc1ad0a5e02ce6fb80b29ffb16347fe50a585b20cea757c17720cd1f2e06787ca99e7069c1a787408f8f204c3e34cc78066073262ececb1ca20a8220dc39b014a0a82062c0c51986106c67990c71d5e00d42ab87350e6642ec62e823b2162429c85590ca98bb42ec306842b2176091c14d8c5d009a18342a98551214a42f41cd83a1198d3abe11990bb006a42e401a87a10541399e1158211198133ce20d8cc3018a431c8478eaf0afa399c14d8cf29d5f093c2bf803d211e155475790bb857242ea868c0550405433e8678c75042a317a867c22d0426341a863d0c7198542de1148211189d33ce85b8cee998f331c13c8cf2a17b0ae485e50cd80fa0242863c2b9218d106e096841aa197068485cc0a10121399e2a98f711cce42de13c8cc49aff054419f4cff9afe33ba62ecc5d19fd42be02c8200a153313c10a8c5a9997015485b441b8836330c15c90cb217242ea628cc51215e09e466583a5198d317613c8cca8f23028485445b18b0e40d43c885b098a3317413c8c50a14b4294664ccf904f23322865c2b92176183485e8ce7141f0adc1fd8a0ea163065485882a0a193015c246839c8f970c9c16d441b8836430c0628cc30afa431c85d82310c1a42f4860857f0aa21cac39187cb03660d8c29a8702a17b0adc501441b818a330c861841aa1770adc15589d488370d0420d47cba17642f220dc303056e280c51181af055627543e5860d0835431e15b82b5135142f630687350e660e7c728801b2179431630b8da0a177183439a8733091a41fc00d80a52175430e15c8cc2a18310ac63d50bf864a0c02213c4a7084d42f602b90bb9e6a38741504dff9bfe07aa85cc60d085542de1788202a16b0f8c02c839aa16701e40b38094a15f33fc8578c5c9e7f3cfc29750b18656020c79a50af874a33ca80ec371203a1f22856c1af1ae542ae0cd8df1215301ec15050a7831e05b470282a0a1470e0c2415037835e1f2a816c3a51b1938ee7618e3b1ba51f2e3a687cb1ba53abe395872303de0a6c757870302ee02341ad802100f240da757c29b0e561ccc391872f06ba0d8c0a2816d1c2632e419f4cdb85620afc4d741d982ee024a0ebc2b919b5031606281d703b135ce816852e9a9b07bc7bc4d2387be20e20ebc1d70af615fc67641d78e561c8c38281d71a460a0c6a68b070dd235ca6bbcd770a5d35360eb8d231ae61ba46a64e018cfa1a826bfcceb079233926bbc8230cfa40726a6c2830e561c8c3828d4c9ae738046804d2383ae3372670c04f1d1d33362058af883af15f473b81d719c20a0c13c8ccd1a45338639587230e0a33826a6c2bf13893496757852e99c32b9c15f85e5138933362a98d7720d1076606281d90af615fc67f41d9818a076439587230e0a35cc661cae718f30afc4d84a6f8d7e17220eccd7f0afa3382062c5530b4603140ec8617199a0a0c13c8c790afe3344661807b045609b414d824714dd31e60ec8ccd0e561c8c3828c7899b70adc4f54c798c2e0adc2f58a2695a327041578ad083b303140ec8ce106d6336a0ecc7230b461cbc2bf86c103b20dac6ad41d99b023fbc6a640c58b46154c0ec80c5199a0a0c13c8c792146330a63cc0c503b2333439581d718f209e4141855320d23482666c61715cd03160ec85a30aa60314692857f19c209dc66690a380f609b414d9095a1360922692c0c503b2168c2c08d250e56075c63c4d258aa635bc13b90691a6103160ec85a3018a349484a8249006a35da84ac5550aa61544395909505da0b6400e8149040a0a6c19e4d25818a1cac3918ae70c3a33e4692881d0e1134963ca8ce0818b1cac2bf81d7018a31e46924d778e5631e63d08c789a4b) (ReplayFast.packedGroup 6 0x13341d8885b104e3b0c58a49919486264433e8b2121ba2c924c8cc6d1ba5263e2d18a050682180418185ef142212744eb87471f0627c40d3885b1322265c4c9898f101e2702508c15f1fb62b244f44a058606168c7f6849d0c020c0c39585ef202e3aa432889d7076227d642d880f13be27944f089c113b5275e50289d713ea284479b8a1ca02f057c3a389f110b6203c8058f83034e26444cb89931382263a805c9ef069e26327f6c15f0e561c8c7ed8ea90e12194426683b110b6209c76189e89fb73e344f790dd13191f260d58747055e1f22591c2af11e11a7e157809b16462cb4597869f16653e0e3a38ef5201627c26ebc2af11c92cee1c9805a966f289c0cec2bf0339289e4e382b113d527664ec82b1144d288e51182bf166d288e7c18a2296730abc59c4b37855e2cda512ca251bae0abc59d4a259bae28924f8c6a11c0219ec4f847a78aee1e9a7c6c9e91f170abc58a4f838562274a7bec0170046023a722c72f10e60bf47228eb49ecb00447ed4f619f560b6a49cc93907fa103c4974b2b8e561cbc5954f5d8e6a1ccc06590ca9e7f1cac3918505202d3cf611e823305fd3cd617e823706013cce0418cf887573cfc1d54ef58e8e0dc273ec5e51b9d391601482da963f2c7c2654e1d8bca3b32702c64305b1374e3a3901c963f132422485108f930dc43e4885721b60ec458f865b164934ee3958289067633e269bc5851fd934d602a8ad499f317641384cdb8af61a8a5cfc597072d1b9666d86e507fa2e7a439c1f510e52e868378b5090bb07542c046e58e9a06bc28a872b0e4617bc33d86a110b6214c42e882710621f347618371099a0d0437287091741336e1fe8b9a999b196c6d8493992960fec49c4ac99c76374c26687c920ce215c5644b438cf62d0a569c0ff02322b4a664ca4318db0d3c58d4c5194a20d145a94b298e6a1cac399872316512b5639a872b0e661c8c56a4b818bae0f02594c24f04920c2c56a4ad395a62622583c6431cf91fbe0d789c282f70e0c1ed87ef0fda202c40f817b21452c1639a8733160301e403b81a095fb1cd4399829b053a42c2135c7350e6609ac87f8e1c95f3004400980aa95db033c19382d48a57014c1cd427598a209d41408d3b1a6a0e9463640d98a5603640eb4ad59d320812569c58f0b32093206cc60301b214aa567c2db06012b362eb8e429597065419f4ac98ca20ec2563c4e91de92b162758e451f1909ae2ec826a9587184466d4a778036029479a4a6b807a3812223c4ff088d28fe0e181c1038a3d92086c72f03ea385c086907f100a124a4e1c4030706270c29749c58b1e17124e1cf5d1e59027e04f84031a6d270633e88cc937f43e46d149bd8b46436a295c52b1fb926ee2708ec2936f069c1a78741201623624d9c3fb1e6526be123902f0499183e2ae85630c1d210e28d84d90d96210a465c2af1195266e17e82fb021208024c4c2050499235e08184a891ab07040e282fa9087204c42146a38b1e1702327c60920d914ae306860318f2003c46988d51d061a8c397852b1a9a2bb424c8afd094a2c1432784a31601193e4e081ab199a1d34183852f0c9e208a388c09d07061c4c1ed84830fda1c445c0452b8c0631e44e088d70a55236639d865b0d39235e63c86a30c1a180c57c809d0bde1cbc6a6849d15da2bd457e869f880e34da295c6a318f214ac301860d1602333457c89c1013a17bc3978d4d093e2bb434f8af48a5718343018b01199a270457d8b05035a1d14297882b0f9a208c42b872b0e461cbc6a68aed060e374c33e852b0d3a0d0458386510e09233e00c80250129111e2239084919b03ec851464f90ae193c3288f8290ab07c402d43238d9604fc1a38322900b07141bf864d0ad51e0e46b88d90ad51a8e30190c68c9f19fc07d872b0e5e202c3db864e8d3f34dc57e4669880e027469b464f89023d3c21982c10c9d0ec635187110d3d03166c58f8a801f031400783f91efa0ec2234c2ab22050ec61d8800f018a180430182b5055629da1d8c00f07f203147be800f018a1804301885514d5003e0628603001e16ec533400f818a180c00780d985560adc4e3400f818a189c06c857f018a180c00783870762299c3008551093a128c298839708d2419c4db89bb137227141c184ed1b1103662a880c50c02180c007838714ce0ec431390b50e5617bc397849d094614c423489af136e26ec4dc809f070634dc6c489b309ae13bc1858f25137a03644c44469818a1804301872b0bde1cbc1578ac715962b2404e83831a6e362456184d709de0c2c7928acd01b228fa1d9c30b04090ec656282af13690e1e56789be81b733e466440d988ae4212007c0c50c02180c06d80d9018a180c00782ad1581003e0d7874d001e031430086030e4617bc397899b0b760ec415789c3136e0c4404f86c10cca19a424f89c5137226d41c389ba87631c8c2f7872f15a62b1c4d78311013a1b043328669093e2b545648ac515960e1e27183831ec1003e06286010c06003c06dd0f105562ca2007c00f01b30aac15b80c50c06271a007c745018a1804301856d0e5617bc39781af15b62b0456e88cf119a14bc411881f100a1fb479e8f2d21fa0eb41d883b307020e141c3838315c2040c249849908662b7c88584e115d6119c23490f30caa29043c180d901b6003a885c65b09c6119a884c3470d8e)) (q (ReplayFast.packedGroup 6 0x10144f0441f883e10345ac4e3f9f9e2d8a42ac06910a93866080812e9bc300cc80781ce95f736b42308da695eb15742e049b993720afc15b8afa936b42f44da82bf15e926e650b82b91371374e2ae852a9b7301b4024804f07e919a62f886689aef0e740298d289a77013c0364ab1956216945574d358bb60ef2692c5070e15345e395871f0c49343e395871f19821892682cfbb051934062dc85b303b9335e0808300998316d42dd81dc81cf16fc070c7550c550016073800501c132f62c985c483933f940e44c97847229ba63ac0bd01763502639c58f10752b5656a8d5898db15d470c490d81962432438c4cf10e131a62fc8f2c820f1a240834c658062410a223c6d5088d316e36890f2989f1a448554bdb8b3e42ba5c8c5d720f12a661ab8f6e860b2a64184830517212f661f1907e97a70f1c6a84bc792ce25c421a895a972f175c1de4b3d954e10545524b39809e41fa599c411081e0fec5e34b21809a2cba57bc59903fd2aa652b8345172d2a66554830715312ae62d283af1b2d2a7654e8307157116a62d585a917b108be0238e6a8433343c1068b20842f070c0df828c841f43dc57b90a88417085c1058c5b189e0864629420b841e08941058c68841f083c63a4217966608bc10b822319812cce5998cb704363362599c227041a341a598c5730aee36ca597c5990401083e1078c5e965b35742318d549653312c644846319012c96318865e9643343c10d8d011d7e325a58fcb6d09512c4e207841112ed2c3e5898b1f161e315a58fc217044632f2589cd0519ae08346394b0f841631923f7c1c50fdd05ee326817a961b00cc6254b05808a010c68b48d791ae04ba56acd530742353a399c7350e662b4e0668454959319ec23f4ac784b605141a9833c94c7096c1aa828c944f298c7538bda9423052c58f4a0d855e2c32502c12d049127de4f789df13c6196c4df49d183a601ac12749c186b238fa4c9c7451a4a41924c8c3e70155203e20b880e919b1cd439985d904e23ccc03f81a090870afc4e0480f835a2b1a271c65b09c63d62378c3fd111d07b602381ec87631794378409b81b21ccc397809b166e18041d8808b011206c4421830b020240240fa880f0156155c7bd8e4490870ec406c8b370136210c14589d11199210e59b809b0c020ec44fb849d0e5617f406c8e4313fe3cfc04485ef13260a1c7bb815f1322210a4c9c1b1119a0a344c9814519f127460d880890516059c4c943b193a206d41d88f8b13a206d41d889e893a3026c4e849ff89f63c12421c74713de276c4f089dd1086279a4fdc899055e23b24fbcb370c02026c87549f5806a023a421c67d09b6210a4f9c4f309ba13bc5e949f189ae210a4e8c9d1160a040408b8ad293a33d944e8808e93af368c2988db093a300f40358b2893770afc4dd49c1855e2cf24ddc2af166126ce50b82b1139d265e0d690e893270c2c30085ff0e6a1ccc23e824900d2045488343b187622cda4c5c72b0e460a2c38248cd849e091c0268ad4901f1cbc0fa8f2501561fbe7ae802a8e23093c1238069040911f639a87331a6a3b5c10243b181364402059c0b30a590676158898a8137026c1d8819d0e22187c391872f1ef204040da847d047604bc2a0802909463efa388c09b033a0ec4477847d8e5e07d446a8f7902023c940da823b160a04bc251803b018e3cec07b417b81a61162086c4f90e05026e1d8872f033a07d42c785a30bde2cdc2dd861f0bfa1804086839b0fde3c94402880f03560abc1b7809b162a2c345898b0f083a19ec04e817a8137026c59c8b33165e2cb44fd83830e2205ec23e8db8901f1804157880f162a2c34589867b0f4d203e59c8b33165e2cb44fd83831abd1fbe1d8819d166e180408685ef02be27a44ef89c713c227943a287ee833b23340ce8601101e12742f78991855e2c345878b130cd22c220cec19d101d233640785a3033a23344c7c15f055e0c1c58448cd8c02057c0d582af0e8e2c545848b0f081635da407c5a31066203c5138601093a23343a389f513e1233624e86010bde275a407c8330762289c30f880e9067057c18389da901f18047f18d528f9319f44c747c38a56124a372c67d060e374a34fc047218504362c785bb0bfa180408643b1966e180418185a30bde0ec418586e5093a1a7c1578b090e8e264c70046e586061b923d3c1ad0f911b962d182af02be2c34372867d16111b960d587c916290ec606c83b101122cdc300861f047e08e412183030b461c8c2f7830b0dca3cfc7728b65093a05a40bb89d7051a34ec160874713e2216c42988570f861ecc3d385190cf63d3c41989f70d8a27ca3d3c9ff13a2282c4d98a188dcb180406c830304e6057c4ed87470bde19f4700885b104e1f0c37284990f4e28044dd89fc8f4f37844c789d3141a3cb463f804519ce34343d38da08dcb1d1c700885b104e203c50081af0dca14ba407c7471c02216c407867d1bc2263c50688cd1435263e3a390ac87632cdc30f85a306160ec44c747c98e8a10746b943b1823204ac58286010606036439a872b0e661c8c2f782af1322127425185410d3e1f2427c8fab1eca02ac0d0815306aa3aa432883b11327216c4078b13161a2c244e08b0e8f930abc66487c8932306ac157830302be26444cb83411325265e6e98ac90cfa2c824c9c3030e561c8c75487090ca2) (ReplayFast.packedGroup 6 0x2da4595837b01c234a45e6819512fa2e8e36884ca81c3287c0de818b09ee2da407090b50c0230fc24f86a296d30fe428c851517ce2ebc36884cb032a1044694860117c513de0c585190a2a2de40de8bcf07f242d40c58a1f0a2a2cac1bd8ba3031613dc50f83f9037a2da45e7872b186a11747ec4bcf87f242d40de818b143e14541bf8bb3090a112c1f786010ec6193a5d9c5190a2a2de25b4c5190a2a2da45d9848516f12ece1f783f10e563c225b4c4c3098a1cac7a5418382a2060a50fc18b143d2cce28d8515129625242898b9d16661d4475a8bf70e6d287e28a851b16d128761fc8957174e25645e68601143913de0c585170a2a2dfc0c5851b0a2a2da41fc90b5037a062c27b8515143e0fbc1bd8ba3979a24de49b8413112d287e85a84f701c2144c391872b0e6a180450f84971cd630fa50fc601031614543eb4a1d88222f5250cc44b0c9d13de28c85151436062e253849d0a32062c50c84f909ee284c50e8c490cb6287a50ec5191762104c50e4a1f989214645d98413143d286628b8519175a146428b8a188317127428b8519174606f41fc8bcf1e9a062a5e7c49d073d2f361f78d29090a0e440ca8bc109952cae59583ee97831b5436c856a977b180469441bd9d3a06f25cdc57908be1bac59241bd837a30ea505c3f9036a129c2a08bb10eb210445f4439f8a3614645cd85190a36104c50541bd873e145c28c8535037a2e8e5d68a198826286229ac5190a2a286a0dec4b10a6a0e7c624851b0a3213dc0de8bbd173630a461b83a308c642b45ff41bd873e14d427b90b5037a312425a853309f22e8c30084a70d452e8e289851907f20fd40cf87370d56284c50f84131766196c5d84a1f943e196c50e4a139746104c5094535873e146428a8bc10a6a286e5d78413143514d625b84b5073e038428985350a662f341f583e9179e43245fb81a0979f144c2c9859b17f61cda5e6c513072e3b5c2c98bfa97830e7c28d85170a3214541fc8bc117ba2eb41f48533082218a45ef4ba5976a2c4e2088bea905f1cbc1f484928cab12341f581a0873f19541cf8e3c8faf2f542088ba68cab127432a4763962624da32ac65508ba12dc258839f01c242d46248c3f186e118c6028e4317ee0df428a849f023e048c3fe8bff07d62c7c6148689074624da344c5910d1215aa32ac49d093214545d38583882628521cfc0e1216a0fe42ad85d7073e0ee432a85830a36145424c8bbe8cab038485a83f90caa127c624851b0a2a2f2432d8bcb0a3614541fc8b9d13762cca32ac55b0b0714cc24d8583187d0e7e28b85150b5a06f42eb855b216a0fe4299849b0b0506f661f80e19892145c289851507f2168c6218615037a3bbc5fb83c7185a0384245839f0bb6175c39b85331fc60ee42d6cbb50847104c510439f891a01f45fb85131c8638f41f584b7034205bc049808f217a09cc01e8bff18120e9c21140e1985a01f42d68c370a3214541cf8e431c7a0fa407084f70c4e2f8a070c5190a2a19545e68be301c2188c32d875117cd195628c85350a6613ec5fc8623180a118c5e7439f8a36146428a855b0bae19541dc839f178613ec7b246558a2e146428a8bdd21e62f7a2d6c48508d612c484c856308a506f662190f1037a0e2e1d08c28837b30a46218615078e31242b883750b0a0e2c3eb875f0f5621143b188370b5a06f461b8c2d00fa430a0dec57108d630b42588fd702f62e942e68c1b0caa06f441745d58a36145c03a85d5076d038628d85190a2a2f0c5f2860101c1108e28d85150162108c71250b58aa631247778c43078e42d287bce69184543a601e808ea187430c865808f08c643a2879c5330c4543c61e58c3aa1d709cc04950e980763012777cc3b1d3b0f2c6214bf98076144c047807d00ee01e45fc8eee974b145c5d2447188e23a72865c5170a3218c421d50bd806a3f1a85acc2d00fa3f5c61b90b50fee212485e90c382e605dc6028c6d184542f603e85531fae30dc85a88010eee023c016803b208a301285ac6310a2e146422180bd180a42c601d90af82e6023a856c123180942ae03e802aa15301ec015438b8a3614641c550a3844a3d0283fc5170a3202f421e47f5819200aa1c6c0450719108e21187f50f1141e631d82c8a0df1d24296506d8dd215d42f64efd835e3bf282cc03920b1419633086650c9d410e1b386870e6d3e1e0438f869ec701647b14ddb8b7216cc2b547938eb218042a0818f07e9008e00a8792802f005c01180909a4f376c1024c6b9a4e34bc1d28c6a8ab331542ac8cec9ec7167c1cd432d865a3d8a817c55b0aa6171a80ec64705ad405e5b38fed16b5402648788fd1fdb196c0af4fe58512024a322c6490c8a1cda295ce8f0b2614ac02c8e089fb716541014ee38d7e3b8a7c5c63f0c7a1cda250c66f094219d27c1c2391d6d3dbe2bf86749ebb38f436d85df067903d607680f51d913d663aa8e2e8d031a0c340856a9e9f180c3254f37861e21ba796c6871a99201e21286010eb218aa291c5230152201a1ddc3bb07ed29f63a7870293771d44314499d933a29f415789a8936726ec4d94ab195622a8a76bc397173e3a9e2cd87369cd7424c2e0499d857e0ac44ce4e459e020a9c3068b9e9c7f03bc07483691d9206840a18f3a9a0f3e940158ec9009a0a9a5acc209043a341a20fc1c10551101671f841f13be)))) (q (q (q (ReplayFast.packedGroup 6 0x8845ac4a438c06026a50fc07b051928761438f7094331c847fc4a138ea23b52505c10121a11a4634890e494031b6c19f49b784be21b225ac5db096a0f0a4b6cf87170e0efa040c08107c20efa4abc55d0aaa170240ac2031d1a0144152481387ba0e6a404c1ef054d1fd63438f368fe3129433a47d78c020e4c1fa473d857e278a290c29120690f662908f42834b15742aa85c682fb0ebc365813f09b2069440a817d0fe20f6218ec137063900de01b87f4895f13441d781a58a5a069425743b18e7a0ec23abc5510aba19d23a5cb2d19391c762ad856305b6266a38dd0fb15291b960bd87c08c33030483c42c381820b0c83c45898b7e189a1d0cd6d1ace0e846b1441f8b6e16f42b543e98e520cea18dc55b0aa61702172c1c3083d069e1b487590c061cda039ceb50c4901c62128b64800f019c1b2836706d21b9438d8c150e963f4460c87d70eae2ff410980070516308418b8b1d14e60b8411f8c1c800f019c3eb875717fa084c0218fd11832310438d8c150ba61d2c372827317ee0d941b48c0700120a342bb8007006205c41f481cd073e0d7c03980710f0a162c2c486e10f3a37f42f6825503ce186418d82e50e3a290c0d3877c8faf1c6c3a58c410e6a1c9c1b48c3d0c4a185c58b47578eae1f5c12187628faf1c6c7e88c190e96019c1b38369183a0b8458447638e361d2c1b48a708eaf019c1048215180e3bc461e471b8dca0a1c6208009007601ec1b483651f8630ac1e490af18711c5601880648dcb3f346208c150e9609e41b48ac087d33054033874b04120fa232ac6b51df118e608083670e6e0c041999074845f06e411745ad80f6426a2a4c5791f622c922a2c0bd08c618c422043e987d215142a185139bfe095a1f4c1cd073e1e142a4879d04ad0e7e80281cc8367051c0d984fb02f10e46409880887170da43058736830f06a477d40e18b260e5a013c0e1093a009c1cf414f829e16b20bfc0352155038628c85150a36009c5e184990a26146428a851b004e2f0c2458f630722295c1c58517178a0384328871b02fe061c38a8bbf07d2168c35a85931792171c34d8f7910a62e4c3d983070dca4244417834115520b045e581511d290fa601385130a2a146c5ce83e91c46157428c8bc309160e2c28b8bc501c218e433686d1166518e601385150a36146424f8bc28a27146c28a802701c2144c1c585191786126424f86728a27145428d85191786190431e8b6c8723146c28a80270a2e2f1477784ff0a020e2c28c8bc301c20e442b1849f0cd90e460138e430ec50e2e070857b0aa2009c28d8515173a0e2c71183e8804f038401384731ddd009e07080270d62195431c851307f23bbc37d8e610ec612c425487230e420e442114655804e14cc77746398c72145c28a8b7e8c73009c28b85190eb212744db44f78eae1d4c338449b87de062c69443918df61c9c29983910a21108e27b83f4872306c432a402781c21454013842309363bbc1c885550c72282c2398a1c8c7303847778423004e145c28a8a0101c23bbc23980e107223bbc21180270a2a18e430087d68c7318f432185130a2a3e2c71a836700ce3fc45f78bf117322e5418b82e117ea18e45f943919dde126c211802701c214541fc8a13143211cc4ab8a1f0c9e2f341dc856b0d1a25b41c84a1f8a2a108c01380e11dde11cc1fc857b1cbe1f5a50cc37f06fa0dec5954a139dde108c0138a0b81c2145c28a8a0188e62f4214acfa100660a5224dcbb30847038421184730a32009c24e8a1288470fe43b7402787f2126c3b784230936009c28b851907f213e470589b797be10445d6482f860e26da211c4230d2a20ba30ac1510306115c30a497d8a223e5a49bc1510c2b1b7419d44238846126e0138bb28847009c22e80e10a2614641fc84230936129c505841117ee2fa43008e5f1f1615ec27c866c893714642538bb08923164c7ea4423804e145c28c8be1175a145c013851907f2038435a8e5f08222f7a013c5150a2e009c24e8bb5004e127428b851508450fa61f48c3e804f009c0c7845d01c20fe4248849b0a8213e433844918c2a0fe4013896d09220fbc1dc837d0d1a067c28980e11f16038428a83f9126e15ac2bd838b0c46280420c8bb689231ca4248818a92db067c0cd851307f21cdc4b683eb0ec525b624984bb07dd185601383ed0ec50fa61d38bfe804f127401380e10ec625b435386b512fa145430083e9071618524b6c0e10ec6127428a8a190c0225b466d86158c2a2eda50cc0270ec60fe41fa848b12fb3a745fb85130e6e12d461d482f88ba19c4070402787f2009c694849d0c02145c28a8ba4804f0df450c83f908ba038428b8515105e1164242802707ea193c2bd838b12f920be24e882e943715ec33643918c120e441fa496d81c218041f48cdb07170e2c61f482f8a2e14545da882f06d2019c7f88bef05222cd2417c0e11432145428b896d07f2040c41783f50722122c1be85130e6e176c2b5857b0c462c4a50cc76301c219042898103105e2fdc7c5497d893a2ed230acc430c2a30fa3b1cc43078e30b22d6c14b0055062e0ca83eb099503860c585170a2a03842d6453587de0fc439784f78336124a0dec1950995038650f81bd0316038427b860106fe42d428a85350ec6286227bc5190a2a0fe41f784851435038627b8a1f031606f485a851507f2) (ReplayFast.packedGroup 6 0x19ec33e8f85056630aa257c8eb0566225209fc749027e05f44b882bf112905f625784d107fa05f2257c3d7012e245c4f88958827f1c5c2f8897912e206bc1fe813f095d133e3a483d7012e250c4a5894f128e14544388415099e1b2c48885270cfa208c413883510ae184c86d44c397ca130a1ebc89f056e0f5a26cc6731d510f5e44f8b230aca155c2b3855f0f06227c15f898307ae25ec20b809712ba13840d685291046215c43c84d90dc2162226ccbfb12a20f5c4bd889f082e025c4ae84e1035a14a440f8811004a0064261897309b2023c563892a89870df41bf84cb1cc2130a43cc09706f60dfc5f24589913e0f5c4bd874d012e0dec1bf84a9163e0aec3e0872f118e24742c488f287af0f5c6ec8951012e257443c8be1180e25cc298865890f30f5c6ec8951113e1004012801906fa36441d789730e83301c04743d7804a00641eb874109e226123a0c9830bca0f5c44f84191b4113c6758808e87af025c4ae85670aae24fc84087410cda26141eb8973180e22b427885311b622fd40918bd08e8336f41eb89728cb30df426b83af1b290f5e04b895d06fe135c24e853112c225a204bc3d7012e128c4bd86e1113e0afc15d82af1306231c2c488f087af12641eb88fe8c6b128c21443d787ae128c48145f581360fba1ebc8f9081e18d404b83d7112a1d14268852710561f3432c81af0be9196604b80250032196231ac097004a006431a86598a0e023a31ac74511f23e4441587cd035a025c2fac5670052007c0128019011e02440d880f10bea0d64181870d1d3e05e4750814500da0b6c1838f3511e917d63a289930ca21c2c1a083708b57105c44544fd94861892201c50708f10f5e27e8c1c830b0dec1bf867b12d5025e4878fb10ace00a40af873b0932128c47f890311f23f4446f8bfb11f606bc201852f1046202c79588f5012e0c0c184891f1165025e5fd88fb070606bc39d84030a5e207c3f68823101643540c283d71e5623d47a185191f9220c42fa8ac910561f3442b887904e60dec3a089931ae618d41a386590b5623dc04b88b304b60c2c68f4fd1855e22127e4c37d06fe1b1c36288f7030624027a1c37b06fe19ec33e8f42938717e44e14fb1804a0064048491786f60dfc33d867d122d24461bd837f12221f044a24c2b86f60dfc61546358c6a194c34e496b8cfa25aa7c2c37b06fe23843e088e8914b0dec1bf867b0cfa22927a9c6c70d8a24927a5c1830a1906660cc87369e8723d43e088fe8f5b0c5c16587ad1d013cde0a283369e1302f46f04efb8a32145c2214a47948e3f2277cc61107a610ba777c0310b1a0e7a562c73f15893a7645f8383117507b62c681ec9d2b1b04735c7290e0923ce32582af11e5399e183815e91e723cc478875121b638962d186248b1316242928dd797f610a248fc1ef1dce3acc12d82da8b1306b43a684170a5e208c42b87dd0b1201746eb860301ce3a2c71289850b46436c48f830b1e4e38ba6ebc37b055e375c4798c7b0ea216fc729c09b0c5116261578e530ea23a2c31485890135394e6ff837b06fe23cc4a989410c06039c4c28e250b46436c776896b923e1f044b54e258c06039c4c2894106f631ec315812d0e42353456a8307123d2e8e1be837f174537fe1bd837d17d137661bd837d0c0210941f74dbd89f230726c6c56700520b6454c4cd985e6080a499c5150a32146c499894a988322dc0c188c0987b0df41bf8921030624d261cc1550a19245e48b87c112c51bc65fd86f09857221c3e0889298431d142934749984225ec3a4898298431d0c3a28978914b22943e088aa983b0df41bf8ff298330d247294c15804a00640aa808e980f13ec5ef4bfb8c1a2fea5fec3830e263caa5fdc37b06fa02a41fb4bf997f20aec156887e97f321ec15788b097ef1c24395862497eb0dfc6d2846319552fce1bd837d0c020fda5f8c37f12c12fbe27084d712dd2fa630083ee97cb1ca458f4be391fa01c45f0c0250032023a4b0c4351b4901c65ef807106f60df44978be1128e2f8c24e89610706360c1e48d8c97c70dec6c48383093a25825f0c37d06fe135c6d28d95086a0ebc499c49d128924be1be837f125e24d426b83af1b7a10d424e893297bf051c7a94bd589da135c4ba4bd186f62f3e6d68c8311970e946c442ab919621f4155887e91970adc4654bcd835e0d1c7c24bc9815237625e2c5510aba16cc03942fb8d0e0bec767899a976f19242294bb39bda3d425d8c2b7134d0c7e40f87bb063d2eb60d88f7a974b1d642144a47869e291a271c34709c52cf683d8b3c94ff1cdc25d8b9c935729fc15789aa973b191422c4b99809e1f3a53ac2af14e92e5624c851097270abc53d4b6da1ba28ba539c4ed1b39295e52b8e6714e52da627384e115652ce63008b38930f43744c34b599602441a59ac99f055e29c2599c9b1057629a2557cb33155e27aa599c2bd057e267a197c2f5065d135626a8e3a96630f1c6724a459ea22e0459845af8aa616ba4ccc999055e2912598c83905452cae3208458963b2cc4677856f19d92c5e33086650ad518765c2841713d5186e30d861d2189186e6cf861b1b652abe15d8a90942f285c15d8aae96273d4441c4b098386013c1bd803521512b0611e8fae939f0ab415d89ce936f158c4db49d5857a0ab415d89d4955318cc1654a7394ae32dc10a8cd894af)) (q (ReplayFast.packedGroup 6 0x6061a383b081cf129c218409d845623e40c280e717f624cc1b7836d060601c41b5837d06fe0aec45d849f094e1294203809d1d3a22fc46188bd0e262ff429788b5103e1a1c3f683db0e321c5c241847f030210d41908c40845701c447c818501ce2fec1b7836d10f6223c24f84a7045608a4449889907061bc41d54185830a0f562538070830b039c5fd836f06da23e4038818507fe0f5415f894f093e3cb426143d597f623e41ff8071111e226444e849f1e5a434c44983d7110d06160738bfb030a01c2073c07111f223bc5fc84cf10fe127c25388e913f605f47c9881f0fda0f54473809d07060f6c2f780e687ab0f5403844cf97f223bc1b7836d00e223e4157849f094e224c44c89c307aa223a261c91b12f230944b343d78fd63caa1eac6010c950c7e1a3831e85731d542df86c085271cac38341858c06039e21480e682fb10742d541318e7e3b7a04bc48103023b4a038c07106fa0dfc098818507f237fc04b84ab0306248c1fd8c3c812f05f409881850ace155c04b82930cda0fe46ff83d705720df46cc865b12a60fec4a042b98526025c0be8131030a159c2ab866d07f237fc1eb83c70986196c6db4293830a0fe4012801909e2061409883f91bfe24e20c2c17d012e0ae4149818502fa025c2b380290aae0df41bf867307aa364c6cc84631f7e32921eac37d1b290ae60c282b906fa0f542988d9487ab0df46c84185804a00640c28741030a0ae40988dd902fa0f5c04b85670aae0f5433684c30cb6275a261c975075e254a1eac071026206146ec83d5124a0ebc49142b98262025c2668be2830b05f404b8185052713345f78c1d099d06160c2829306fe147c36888cf0aae159c04b813104e6179c26c429386fe061404b837b098506160be83d7012e159c2ab8535052606143368509199a25d2149c13102fa01c404b85670aae0a4c49382b90da61694285835709b116961bd802500320dfc5f889630f82363404742b982fa0f5c04b85670aae19b42848ccd12fd0a4e28b81310a6a2fcc0ca837b17f605f403883d7012e159c2ab80250aca00641bf87450a4e207c0c2866d0a122c7c25486790e521f047d8808f057224b47a9827111c6196c41882931a710ae62b3802906a642920c2c13117e606541bd8bfb012e159c01480250aca0dfc0c285a50da617c4136833f05720b622f8c6d306aa3aa22d2cbfb00e2222415788e28a6b23ec1d78900826304c448444cf899e13b430988ae85731f042544185812e159c2ab8672826305f41eb80970ace155c09882b90cda17c40c242b982620dfc33c809706f614d458f413187ae1d0c0be807106fa0dfc32c869b0f06105415c84e10a4e12ac0c1851f1746208c41088a70262215c3bd81a90b4a0dac0ae45a580e20f5c3a186a10b4a30f22f3c0710d950ae615c82bf10fa196434d82bf0562179c0be8bef012e36bc28587490e751e0e15f88988bcf025c2b385570ce6179c34d865900e2025c365870b0a160afc158873b11a21d2657488de8e7701c444446cb91ee0d54468469b8cb20f5c3a1817d012e159c2ab837d06fe19b4365818317aa142439d897f082a149c41188571b5e185c804869a8e77196c73e46cb8ace155c04b866d07ae05f403885f11259196629a82bf0ace155c04b866d02fa0f5c45085f18cb617946db453580e236f41ea892500e20f5c1be82b111c62fec84089211572248a1eac6d307aa1d4c04b85670aae19cc38243d586aa0d5c467407182fa01c42f883d709c6240a038c3d700e230542f886cb1146301c2b38557012e19b432c84ed0cb60dec1be837f0cf619f44898db10a620f5429a89108cb313b432d873b221221a442b88d9060e245424e865912251b2e2f884ed07ae196c2b38557012e01c43368db10f061d241bd837f0f8217c427683d70cb61cec3638c150ace155c04b80710cda1f8460388ab0a321b2c41885ef06f60df429883ef07aa22a23f0c37b06fe1f0404b84a88f071d242f883d7182a229460384e3122d1d261bd837f0f8217c41eb865b0ace155c04b80710cda23fc32c89008d971cec43191088cb30dfc21a8daa89c71b1c0d784e28c2713345ef8bd48be301c448744cf89e613bc4af413fa0e235ba038c02500e200641bf851f011d01c660a8071012e04fc26b88fc827f04fc0bec09711f904fe038813f02fa141424e84cf125e2fec2c4c8e5055e222a267c3d7012e0dfc32c8da5086a25146ec8bc7210216946d6417d82fa01c409f837f093a22ac21a85311b4905f60be813e80e304fc038817d9d622f82038c071027e14c40be897107ae0df484089350b4a12be3f08d9682fb25c41eb9081126a16946d94071827e025c0388e8b11d61d4c31482ad01362302038c955004a00642988071011d04fe09f817d12de025c4aa875109c23b0c411885707ae25bc3a2809706f60dfc58f84a90e5e1f0431289bd122905f609f817d09a21b2c28b875107ae025c1bd837f09522c7c3e08679095e23d20bec13f02fa10a45fd89fa82fb0f5c3a38dff129605f42fc8e8b11d912be3a28ec31046207c42b883121b617bc71242b3886a438209fc3d7012e0dec1be837f027e133c159895b12f225c44388967086214d2159c13f099e2fec257858911da0acc44c45898d96145c5fd874907ae0dec1be84d1082a149c4138589106a17bc21883ee8b13) (ReplayFast.packedGroup 6 0x30a39bc89d0e6d068644e81a091530c0c06248a7913a218c1cd48a59872383a451c04d04763c2a450c55d0aaa171244fc58d1059227680c8c2f188a41341e38c32913738ec57248998f0e1d8478945c38aaa170a44bc031041a3e6a44ac55d0ce5224e54382bb13bd22462be9054911f0b8430c488d8b2a1712445d023078922265718ae509a62baa443c4a50625221601a80911107006c036487f8022400a43ec72f0c9521ee2f3862890f317e43c148778cfe4382439c4e71df921c615782bb14f521b62bd86b720bd21a627384db16fd137e3ac8601084a18a209cc4df02711b5644182af05c9114636a84512109218e02b907c90c3054436e8f9708ae0cea136c0870bbe09b242ac3c30bb61c2241ac3031c75203e053802a90130adc4d043d589fe0f523e3c08b0112159209cc1391da61f1c67940018002002c07147ef8dc216ba3f5c0bd08811f862b085950b26016c01547d98da21c12362ce43030504c636284d31062207c09847d78e5e1c8c36047b78abe217c2e041c9836e07222cbc5971d4d0e462c6804705220e3c3ec8ffc830b0e440c2401980322c5a3c9c01917891e0e00c8f548ef700644db4037803200da20fc019083d05fe00c817e8e9300645e0468980321a22039c01900e5053e00c814e8e87006468347418032343a07ac01901e91cee00c8a928e4b0064660471980323402340c0190d011c5e00c8e3e8e270064797470780324192378c0191bb51b2e00c87ee8c9f006432746c38032420a34dc0191f3d19d600c8f0e8cb300647ce462b80323cea309c0191ed517e600c8e828bdf00645aa45e780323ad22d5c01910d9169600c8e1e8b33006473145898032391a2b5c0191c61077600c81dc8ad300646f94567803237c22b2c0191be900ae00c802a8abf00642b54557907225b45cb90888a6b381c1af452f8e5618aa0ccc197033114760d48ac48a0700d47fb44f186aa3ce2275c0a510a913662bd8c72899f01746c5426b95fa09aa21bc569086d130e05387d68907180c40444818ae6428a0d3c51d034d11fe2128792805301ec0144027804e30c223ec019051e0b9476440b3835a02ca135c5d904d510de3458872886b428467341e18c8207820f4c27b03d110862cc847c842f2e1c62e4017842e005a206c4251d61102e3a98502830f04dc274818687af0f2464143d5828e06c47b443ab8e7e14ba172c8db07560f541eb82e50816102444d43d591060eac46d840d057e0c540df81c305ca10242108341051a0f52210cfa50e5e28fc48c9037060e260424f893b17fa2592206c8db057e07140e081c31f4a3904150872b159624a2172c2e50382070c720894c87570eac46d840912ee0afc44b44098382070c72043db826e203a1ebc3ab11b60b941ed83d7112d0f6e1d588db05ca1084206894887af102444643d591a60d0c49442e5815218341724391872221821d5c1c30382236c1508fa5031e39047a88f7d0e4610ac0df81c30a82300400b437f89d63af21bec60705510dee3a28e0086e718345c0436f890a3c021b6c6a70d621cda190c173063301f478f42e9905200cc80742b396b610744f142ab8c021d5435f862a845f180407dc6bf01f5086600c86d70db6376a0bec58d045d03ee3aa8624817f27544ce409f899613143688510813b2ddc1a78a4c80e32ab451990dd1565017e50b82bf057a2692012cc77074a35b200cc019057e221200fc3a51a9d006602f809d06f6027c03880190b7e31ec012801f0abe129c1888dd71311027604f802500e2246c44e849f094e259c4bc8bfd055623ba02fc90900e2129c096809f003202741bd85bf15aa375c4fd8071093e2214157809f004a23844748bfd00be1804473409f8b1224f40388f4f0031018e3aa8ed480bf006432580708033017c03183211116006400f806d013e0f5421440638576018a04fc09d00e20dec63d86bf18e1018e01288b510f622e4038849f07aa22fc4618bfd064222ea02fc02500e2127c25384a500c6231445a88bf117a017c46140618bf2027a02fc0fb0cfe146445c8877013a0dcc1be837f10f62ff4030805f035a05f445d8bfb17e622c404c819509c214a4411881f1042202c3db87671096120c24082b305d20bac05f858d086e23040c184cb174622dc36188c9063204f439f8fa90eca38842f9878080c701c4252801f004a157c101806306da01c42ab801906fe1ae435f812503be0862031c93100c622421b6c213013a340a190cbfb17f10aae5fd894e84570cc416d402985120cb2012c22b11f20aac03887f5004a3b1c30184a50d0e0c3c762809d0ace00a41bf82db06421d2c47e42ab80e20c3c09187f5004a3b1c5fd837b06fe1f042ab801903be0aaa190c0710ace155c35a87251c5219d2155c09d06f6353c6388cd3043e3a72012c071094a3b141878687004a15942df8f2d05720aac0918321049e0a1c13642ab91f20dec038830f0d0e040479682ab094e0dfc3e089fb035e1d341b68f3d1c32063c5f988fb11be270c47f436d813a0dec03885bf061e2b541fc8ec50fea129c79689fb206e0d043928755049e04a414680710d0e0d9c00f80250aca09c4198832f13221cda190c5670052155c00c80f72066242c33a422b80e23b14187837b06fe1f042b3802906fa12941158bc703060b6a115c09d06fe35520c2c67f0565))) (q (q (ReplayFast.packedGroup 6 0xd8a5d8c40f01b509be041826e975b087c1098cbe974b3adc7ca4ba38af6231c3374b9d80fa0fda5cbc57d1e412e3e03c896e84eb044c13a4b6da11e39fc1224b598b2a230a5aac20f0b762c8e73f800e95270a6c122496b8dae1b6c20f496786ca1cdc455896a850336841408ce68d13178434449418dae0cfa486c7291219083e107800f04e62a4c4b98035216624cc03b8090921b178434746d98dba35fa21ac43519d909e63a8862484ef0adc4f1427591920252107c2731526259c13a8a9312e6189c107800f04e60364312871f14ce11a44a0824d06c60d740a282770db209e44868f6307ca05b40d0427784e609da4a0c20f152609cc06c86250eb211a43138973001e0d8c1ae81451646250413c4b2384e609d413bc00f041e09da4a0c42907ca234a13bcf710aa639fa13aca9312e6083c007827314ce0924127827506c60d740a2830b04ed09d61078273152603645338249049e11a4312871f001e09d44a0909e962f059c46488e300220242580c6451d252bf615b90f48a5f1c7c2974af590c60e72569c8c70ce615443494a93841e42ea417c8ad1185202633e882e86c31be41b0427791a609a6134818f21fe156c461420f84ee083c54986030e861f3a107c277152620241078e41041e2e1c7b1827895971a3c39b4ac58e520ca417e499380a2080a3a1c01b0e85083e5498ed50ea21c84007827300f60cac84d820f02023f940d8891106ba0a6485f420f84e6003c5498ed500f61d6431383f90c0609dc1a08ee11e32264c153820f12262b145d84993801e09dc4c94ac992262b16181903695732aac5b68aa493273b846f6899310112a4e1398277218d29fe3a788be94f70adc4cf494f99d611946784277929e3b5413b87590c4e2e1c21449899312373a50bd03713d125ee226850892d71b5c2af4949856e27ba13bc94f142609da3a1c0110e850f661ec868d0abd09de13b894f129208cc7a8896a929309dc007827306c60d740358949214d09de4a78a1312f6003c139836306ba09dc50b824c84ef253c76a87590c4e08c413b497b929e284c139800f04920a64127836912f60d724fdc64508f1253e4a789fb04e6036415280a104e600f4048427998d609e44b84a6d80321f5a51fc3690b2e394250bc03d129127ee139894f13e300f43d049d588da40324e9c0cd1d250d8637f873686570cac0b383609397355c2328d5c938732b462583a519451a3e347868b0abd26f62b381a0936f053c264499d8ac60b72354c74f051e0b94354838b003126162ed8736929f09cc06c894f0492093c1b4800f04e643ac0b389b5130a2e1c7b182749327156414089709323158c34946b38d521acc39b498988ca36ba4a4c28f05ca0a641338948930b0a64469498391ca03524c0c41513d125fe06a847c92f70cac46949798d5a1af439b496b8c4e2e9476a427f9ace31dc1d18d6284ef3d44214400f84e609fc73a8553001e3dc413b896a801f09cc13f8e75001e00f4845809092ef1c94384497580fe02aa4b9c7270e6a18924b8cdb3205a321a4b7c113023e0682012c0251ac50a0e6948f6318f509de13b82831a6125ae69082791add25a62ce8cd892cf1d444b2c0d90c49258e28685110e9229b204fc09f0a1525863a7870492bf080c39d856903411d0e00e874292bb06544adc18f02f12566394871f0d8125560b781690341254e45b8e350a11254611c8eac929f422c84d494d89323c02404c2b51011252e0d887fc85a70b4c2af46818d0216624a4c56711b524fe463855e84ff09fc49f828319dd08de11b8f0c928f12341cc4127824e04544644945824e04540d0427f850209fc6b7494386163f7a4a0c2ed1fbd24fe66e82811add24f67ba833c927722b41024939822e24d64648090926704a408b81a092631cec0d0492f818e00aa496c1dd0e0524ae03481b10e7605e2494ce6715ad249e8278fa0924b053c26349238e421cbc31446eb8dda1bac6e54921855a274a48fc5791e8124767cb8fc29237272c15689a09233191c16c43c58982176c1e244bf897e066248bc7490991245619a827084330d9410c8736921338dc77f8e54829b05340a4802a821f00ec087811b1192242404781611161244e0c78f2292230d9c08081a08db3427419c41bd87721b640de83f6921f0c9471b49098daa2324481c03b0c56023a480c73710c62f6247fc05500a2068247ec1951c92379430283f491f7034c3268c0291f30a1c7fd48f79d66313c22b48bd917a23d60b081a091e732ac654845f196123c604181a091df0f041df85db098d23b614d8cf891d719b4474863d0c7e187c310873691d32bd433648e78aee072a44ece671505218e44e88628b2f22742cb47b7913a1eda1b6c89d06d9239644e901c91c722745ac48e1913a29fa46fc89d1739236e44e8bac865f227419748d9913a342a469c89d1ce50e2e44e838a8c73227431c48d1913a2b4a467c89d20e51c5e44e8716919322745804645913a1912463c89d1f15231644e8ed69187227469348c1913a3baa45fc89d208522f644e90969177227470a48b9913a424a45bc89d1c51191e44e8646916b22747bd40cd913a03322f7c89d0bdd22ce44e8b8e9163227473d48af913a384a43ac89d10e9217e44e885e915b227474c45a5913a16922ccc89d0b311a9644e86a49157227471c40c3913a) (ReplayFast.packedGroup 6 0x356a70ac0ed02c2218c0154e1388924212634c6d512ce1ca47bb4a318cc619ac2af4a29946231a45144d57811602243894d519aae0f246a84e079192023a48dc91b14e93806322845299e7180c679426584ca023a6ffc2630abd29d653a89a084cb01f413285e09beb1b642864def9bde05cc53c4df38c061dea6f8c989150d37be18c8bd29aef35dc0704841908207325e9cd5b17a6354a36fc5dd0dbd166e7b1859a90eb070c01d807b1f9a159c43a49ed8b262bd21a4c34913d9301e1fa80a71e152fe66038bf9216d376e45c855e85ff1a3c17f459b989e0e5c227859b05fd37663068dd8954b268420b8aa49bb302a41544a5394a6157a40ac5951029375e39b85970d25266e4cd8e8c9b9f23fc785471d9e16007438e4dcb81960b6a6dec985078212f41f681a0930310644c04d8d88e614425a8cb51068e2e226c5cd8b07392e067d38b668c47188c72f8b809b1739bc2cb4d879f0e0fca6bfc14f099532de0b6816703412436397890c98d7154476c40cb819631aa618d0c71c12299a479cc3111e6119465b4ac9a06e2a3a1dec9850779033e06780cb15920b5a6b9c98507851b063a786c099b3336465649858bae26123f9cb810fe5358e2eb85db12f1332e35c8e7087170e2c66588ae9a9f19942cc4d3987e20fbc7b9818f03362332693c5dd0bb21aca683cd0704d9347e1ee8fe91c452b2e1b38aca9a1f291468047f38fe61cda5d9cbb31ee5342e2708d9c856b0ad46cd845f1b45341e7b98838986705146194d019f0e24dc7e145c38aba170a67dc64f07e933ce7b6867499b336d42328dac98ef1a3c3894acf97b6167c10b42198eaa08623c1c101159d1c5e0d8871684d30a64134477b9f4a1e0a3a0c5530ef5102620487408cb31b5432c45ab8daa16aa535c28714d527c614389f093db06a472748ad850e27b20dec605037913ae07f84ea8b63078c456432f86ce0cba10dc21b0b61319e2368fd294b73dfc6338a5a85a702ac0d0414982920b4a53ccc771aad11a636a8468934b273c4d282af14f1246e15d891a99a300d404788838026220a5fdc64317f533061af828c997f2e241a78a4e91ab187c310819886570bf446a856885f30cac0e082f8974b2e942e34cb788c236aa63bcd530796356a389c8d50e2531ce6338a6509da296a637ccd1043e31ba169c01705a60cf2635c0cf03412aae3218f6e945f28bc1a78aaa95431d543604a97952e0c1c5504c6789de13cc5eb4c5f85aa041c16b4c4592c631140cc4c5d8e161f6428542d384c60b4c19d4c5383ee0922622c4b90a191b0e39a86c29883158c2ee85ad0e6d11a62f38468987b005c38c86b71d5130e635f83129867020c1384c319b623b044794c2f94920d3c5b34c2ba1c61432612c21f19f530763928736982b179c39b43d987b21cda3c9c7550f2529065208aea980f2fe46298213196d2fee32080d497f3082410f821d18bd2fd647f820097e70f1c63e4bad975a319c1048c5897e30ca44674bef896614225f2c34f206d2f8e4638fc094830d3c5204be18da63aa25efc72b0e111a2639486888f9724443e58eb297ab0e8c6714bd1908207425e3cf9708ae1b62456c06711592ec62278bb095e740dc5794bc58ab6158c34988aa9783165c57a4bb197b63e541cb4b558eaa3b6a594c14f09892c8e1a68a54946b13442748a34946f139c51b4af98dba2be2590c2d9213d2bf627484e1146519b6463866c946f13cc51b468d8d1a168257cc4c9099611ac74946cb8c062c82361c6cb005603343614ac986ca068255fc01700321c1254fc49f173d2a3663a80dc947700c47cc4a2d94760c1c5164a898e4e1cd431143a79aa631c41d38d58950715442ae866c94f701f425b83be82fb0dd40be4a718bba1cda030ca8d150629c454780611511251e43189470341285e3ec851093af3d8c1cb844f1f29227644e89898612057a4a4ca9f060e2afa2d6c5910d250cb62dd8e7486571a3c17e42b593ae3c0c653428196520e8c6c78ca308c6361a13bc123142d083e0cd862d054d003e00782b514f5075e2328c82801f075c195820f001e08ec13985ad1c81003e1958369041e16fc007827305021d647178425129208e47048e41014220e4196830b04e6036439b800f01263c640ec802313fe128c24e8ad311be1c0c13b4949841e0cac14087591c5e10941b482730b7e03642dd85b50daa003c84580931e320764048816d02ce00f412281ef093a244c2518ee9107200a448b873711a21a4c4638eab04ef252413b85eb11e613b44c442818656083c5aa8ac904723d442148f5105012b26107832b04e6003c2df80d921163c645aa85b5048a244c0f78ee9001e00a413980d921163c641b4820f21d605b40bb8e9711ae432457c862115921cda57ccf7305012b2624c869313f7231c4fd42819fc60a02195c32b04e6003c107811721d605c40b680351bde002449a44698bc2157a195c20f001e09cc1958b5508d206d4212809302e2059c0048bc500ee2be4048446996aa083c1958273001e2bf423480670012078c50bc125048911a61fc8341012605b40b8816715922f12195c20f08d209cc06c85bb0c521d6457e8b231762083c2dd827301b218a43ac875116461c9c007807b06563c645e08bc512260c0c0078afd08d20d0420782b7142d2f1648888d316b32d641224bc18362)) (q (ReplayFast.packedGroup 6 0x239416b80cb07ce183a514c4ef09da28f2324c4ed09de135c530433989a22dba19bd01102f60ce419b8649217126064348b88917b051c26248b389c2135c5bf486f82f6404471b40cf819e0b6230ec9810c391d8e0f1806702de05a447f81908e37176c72146df8c563a5a311c16b126906460b7816911c500fe0c8803f09971d541a8c4a71c510cb66da8ebf195908466448d8f074a36d20c8c03f0b7e1ad435584a5065a16e42d987550fea1b5410883510e321c14543835905123904265861f0b323eac6ea81908997129c24f87551c1601821a8c211007e16fc3b1803f0d561b541a8861f0422129c252832d099606c404580891caa03a42b3802b0852029c45e44cb8daa08642df8b3a86a3084401f85bf0eaa38bc59a4211807e16fc4488bf881ef1d24265403f81ee0934311803e81e3345c754403f842200fc07b90cf02e205cc078824d10de19c46ae820b8e36057a01fc03f1166084201fc0f7042200fc1a8875102e605c45fb403f81ee093401f80f70c4500fe07b821106a203c4074903b049a00fc10586df1a910d4610881b11c3228a407b8350945308440d88a2903223a8c48987fd01ee007c57a855101ee39d41258c30945303dc514824d1ced28a6105824b150d26ae57882b713f925266b3891b878e35920b2c0e901de059423e896e90df1d445fb47ed832a067c5e0451d890e1cda1a8c24d1139084607b8a2f01ee093431180f704221d441a886270c4a2e446a842118322244c751809301ee09343f68a6b0516189c7048d17101a0cf44378a53042225245168a47152e29d409b80250a3a28a454e47ed81ee09343f68623901a188a3f6c0f704160644489824d06a2189c7048d17123626ac00f87ed145312743ac842511891fb61c083f9130e2e4c6348997103e1fb451482af21ba2a02634c3dd1aa10d4607b8351145f3c7c03b807912e625ba1d3c07712dd0d4607b8351049a2034437889d0c4e024c14580c5101a345c4898e09049a3f947b281911d4618441d38a751f460f7400f43a78a6230ac681836117b2007a1a8c0f7049a0e9c1a88a2f00fa023c01e8627172209e436a8d8d0a1a160444e8fa310de2a261dc868e86a303dc12683a71d460d44517c49d036a1d642988a891c320c121a8c3511432188e437889c874f03dc12690cf18d201f41d38fa307ba007c54343a7874e188c3a88a2f1a9131a67518bd30a622f4c1a8cfa30c02345c3128751185503de36a832d01ee39540b88d7706a203dc36a832d1a42395407780e91be6044c24e842501c2188430f80890c56016c0cf8def0afa224414385b518d2233c759898e9bdf2fe41228b349aef03dc36a832d1caa05c41a880f71a4214c475080e90226127421280e10c42128c196861f0daa02240b0862b00b6067c58088ef1aa1348607b832d06a2348407884a90daa0224315810b821610a2690c0f7065a22ce36a8e5481ef22cc1968d21048a074c6bb84a31f5603da6bbc8b31a4237bc5b68d77095211d418c836b027d37fe0af8307168937be4598def095211d418c8d509bdf22cc6bbc4991f5637525d0c4990b592d060af8307168122ce6908b6d06a20cb4310861f032234845d086d50b7616d46bb8c4f1c3206d4254886f0d163a8c4598eb305b638dc84384789aef0d44310861f032234845d086d50b7616d458a832d1d4622cc52989131c12263e4c7883294a7291c6a448b3916637fc5294d219a422e5e0038b969a7b11dc7e0407f80fe25ba453c3e5114d2e5e08f8113172d34864898e0911222fe459a4b9791923c7a196c093065a03a40778b971be60914533432d92260cb461845eb8bd6197a684c425072d31860da8e1897432e8c4638e4f1f812c560ee8704927b218c0d088a7014600aa1a8ce7b0b6a39c436a8def1cfe398c1458e51127a0d440d8808902e603c40b08b650c5612a42618a430c521c9c453836b04fd0d4649e8e7b1bde39fc7318e711ca20a1c72088330516290c314875917423d6c1b58b151a4234241a88d3c97430a2c6ef8f1e927b39ec6f78e7f1cc639c472882871eea248c145803d0b6a15f436a8ea31226395449e8a4313760dac13f8fc71aed2c56058841d17422c54690829118c135de2348bbd1aee12642428c5f1e9138fe3a889769bdf39c473d8e7f05160a1c6a48e3f0ea237bc36a8ea31caa24f45234e7f9ce200f42be8df89cfb159c02d4e7b912239c2108ca47045208446304e71848a398c44e8def1ce139ce347886e9ce309145fc89131c122cd2731c92310dd395604580891ca7159c74b48f180fe23c2728c15f060e2cfa529c8b314a5393e239897697ab2f5462a4e49818e233a723c6d904da060a544c52f1cbe2a244628c7a8f470e5c1cc855b0f4525de36a89769c7f39047294e398e4a389a470c48711c10cb619682449c631d54714d1050c49389653688b69c431174749874a9ab71bdc1b64a6d8daa17f42ff8a6c8dbf3884534433186621b7a68ec9370a1128762ee8a1c96772a545428a8f069228aa44dc9851c79042e0858b3a91131e54444889a892f125c4fd8f56973b01dc5ce4d0f810e343a681cd5b18e235646818d1d0ade0a4410d4987934e261c4d64b3b814e2cea4e5c9cb193929c67e68a7120d1007e6ac801f18e1388e209840f134d38861a68a949a6b3ddc8088d349c3f14442634d519aa2) (ReplayFast.packedGroup 6 0x329213dc27b19fd24e629e803512713c4e01a88c0883f1c0c4ac86cf0d9a107a787c32b0ea61414396800920521c0a4c1ce0113053c362158eb09e0720bc4718119007d3bae5c389b29dc32a240d0432b86561d4c282817108162152195ceb11dc202240b0803b094e04941ac80170a7a1d4c2828f3f14aa1c2c384870d08ee22545f188c70da60774818857f0656048c77588ff207d3bae125889d913a35424acc9590e053b860b8850514aa3b7e089851c9db71ae42e54e1f8026022c70f83c29db315ec39b87250cd93b5e01c82411a753b4e0d28edc9a9f078c03381c11a9d3b2611c89689d8f08ec7a84e718ce21bdc73842598ba6096232ec5790cb9144e2c685129d8736846c883c91b3923a62bd88e897bf1c8c5ef4ec18c3e3afe3528be29027164c4094ebd8e6e0bbc4724eb5846a090401f4b5f80623faa03fc0ef01d2070c015873b00fd23ae35a88ea94eb3f7c53a8204952f005400e806c81570124055468d890a1a32249cded152e23842494adf8e6e0bcc49d4a59801e2b7a524c4db13e6296226acb61149213545af45db8bb612ec71e490988f212144844a898912274a198c64706621cda289c291008e144a486ca891219285e2988a170a153ab635a89149d4f170c7e04e9d846239da68eca991a393a665b385e516c53a0e391872b0e0939fe36987530e09165e2cb839c984f2eb4545491592ae3f02260c231050e0a82042c3f7010a13040cc4083810606642ee8914956339445e945a986aa309a2d3cab10b52169a372c6e51c2d2d665ac824e84eb00ec13a4e119c22066273ec6fb0dea0662708c33514e1237646e8e109cf7070402c802a9ce32b4c39b4dd99bb20b62733c56f0aea36d2732c1e300ce386475188c2898313041e148958aa2225272cc7071ab5393636890d69b6735945d845718ae236d42ba8db28ae315bc2b88db69c270934780802494ab1c9c726427b84f60a146984a4f949e29523b5c1cb0ed61c526face67168d2e0e4948b8294833edc6b2894286970d2c5204dd98c1e0b526c1c3b90abd2e7e2b1878285533c041548dd9173d28f637489709117034404284bd111514d67cb8534933b0c944ce90ee832f236c51e8179032e372a51ec16712220b5a110c2211479295652a84e9171101860308a869a37399430c4c8f833603544074b3584c60a322b4cb351ce10b4e36a856905a60c0263ec28705452fce5f98c868413396462a820918c5280e50190d887af321c1eb8c7c820b115c74981051e693096049816f12692c8e0f78f5086970d2c59149198daa00ac709808c85ab0b5448c4623801e3f7228ec0930076188a259c4b30a392f0e47784c4947f28fc1534bbf9c8a11e25c1d03715c929961ba8d82930337d41af486990d2260252fc5150a32146c5e14a3d984a323a51bc5b104092856010814904e121a643484d11705282651b8e7b1479100668d8f8114ca136c52f43fd87fa28542008bbe87fb0ff420b8a08949f139c2798a4e9cf713a455d4b3585762cd2738c99f055a271a731c0e90b492c6e1578b1a9c9f393c5b884ed1711393e27084e716ed25d614c89749c271cec06a4bd597aa339a68dc4e91a3534f635a8d3c9a6b20e469a4bf18e3e2fc2459c4ff1c2509a60ca82688f2715843c947418daa1d022ecc5d911650f1604283c4925f0714497495f8382257a569c72115a504c628b81308d131cbc3444c418bb23102475c57b11d5215603e885497e31cac5f84abf8e9e2afa57cc15115f139160bc8141028e116a6c3cd871bb1370e06c82a315a1330e0078cc296272c4c13648b3853a43fa19cc8b306722dc2571c30b1c312b6618582d8830b2b645708adf15c6061456b471383de313a0fccf6d03f21cbc38945a583c6019c2d2416586d20592690ca2914b5346e2798d20833f067c39a8d288fdb063c3f64c8b948e35e244bcdc719ea346c6e18c8b0ae2225a70acd2907e218241ce4df39e960d7a6f7d08b054a25740474a979bda2f2454b4dd5931a13a44f4467583e219d2347c68f0625374e2d582a1032a2502466c8cd07ed2eee2328c9e940f281c15f8bba9aef10447e74bab85de0ca439b4ba9901e0fd216ac36505a92d0e12e8c688b4f2ea42d38baa8cbb19740e549d988363f7a33ec67d1685210e42189d888372e1c20d4d659c8a0294054839895e316ac78e8c6888372bc47b185510835125624a8f569abb05ac70a4d2189ba2fb24adc3f511fa256a681ce7d0055335e5898fc298d311f41504221845a088462c474595e22f6a34ec7450d3930c60fc831297f314c44794bf7893a211a501c22d044231524d0c9a105760af45014bb1970e3e1c5e44b93838607cc14d8680959f0afc5c2473d8e7a2dca553c089011600aa4d0c9a1057e2a9a1d9cb63057e277a10bc59f00b22b3c10b83b2969b2d341a28a489287250c124468f8d1e29825bfcb6716c243745244af7a06e2dc2169c8ff05e20b4a578cb871ec616ac6e982a0866f0274523833711e525fe1508195033625fa186c249061a230a54ec47d05490cce1b383971762231422783990aba014c1994a9797b607f457b805107ed203e051880e94eb01441fa42938e460a4a530ccd7062526a62088413135129366738d0d041a31fa517c3791b350cce0d083331b9528b652684dd16dd135e3688bb6830b135c0c240cb85aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfb438285090dba25e443e8b368e0b05143a785010da63d743f643ed8e461cac1f68c470e0e1c1210cc4a5093e129c0a281b10daa1aec355821906a603b404481791a3a022c28484570ace40440c18e3511b6098c1f68e4284330d9435586d501b2236410c896b218d29d601f8ad092a71d541b28be10dea198433286a7182921f60d881450eaa0d9425284a70daa022404589530ace21f44608e968fdb1fb41f74a719ab61d5a17cc5dd219216643a4833105f129561a08ac893db27f420b8ba6938321fc0c88092937b3c047b98a7492b7047c0898e06911b08d4446483b8af620ea3b9c0bd0ee6038a49fc5c91d6e00fa49cc5790062088c0e7492b8476229e02687ce91470d1406e4275823e09d244cc5731132331a44ec573044e0e940228b5e90f31a1c36048579e02385c4ec48558afa08fc77147e19c1a00123e3c16d114e32da3b1c6ed1b611cd61a78a2a8d9b1d44863463991fe3f6a2b5c57b0d6a11cc0848a1a86f71cdc1b68b190ad50b4e3678f3081db03b4041861d06b218e438582d30d9a0c2c18185b7099a03b42d1808302be0dec4f487c913b50dee3a38acf035a14b4411885706f60afc5a346cd86b218e4385816f02e60b4c00b808b0112159c36685b7065e349407680831d2e017411d824100d2355c004861d095216240af80991aa639446ff8df710651b361ac86390e1603b474345b7802e1d3c2db85bd16291a2e0748ed08c731ad407686390a0e245231cc0ed0112022c2bd85c112ae0b4c1ac8639048606c469e8e9f065605e231cc35901da18e47508359002e03b41698639011624aa31cc9571a7917f64ad8e42865f1c8473542d381da2aba084c6fb0dea231c6ed40ed810603b421481090b7e05ee52189ba8213020c07684291d1604242838891065d0426084808301da10a474585fd1de20b4a084c08301da10a474583590b2a3a347858109002205ec3b1870a82f70d6400b857b0b8e0774742817b14fd17f61ac803f187a06947e080ed06b2020c214851f9eea3aa2076c0ed092b15f4238905481db03b424a85070c021d441ac80090a3e3afc754451f81da1254004816f02d202243008359002e1b4c36784b50a3e06841fb87c713d9147e0548fe68a0b010c1068b5e892b18043a889c106b2005c38587090af6077442a859312ba0fda076c75113820d6400b85050af605cc5ef870912ee1c640ee8593092a022c42a83f706ce03b44074495892a05cc04184291d160cba282c35902e61c2a24ace9108e308fc75a43678af622542e3432f83620d6400b87510e121c2c2bd81dd0e3225dc75b82d3007e049408c808902f2022c195c19502821f82169c8a30ea20d641958c3d04860c4c0bd83670362040404480ab034218e4394870d0d163aa42838fc082f70cac3a889c106b2005c041872f0e6a180c5ef8e830c0217f42ff850700320c4c08081b102d2022c044819105a6218c0bd8b1e86570d6400b832b0e6a180c5ef86010bfe0cbc0b78169011602245fa803f015626f2197c359002e3a0c2fe85ff00322f7c28386010c060a3450f827102de05a454c86431f82093c12380ab065e1082195c75106b2005c19589bb0c4a25dc39281730012141c7608ea886570cac28382790ea227041ac8083036212542aa85b90af62f8475487290e5a11c479281011c920b6c54b812e88e31554282803f11ae37b42388b1e8a0b155454b845917322c7a24ac32b0a0e09e43a889c106b2020c24a85050ea20d6400b8083138209e41958507092a2c5435a8b188a0b1d4400b8b150032171a24ac55d0b6616442ca8593007e2a5c22c8b1e865709e43a889c106b2005c3858a550e1a1c242bd885f0e323adc01f88831ce60f0c44e40838ea629c436a808306561ad4332840d8cc201ca195ca710a0a1d4c38180830daa09ee38c8d1681073ac4538840d0a7a1d4c282887901061c2c38183590e5a09ec08c8b1684f71414758853d065629c4041870b06b21d4c38186cd004610343968eab0da2226c833887910fe059c471849511be23cc080818596823542041c185010621e4533418581063ac4195853d04f62b8c0c2427b9d62396449c418594e21034758853d010621e43a9887f1cb2061437b81671e0506165388505081a020c01184a3093a304428f8e4b1cb221e47868fbd0daa1d4c3848bdf027e1b3c49f827b0309020e7588a7110f20cac29e87530a0a0d6479f81790e121c340418d1712ee15ec5dbd055051921e653886d51d620cac29e87530a0a2edc1ac808b1daa05e438589770af619540d28595028221e25dbca710c061d4c1b48bb7118e18942518fc0908315dc4204f0d8ea61414507c6d3141d384601182da976f14143a9870306561b443668023093a125422d88f314b10ade15b89de927f22542bf893e85530aa45e44a719d623c3436a832b0a7a1d4c282815514e23964708827313820d6479f808b1d3e05e43848855118e065439d86cf07ee0e541c98a3103ba2edc2b6857f032e2a3678c8cff006607443c68775151939662828f0f14a938462828e5917be3c341958eb10ea614f40bc870d1c222e1c5684e5981b2128c5388753093a3ac429e8f0d0daa396449c832b1ce23c7657190c694e33c3419587530a0a1c2c8338eab0e060d641ab8f0f14e21b443668023092a237c775c8f31dd53c666578cab0792) (ReplayFast.packedGroup 6 0x365c2c58cad031209cc414878b108a12bc1e38d9f05d20f4c2bb87a50f5b14c42358da70bd62c94255901e8f4b20a43c2808f00de1e2441f87d10aee1e7e29887658ba2144428586e1095617b477c83b687a715dc2e8845d0a621d94288850b0dc212ac049827310521e143c487d1107e17b4308842d011e0f4c03783b68ecb32142e881771ada0a147348789107e055e0ab906c85d332b46cf80070daa045c0948fa3184a381c139815512aa0ba405a880e8b1712bc0b9800712b5025603d8177051202521bbc2231f650d960478a1f012509f67d9800b147506266cb83c9031236b20f5c0bb0c66406a0c4cced0312043c65641899b2e0d946b6818903770dac6ac4189831204b46424189860627c46978075037635b401e8c3f06ee00bc13e905b1f5a344c1038043207a0a443d2879f0eda1d947018065016e02e405d81eb03ce02b405781890b161ee213ec02f1ada27c4697827d1b6a399c37487ad1a8a36d44f8803d000e04ac08c8e0702aa3a6c6d3846b10dd1eb605d86330f5914de29b86fb0a211c063808d8c8d1700043b545eb8aea18c4231854510021fdc3c788490bd620a21b2c28b03b109d63978364845f08bc13a42a981520aa2086c75302190eee07e868a8147028c1dd497580a225d2396c72d17e125de1bb8a6491eb00ec046816b045e23d2186c30d049d0cde1a0833691c31cbc6de426584ca024a38ec71d1d191cfe01d8d5c86d30da45c9473191c22c021b2c73115a50ad65fc82b482631cfc098410d8da20432084c5bb06ca0d542f88977166a04224b5ca0d13bd258607689538ea238a244bcd170daa1d44381866300e5223668484a88d8702ac361487d8916359239ac73515292186018803318991fb667385731b3d0fbe66f8de11941067e3048d29031e06541f785930b3e067c1238f128f2b18241f785930c4e0fcc59b40819fae12c42b1808108b2421c066475787ba3e8a388c57d11191c1603e86d5006a42f42b389548d931d0c0364669806a433227ec75909f9181e1a386068c1f2c6c4f7460796160abc4ee406783c6019c7b2805100aa25522ecc1951bca38522ebc2470b621c4228eca4704fd123e247811715c616b226dc6b517450fb60cd82fd13250e9e523825b166d0d361178ede821f04940918b9702d605840878f211cee1b54117908f11fe0e9c31542d38c0e0b4a087c22f069a1b541f6810f166e3c7c117816102d60224315886309d5134635a867087db2abc087c125045e00ec08783ed007d0fc6117803b021e09341f6ce6312b50fa67b28f0a86f708bc087434d80ee2e3a1a1c7210e521cbc1bd433b82e60b1623a8fab1f7d08be1178369166d08be03381e30246049401f413b8d920b1409d421982be0c1c5a5418b99b615ec32085e683072b6c56e89b115ae2b9c3348ae082ff05fc575834316ad05fe370834d0f2905261a9814882eb1b54044808b0acd01fe26884db157501860a283650daa129c24f84a502fe03a4077896f08fa203c03081751a3a34d422b81830a121d3c485895300fe01443fa8dd880c305fc1b281130a3a129c36a817f01d205141b2896f01de203c7f1842908fa04940898123093e06c41a985a511c61fd401f805303160184395860f1bd60cea030c353028a0b541f480608317127c2528861094e1c7c35886bb067a31ec1438339112d01861a9836505aa1cdc79b8a1d161e0914030417f894e05fc2188429045e0d940a2817f094e10a40c589330146426c253817f085210c4300814503620d4c43e8178831705fc2538431007e3a5c07f84a702fe10c40d884a51c32062c7328f4f0405062e3aa85b30d063b3c712875682ff129424f84a703620fb410c83f102fe062c54c85091c8e0b1e6b28f7283171294253817f03620fb410c818b058e142436e849f07e2060c68381771eed0b1e0a283570a02242c7ae826a831705fc252849f094e05141b281b1031614243a786d31781062e10c849f028a06c41b28af50aba3c043fa84a7094a0fb41f886dd0316033a0bfc1b1094e127c25283ed04320fc40a2836502f2008c7cb8357058e05fc7808af50fea40920bfc87f0362008c24f86d51ee6176471e817f0ab6358c2eb8e19137a29d22ecc0d907dd0b1e7cb82c70bb23e1c13545d9a13e28043958e3d07dd0b1e7cb83651e022bd46c3860914e223cc16343f1828a0d9422b8a9907e2008c22a8e930dba1b64782855d15ea341a1f8c45706ca2fbc28484b1067e0fcc1358af510c6156c87f8e1484d70fbc2ec83f084330fb4252849f094e1c1422b826b04323472135c457004621fc22a83990dba1b646838f04843308641f687050fda066c24f84a508ae2a64253814506ca06c45f7833f11e209ac4bc8e9701562d5466147ed893e129422b814506ca06c436a894711a2274c49b86d90aba15546838177122d1c161f68219028a0d940d8870512660d940a2894718f60ade15b8ada8e0b0fb410c84a5093e0d940d8819b0e0a21fc49a8399006a244c63d86b911e626aa382c3ed02ee066c25284a7028a0d940d881791a6a30944e08183006a142448986d312160a744bc43ed894a127c253814503621b541a9808902f2347404584570ace236c1f68d35030614243698ae90156258435c891287db1b540d883530112022c2b388db093e12940a28179094e347422b83650152)) (q (ReplayFast.packedGroup 6 0x20ba359c0070d65233e003894a8d03001c34048c9800e23fa463c00712012316003895e90c7001c43147b7800e1eda1b6c00706d9230e00388e49183001c47148bf800e237a45dc00711a522e600388d09163001c4674879800e2322322c0070c89217e00388c68ffb001c46247f5800e230a3f8c00711811f0e00387fc8e6f001c45d471d800e22e20f0c00703c1191e0038646819b001c06645ef800e17ba378c00711611a96003885e8b33001c2cc4589800e162229fc0070d49030e00380c2897b001c39b41a1800e068223fc47f12ae3d3425e853f0ea611fc50d86cb0db702a434346cb800e3b82343c843136628942768ccc88ff1094846847f1eca3ee2333c0070ea21b4445c42ff825a15ec80382fe8653001c36a8e2710be28c216bc1a514350ae60cd87c283fb001c478827083ef07dc3608311218d07de35c866503ee08544d7868683ef001c33086650e9e0ae436a81f70e5617e443f893a83ef001c36a82b90e9e199433082d7093e199c6a7873709ae07dc0f990c683ef07dc0fe86cb00d60ca2365c0071bf2093c0948123022e232448c41f7802207dc02681df018a1a1e0078a6885af001c16b8e050da6007439b85f912750ae615c89bc86533fec12742b985720c3c194874f14da1892194c0070daa0ae419487f50d0e16544de871910be2afa15cc879061e1a1c45f830f0d0e1b2c15c89bc8d9726f40038ec50fea1b6c35d86cb061e1a1c36a85b90fe240c437885e712261c7446c85dd05491fc600380d90c8d1b2e003823b152e0b6c46786cb11411b6e3f8830f0d0e1b6c45fcaa113791b6e76282cf0daa1b6c37889bc8db7001c36d80d911b11fc676282cf0fe203642bd800706da345c4de4329865221e676286431c220184049432986520c3c43c836300c20d72194c6bb01b2001c76288bf0652008c46749d3800e06c446449bda18e3cb456849b1842228f401249ab800e2362093c007024e27d235bc6b71da5266e00980210ce923b600988ec93270d4c12d895b051925e6591842892e708c4146495b846207540e98700926f001c4bc49038daa028448189129263001c0d88930926b129c21448ed80422d0a46ecf630e2231ea466ce631e3d1e6e28381b101121e6c74f808b0e4e00aa3bdc235054119d633a877a90db203438dc0070ea230743124109800e08fc2da86d510da190c0ee87510bce042475e4199800e2e441ee87a308521c6c4a3848b0a7606623d1c3dd0f4522b621484b307ed228e00381291181227e0038129022e23040a28e0690df3f0c4664861800e24d210ac215025a295c103821500721b544418a9700da159c024812910c231a42b44861915a29ac14388b514ed085610a822d0426344a10acc85042a318a401c64113a91ee601e8fac8f5b001c0b58fc319ae0a6406185a481ef06541f080f684d73dcc136826a8f4b18047b98c068daf005c2af82710dae28523cfc91305491d9601f80be8e4f01a4097470184b62bc227bc4f70a811ac61aa8e7e829b01a4035814c8b171adc66d44af895e3742259d0ed086111be034806b0055002629884731f460f8c00484a90d6a1ac431280e6801311cc2988757090a3e8c1f1848b08de027c1f2843112963f84259803f024a002442a897289671c9c09180091dae1892237ce7d1cc1119e37a86fb0b610f4e2ca899a864b121460842f58c42187c5d142e9808a16341099014852f02f446e420d95460aec4fe41e9847e2d220f2c375113d071e4308c95005e315a0e2c15f0377129c30e41898c8607142bd86b50f6e19ba0abc53102ee1c0206ec1dd0e1101d642288668017002c01681890aee365c25783c71b3e003c0e88789107e03746da85d100ea055c6b640759b2e12bc0bb8fe51a5e01d4005802d031215dc1e38d9f007632b400781d10f1220fc3c588450f0a1f4406e8db50a621d9422e87ac81bb12bc0c480dd04e60a140ec8d6c81bb365c0c484af078e367c0058015005a00ec6568035002615dc0e887850f1a1e243ce87a90fa21dd441f81bb1a8a02ec0f2847301ba05540e38d2f00ea1e7a0e3c57703a21e343ba8d451fca071c6b68d450176228a0e3c1c71406001c54282970492369c476846f1656304429b84b283cb351418a82cb1d0218ec6978da708de2cac49b81771fc906ee005802d031215dc6cb801503a21e143ce86432042381418a8e811a5e0c946b681bb001600b40c48577002a07443c282df1bfa00d464281c71806344c106804303ce0a3c12485688017365c0c4800f05d236d4257800b0aee003c1e98d2f00ea07a40f2837b195907960e38577001e0f4c049828d1a5e00cc0e887850f3a096418a81e483d334bc03a80070aee071c2e8817302ee32b46b6828d006607a4612802303a235143c286430f3a096481e83151a260bd416e43d38daa001c03d9049216205540b4816f195a22c4019802b03a202d4807400b801606242bb8d97190a00c40e88789107e1e143e882e91b6a0f1c6cf84af0a6211cc047806f0ec9002e0c485771b2e321401881d105d212bc1e48173195a32143c6877507a6055410f878d0eda30fc6f08f09001602dc05c84670e2a200c05780ad0ecd0f4e0aa800485d3365c1e38d9f095e06242c58cad05d232141e987a502aa05dc6b687e11cd11e963d280928f5b06246cb83c71b3e12bc2bb87ac8f4b) (ReplayFast.packedGroup 6 0x20c0aa819b12ba08645358273051619c45fc8e5b139e3c6467f87e1198d086634381050362128c215849d0a76065c0d984a7010608643388bf914b1086605286030d0e041429881b1032a066c43c895d0946127429d819703661b540458353051200ac4c18ed51c820eec168892b2072240a0d9c8b913aa0f9c21586030551065e082853b0a621a1c24e84a70946020c0d88155028e06cc16b8197023222ec43c821912be02d400e802304e60a2c1448671065a10ac4608add1c8208e4764838b09760e5e72d82b4865b19c421286da843313141f08bc2832f041434381b301060864298853b093a128c0cb42d78e562e444ff42198946020c2538671020a14c40d881470d0e06cc29d849d02aa1b54139808b01120a2c1448e530ace396c53288d10de200ac05a8451056a0f8410c8bc2856b3c645708cfe84330f845c884bb0856230425e8add1c8207bc2d6419780460d745e38f971dfe348c4af4105893a129c251808303621b5416b8117025a065c27d81471dca1bc4390871f006a21e43e7802b098e11440828a791ca220cc5a0841314e608620cbc4a3094e020c33884a3094e12743438029032e0b5c0d8811710f20cb418d89570b920f0c229844f05690cb604184a3094e127401482d7025a06c408b803510f20cb422a8453152e158c21b83c317a639445a089bf1fda0862196c4a3094e1a1c014819705ae04b41cb89f120b208541f189bf15aa057c39e869906590f8e543896b1762155c7738ab0872f128c16b8083094e1a1c0148197025a06c408b803510c209cc0aa83b3137e2b540af89f70d32104c5788ca7017a36fa16bc397032e129c16b831b1c7a172401483e3089f2ec42fa43e389460b5c0418687032e129c4ab849d072e114c47482b58e7a101415a439789460b5c0cb84a7063613ec0a38ee50e3e27fc263847f1c850b5e0cb80290d0e127425384a301061b5416b81b31dca0d0438f8c7b13fe01f44da808b1ca60c0c0af8b6716ba2d6c74c86f285af00a463d8197136a129c4b580291762155c04184a3032e268480b868703622b8c72884eb140e0b5c00786d5072e022c257873b02f22d6c14584ed16010e5e5e9817713262e044a48d8085af129c2518a7e832f065c31342a98e66439c22a4197832e1d6484680290d0e127425384a3010629ec16b81a508a60aa471789a505030a0415a42a98eb238bc4b541978eb2129c0d88a7b15be2d9207fce65007d00a604180290a6212740d8819711c613ec29980ff05520fac3ca42a9836212740cb80290a66020c27d8863130a14c478080ff1b0e236c45d88d102ea29d20cbc169005103fe54483970ffa05147374029893a06c407f8029032a0f945444029893a03fc3d1853b0d0e129c25180830362065c0d088e511c605e447f80fd084a0f8c541802912be23cc15489b2832f03fc29d849d010605140a38197072e39bc3fe419781fe14ec041814707c6109425184a7032e19b4251849d036222e4343819f91e61cf20cbc0ff07c610943438193036214ec24e8083028a051c4c2804f025e128c45c84a70aaa39b425e896f061619c453788f30b4e21f456940ff832e1a1c24e81b101fe045c0278fd52026156c2ec81a102f20fac01a819f051621820cbc1b10a821c8c5b2849d1e021a1c25384a30106113c4318053028e22e40cb8d291b0e37947ff88f31365065e251844f00a612740d88863028e22e443f81190a821c847808687094e020c1cb85510aba2a0c0cb88f314c2196457a444f893a0e641ce855b0bb2129c2518083093a0e745418399023206c45b286db034103fe0d885410e3e1a1c24e84a3025e244c75180ff2192113c2ad855d1c2a286c2638e3c8d0f05840b984a301d203bc469847d0106129c5858b650ce21a1a585c6d501d203bc469847d101e04940918113036210ac01f88c911812c066488cfd113a36ea57acb11055e278a578ccb51b9233dc2bb8ae18066412a550c6d508fa0974550486f979221ba56fc03502d21fc256ec7590c492b4e3388cd913652b2e36a806b00d224c2551c6d507ca013c4984aa18ace0682544c863073129fe041867092b7256c5314995932a0aec5194a7b948618a21dec4bd0da20ef2538cea70b431d444de40dd8e1a168406e4a6d95960b52305c60b054902060ca8a7b20d6158c67d4007800e020217ac00705e9251600389448313001c0c442f9800e0be21a1c0070685136e00384da8e0b001c3824191800e06423e3c0070f8d270600389c091e3001c4784983800e260a535c007162d29a60038e7094cb001c789456b800e15aa52bc0071db118e6003863891d7001c4754a3d800e3af22cbc0070b2d124e0038492943b001c56f4a1b800e2a22198c007066128560038b58941b001c5d54a01800e381a39fc0070e7d032e00380ca8e63001c398430d800e0c324fec0071c9127ee0038d5a93ab001c7004497800e125a44dc007113526f60038be292ab001c4aa493d800e24f2470c00711c126be0038dce930b001c6c5496f800e375a4afc0071601252e0038dca928f001c6b9493b800e349a499c007196d1fce00387f29233001c4c243bd800e0ef2480c00718810f6600383d88cdb001c33648ff800e2f02472c007128d0d86003836091c7001c57a48df800e27ea46cc0071745234e003896e91a3001c499482f800e))) (q (q (ReplayFast.packedGroup 6 0x301460481c3816a2b82000c001186d06ce00081b3186d000e28d85170ba20f242ea83b71876305c00189f118120f040e841b3804e0b2c5ff81b30faa1f8c621875f106e001c23686410a32145469b8c3f0af623ac19d8c2d0792175461d8c170a623e8c37a86fb03862ebc1c7c64f07310cee2ed800708da009c1658bff03662e443af8837188634dc61f864106da3f02165c027042a00d40478029059600d410a808f0daa001c23685170a3214545d38bb9175e10a45da84ed0912113461d880f12a90b2e01a8215011e426c28b851506b2020c5da8f450861088e07688ea842b01dc03c88d0839f081c45382148003001c0008c0508ee073a000c223017a41fc40087f90eee1eac1c58c130a3614641658c3f0b0a00041c742cb800e15ec35a90071f063adc5ff8c43183e08d4604857706ed074619d81d0844711740e78c05004e118461d8223183614c405e851b0a320b2c604833b078200cc0e88ae10f0a05543af87d10fee025477d89f50a962ffc022838e878315dc621433b800e009c0ab8c23050a310a165c0070c86146428a857f0ce6127c5bc4223800e009c22e81cf180a118461d8157184602f431d811d10021ec43c782cb062e305c62189f1181200cc2bb8e2c839f10cc1c0833b0782047440087f90f1e1eac28d8519024604940878bff183e3024022822300620e3c2a181ce878300ec00385170a32145460d8de7206641443e08f9700522f721ccc48709790e3648c83c08633118483f42198af6188429f871d0b8d047631d80c11df5002600480068223023c088811d10f106ce28d85190719001e0138c49000e0f9c10c8c431876119422f8c05186e043c60481b30f0a24e41cc41b38ebe06cc1e48c2c8367032401d90cd063206cc2d28c290716304a10cc0071892145c28a8c4318761b9c1e48c2d00fa08643c2881709ea055418c808f0126301401e827308a108666248c43000e30ec1e48c2d00fa1b9c28b8515043213d40aa8319011e024c602844f007a09cc4278c090f1e20a210ccc491886001c61d83c9185a0f9c40d88190f1e2134227810f063205c410c444f98921fdc8658c370ebe009c621800718760f2461683e7180a113c0d98c28889f146c28c8045071e152c43543e78daa001c0138c490a2e14546218c3b17fe1b9c1f383c9185a01f43348d1f217a09cc6148155089e13d4602881710361d7c3c7838b1052304c82c8c08889f145c28a815502c205ac27a86f1102e1f443fb8095219600dc61b43e797fe001c61d8c4908ca42b210cd0f71811025603e807b0431001e6248c43000e05dc61186e9002e009c19d8c050a62146c28b85190a2a003c04a808901160f9c5e58bed17ce13fc2b28bd712aa118c407844d186d0f9e28b85150a0203b451080f1057e2faa04ac5170a2a2bfc2808b02800f009c19d8c050a62312462185750a2e025401a803d17fe302422785110dc211fc3c287890fee20fc2a28c37000e30b42e8800f07cd11fe624821f123d113e19d8c05189200f46048c430a2e11ac2f58c36812b0cec6028c431892145c227846b186e151440087fb0fee1e3c3f1884918da308c04a8c170baa30b477b8273051611464148c08889f009c2988c49188615d428886e10126023c139807d00f630b460b87d30baa1f4441e83e79cf217b21f1d0bd0e0a00a41f084288733049460f438b8a36146434f432d890a0f741cc8a5f111614f443142d18c8a157a10ccc170baa30b20ffcc3f074a2ffa0d9c4850f45065e1f088d08323003c10f81cc820b05bc0b486f1032103fe10a8ef1040e06c407f803502ce1fc207fc215040e06c4442828d01161fc40a28f33186640bc2ee89aa819722d44a5405b828e00a40d8849b163e0e741f587c2805304140d884a3093a14ec0cb81b30d0e129c04180290ce22fe2014c219020a128c24e819701fe10940148847136500a610c80830d0e04140d884a3093a14ec0cb81b301fe1094014805b18c2022c45187cf113e01346ab8eb30e5e41d202dc4a709460c2c3388bf900bd00a610c810501fe10940d884a3093a14ec0cb81b30a6200a434384a70daa022c044826f0ace2f2402d80cb12ba2b2c05f40cb811624cc0b383530196323a02dc0ff094e041436a82190112022c2b385310946020c02d832d1265016e343808901161b54729802901fe129c24e81050a76065c1378bc90ace14c40d8817912ba051439d83f710de016c304897303fd09be71e855b04dd086608280ff084a06c43438219020221e484d8f1c8433041407f8425094e1274014853b032e0864568426f9c7a264444d421981522f247c38e3d1136182c4c840ff8daa0864082842b01fe180c0d884a7093a14ec0cb82d1054a38241c58f6d020224c446d89111daa40bc045826e871710ac30180831daa18e475b81a5028a39b42d684bc85a3041421580ff0a763b5424e81050a7606c4251819703661a1c04188eb17f20b4216bc5530ac6240403942d18946041429d842b01fe086470484830a62065c72584a716823b5411c8d5081ff128c07f810502ce051429881970d0e06c4725849d0a7606cc25380830ce22fe4154c13f169e0d1c5bb40ff8432041429881970d0e06c4725842b0946127429d81b3094e020c46888bb122203fc5418bf9030908660828531032e1a1c0d88e4b0946127429d81b3094e) (ReplayFast.packedGroup 6 0xd6450f86d50116041c0b4816f01da07d412486f100560a3405086f50a0e15442ad855d04e22a641668cb90b96041438386b283ff03b40fa8249020e02841ac828d0dea2ba450f86d5011605a40b786f1005605cc37d85070a0225140cd829d097a28f406a848713a907d6083835902de05a4045828d143e028437a86fb0a0e03b436a846700ce07d412f829905361aa41c58589097a07bc13a41f5840208dc50e830d0135041e050810720ae058e1ac808b051a03b458e808917be09e413986d5010606c4731856712ba05e449881470082013402c8f8707ee33fc21883ff050632345af8c7e820f0d640768bdf04f203c459b40f5821e2572078c0ed06b22f7c13c86d501062ba41518f51054e257407a87ad085a0ffc62d83391b3902861c8835901da03c40508b36819b07d450a40a1819a0e3c05040cd8362041c0ff82cb06b203b44e882930cea050443240a1876e041c0ff82cb0daa020c385906702ca0d040668b8705460a940f8819b01421b7c119842f07fe036c5c140cd8daa0b2c0ff810704ce05940d88e8918b641a42ad85530ac639d40b182d30932170422d82471bd20332169c02308b1058e083870b02c6100c1cc416382c603a4077847d11a5099e0d881070daa0514485835704ce0b4c0bc8ddd0c550f260358860876f041c1658eab1a990b4e369905282cb1d3c20f4107876e3a2c6618165059607fc07689d102ee141c28086d51caa022408b8acb00d225b401580a915d207fc07682cb0daa020c741832f10ba0b4c78386c10952317c08383bb0abe07cc34643b782ee0edc16543c19d9628fa1dbce8708123aa21ccc8f3137107fe0ff835907230e3c66141ff8e1607fc08c895483ff0e441c781ff0596330c59b80ed053228121c8c38f03fe0a34661438f8ea20b2c36a838f1c721c9481341ff859608fc0ff838f8ea203c4757862483ff020c2188399059608c411f823d071e020c1c88c7b03fe0d6469284a906162cdc4ad8f5118bd07fe0ff8ad087330b2c118823f047a0e4463d8cc305960e3c041835903a6349474184a9166e12141dd8674872325ac4da83591d0631f21c7c31105950e3675b868e87170a64462433b967a2b22196c27b13550b2e1658325801e2cca165c35901da03c455742578fe2244a125c1011261089e1f281a083672eec6b8415793da103c2c140d1898e064c751872700d6249204ac7550cca1b54206402780ee01e445d401b842a426a009c74921922554286400992aa3d92003c6d50b26001c068815719d615dc007802703a2320c10f81cd0f1a1dd400980091f6e22347b2845d0e7e05540028caa8013187c31084850026001c0048157001e17440688ceb004e15dc0e88c83043e07343c4883f0f1a1dd430888410dc2164c46c8da5219218446d8906d1ad6025478f90451955004e003800902ae003c31085d101a233ac013857703a2320c10f81cd0f0a1e7430888410dc2187c36a801300de006c010807b1f723edc5948d2d0916096412b84bd062a0a447368d111f0627644588e1682af0f2400440d19dae2154238857d127d0026003859301a233940048207043e2e641eb40d18b4637ec23885c680130024003800f1b2a164c864861f0c421b543088577004e0734420878b0a9a17343e9884501a204fc08e8d9910ce2e6c22e8d93090a223208ec57b10be157a068cfe5012b059c3e34027806200cc1eb81231e3100260038d950dc21b9c17a8d98800f188440983dd00360384245838c8003001c04a857b0002164c35a80270b820024310861f188630ec36a885f0abe0f24616891909161e8a000c001185102560008c29004e03440ab805d0366001c28c8009187e302460f8c3b044e025461b846d090a0c941b784570496304c7af8c1b05c22a6a04acc3f02ae06cc60482270ae60c646028095018e306c165811c812b001c6028477007630fc0ab81b31812089c068805d0a2a31943c287d10fee025408e8e7b1836092c8288029151d0c6605e84611f6503460ab81b3000e1ae40138c3f181200240928c3b180a034461b8319059720043c78c6481a30024003864108da1214192832d08a600740688ef315060e72112c029011d088e05a8fb282af06cc0008bff185230240ab8123025a1f946028c1f0f1e120461f41b3800e40a40d98c2306d6307a0ffc9f10835074610a80168367001c5608bff03a2001c47c803d20b615fc81485170a3206cc22e8c3f1006403476d862f186e02f422188010ed21ec40ff8c0d18163f1460741ff800e23e401e8fad040e010c2c39015182d06ce0d981d1821e30120d9cc3f000e23e401e905b1826305c4018521186e1e643ff907e802f1b5401a801682af009c36a8035012a005e2b389f500522a8c214400380ae007401d816102d624f2000c1d1185a009c0018c43000e000423688eb0d6a15ec00b83c91875005e003846d0c8214c40ab8fa30dea1bec2548017071d000e62181b303fe074461f8c2d0ade000c1c58c13025a307c82c82231811000e3ed87d50f1e1f8c0014223844a085436a8035009a048c0158c05016a3fd46f041d1800206cc0e881ff000e11b431b41d19886009c03e909b04e60004003846d217a088c0aa851b0a3230fc2b781cf03a2304c522838b07221f6c60b8769051207b468082df01a638120e8c6d5006a013409190590056)) (q (ReplayFast.packedGroup 6 0x1742668c0102ee09d41288d3902be3f8c1f7827116a1098e055892304763de4055823b0b7e098c0078a7b0c461d647a88aee84c702ac2df85a302be0534007892915ca1f2456b414d8eb229ea055c0ab0035033e0248932815701ac09480ab019e045c091806904e60a4c1208e5b0c3e18842dd85bf0b6a1b5410a802b016a053432284870abe1edc25e8967123217741668cc102aa0ad2067c23b0486313c30f86210b76230c38080ce829b0eec50040ab829a16fc05584a8829b045c094806b00522802055c129024601a4035861f0c420a4c11d8243048216ec2df85b50daa128c0a6855f05961d047bc8eb30e5202ac75282631c6e252c23c8d7f0132133412883f900ba4124066815f0e8e3e34138cc210166207c4f789e713ba1eec191414d822e04a4091806900d61b542b186450c8e237c16688f1005603540ca814d1c1209c2166c28d042a140a165c12300d201ac13982930482396c31085bb0b7e16d436a855f0b5a2f1416b87b712320a3466082150a06055401580b5056902ae36a8e730e8204a41468469042a02ac3e540cf8daa16d42dd86210c8e157c16a88c3019e008445582630d1202ae1f080aa858712a424386450f6e2fbc25e429f98ea0dda14ec4f3108108be08f811310f22334089811f10f21b5411788f500a218aa14dc429037a142a149c01b053604b414e829308e6090423b8a1f03ea27d214ec29b052611b435a857b042a27d401a86d502da059c06686f120be0eec015429b8d6a15ec0d2866f025219542c885ff0cce22dc0508a971106054c53242938d6a0d9c14d82930daa15ec1a187590daa1ad452b861f0edd0a6e14987590d6a14c453d429389a20a4c2da86d50d6a15ec3a887b714ae190459c8b1e85271b542bd834285070b0c47342758cd242f466b8c0084cf16fc33842578b4219c211bc6b509b20c6c4ab856a833b0afc0ce4219966e096c661420185de0bdc12241ff814207fc1aa809283ff190c0508f6083bb16c4100418b886a378465341078daa179a078c28f05ca17e2050c0a1020e19ac28380cd01e2036486386cd0c52225c10c81070a0e03c406686cd141e028433590c7112e299c36a86f703ba16540c54107819a03c405086d501b2431c366896514e21c6408341f59d423a7c4ae8aca83171e4453b819b0e2e2572000c0011f51060e000877e82e700043b3411580021df2082c0011061036e37e86f70979033608280f101b61cbc06683570142060c1858fcb02ce05c437b86fd1ff606c436a8173031604540968249023222ba0c5c30b0c1a1084124806b191e25120b9c10501b6060c18580cd02ce02840788ffb0362062c306842102e609220c5c0a10c82041407880db030603340b38ffb03621b5408a869b0d9604b414f8248822b0c2c210824900d20454460410581b6060c050858b0daa0284066816703060c4406d818b0b1e1cbc37b810501060ca4254418b8b1e1cbc467858b0316180415c40db83060c4418580cd01421bdc37e885f097a036c5d0810681b706c40668167014203c47fd81830dfa217c37b84bd03ea06841ab83030682020c13c81ff046e092424588c91bd22874054842d07fe31ec06d8af2846f06c41e441ff8362028437e885f0dee12f40fa887906160c4407886930b3a42520fac3110616045408185ad0d2616741244183819a059c0b880a10dee1bf40788ffb03621b540c184bd03ea24cc48887c303fe01ec03e908b0bc2175c2c8811c83ff1bdc37e84bd10be159c01a89fb0b5a093a0fac077122601ac048418381e20362066c0a101e204147fd81b10daa2f7c386818302c207d4066887512221cdc1528a14819b058407780e9036201dc23e862b0bde03320fac125030704143868bdf014203c47fd81b1010605e44ae8e9f028e05140a08acb1d420c440c18b2b163241a41528311163e07d44a14183820a1c3407881830d4a330a0c1c1b1020a257474f8acb09322b8c75081790142050c0a38bdf01e23fec36a80831462003c0ff8011148208dc1e1875107ee060a11bc70d17be1c2404284291eea060a0ffc1430e760cac62941f59c7e2452082c10501421bd437d850701e20364083c53f1379041628380a101e2008c0b486f50df606c4041810506160c4458c8ffb1c0a2a64834810702e701ac08a8860820f003c124882f14262e1c21689d918f62b6a082c105006a3e22082c0f101423fec0788091042a093a078c6d501060554139835901da041c08280f113a2091c127804d12c22c7450f84310c3a0fc401580b502c7339c5708ca681e30414076835902e62f7c0b1827901e202fa0b9c6d5020a0d640458107143e159c0d8895502e605a412b4105820e028436a81051cba3ebc72a4105820e03b44e8835901421b5408286fb011203d42b38acb03e9041608380a10daa041482381f5821e3952082c10701da2744050857f03620d6436a824d00d21cec091811713a61e6c0bc802b06860a1c37a8bfb097a16ac33987070209041e05081070a0e07d480681f503fe074c08380a10df61904321866110be026c1dd847d098107fe0fa87b9014107d60fa80ed03fe284c55741ff820e07d407680a10df6020c71480be83eb0d6414680a1020e1bd437d84cd060603b4328808303fe07d411b809b04f212f45118a250cf21a7475d885a846f24ec55f41f583fe) (ReplayFast.packedGroup 6 0x16ec10386111956312c65780311e32390c2e6856310821b8437384a11961016e02d8caf0156016c6258031001232ac2df8a430b7616d410386d50c220f2c653862100de157c08e88df1c72393a037c5cd10821b8437384db1961016e2388013845e09da004c01300b611d40828473196232bc2358ca90c6211740558c4b0062081c2388e5b0102003c0e6878b108a219c64f87851bfa14c430884290c3e18842dd85b50daa00240ec828902ee328c64d8b871eca174c174884119321b84102850d0e92243425e4013801e041401980810a621844103847100b6117423584730852187c72d85bb0b6a1b540098db71b5602f40378d99001217441fb884101ee1b84452406f80b611ac23980131b5602f41bc8db7040e11740408531020a18442df80ab08e211d40198e5b039a1e143fb8157085206dc30f86210b7616d436a875707c2363c022875d00de12d425e814d09560ee40b78440802702042988611040e16fc055847100b6117423a846b08e6041421480331cb607343c687750f0a1fdc072817b07c236a40ab861f0c4216ec2da86d500fa12d425e814d0772004c2af8d550c8e0a7a0bdc05b08d636a423980810a62041410384711cb607343c4883f0c2210a430f85bb0b6a1b546c985d1108241b43708d69001205dc1fb819512c505be317855e829b01f410383c30b9a158c42086e10a1a25540b7848e802712dc45d4009810214c421483e50b6a187c31085bb0daa004c00440e58c621fac2a480e5095640aa082c0810c3e1884238805b015616fc0828475192611ac6748c55005e11cc67883ad07f21174266807d079a12d43f384bd1022126414b8c55005e0eb42558f1104de40041008cce820b003c04085310c3e1884238805b08e6396c235847508ba02ac2dd85b50daa18446498ce919e233bc6728631017a1744082847b087e1fec41f85ed20da1b8466e81d9051205dc3448c44820b324c05e863106f231540178ce50a6210a40048ce307ee244c11c8cbb037216340be8781076a1ffc2a240098a6200242144013891612f438d8012801343241f280091f6d0206238810519de339c598805b0b6a020486485bf14f61d643a8814c820b016c23a80ab020a00c458641058b6a020486485bf14f61d643a8800f08e2016c2398e5b08d611d422e80ab040e07343c2878d0fee1db40ab817b1b4636dc6588dab016202f4020847b087a12ac1e381051b3101067db804100c905ee2df80ab00b6117423a846b08e6003c53d8759040e11c472d81570b6a0204864875102f6329c6548caf0c6202c400781cd0f0a1fdc1e38ca5034611ec7db80410ed5068e21d84ab020905ee0078207039a1e343ba878b0ee6366c058868a82af312c64088591911053608284ff1eca055a082c07d0a1a0efc1f58954819b368c6c783a3191102062df8a7b0eb21d44521892300b611cc235847508ba11c405585bb0b6a081c36a85a3019a04142118be91ee60fd4040818f12260c2c3fa8303029a05ec2078f8c82f72f540078e5b0c22071c6d18da11a5607342e9878510821e743fb86e904fe05dc7d5850d13020d7c25582d9062a18bc12a8259052200342208d18829b09ac7c3828909fe09fc0af8cbf201619f43d3410588e202ac0668bd50b7e29ec3ac8751001e016c2398e5b08ea081c7f181c7039a1e146fe8105051e053411c8d0d1ffa36120a6cf751aa60dac13f817712260532082c00f08e202ac0668bd5040e016c2398e5b08ea16fc53d87591fc6071c0e68789107e1e146d08da308d628bc0db87510e7216ec2da861102f63e0c0de8d2b0ba62104836827f1cca068c0d886e30ba63f8c266879d001e3e340af835f0a52194c18a8873103e20b412a86970bee04120dec5bf0b763e0c53d87590ea23dd402d8475015616d441c8e651d4606c4615417b801e11c405580cd17aa081c02d84731cb611d42df8a7b0eb23f8c0e381cd0f1220fc6d08da30ea211ac01f812b023205ec4e082891ace1ba4307417b9b42003c3088d2b0ba641b413f81770a1a37cc7b284b7118103362df8a7b0eb2003c238805b08e6396c055820712d63dcc7f180cd0b7e29ec3ac8fe312d616ec7c181ef1ca2354a0a6cea31dd220e461540cd98fe339c5828b5e80b7016c29885bf0299016e23880ab0b7616fc2da820700b610a40bd842912463f8c25486d50c2214442848e61119e0ae42258c6718fe339c2af8177001e00c42e68d671b42368c374884080b709c42df84a90b7616d436a860100b6188416184bd07b2122c14d81bd019a1422138c5bb0b6a1b543a487250a11016e30084a912463dd470584c30ea21444284805b090a12c45f442638ede12a2120c73112be22fc48b8487097d055e24c8fb682930d2c7bb817e815704a4034806b01560a4c2dd821502ae18a43ac814882af1b5430086030d85052613180ab137601ac03486d5042a00ac05a823b12463de408b812304e63dd41498243048216ec2df85b51cb63eac0aa81491596026413884a902ae393c13a8cb315c233d213ac2750a121134623415782ae0ad44e5897b0e950ad67288833083a37fa138c2431f5616ec2da8f750292090472d86290e7226ec05a823b12463de402e85bf040e12644598fd504e207d41a082891c820ad44348f8d1c76394420e8832856b16fc4348f8d14f202cc419427182aa)))) (q (q (q (ReplayFast.packedGroup 6 0x241c482849f16c62dec33f8bfd1e520e2400085cf0bf6153a0b5cb8d06922d4a0aec71d0275056610a808e80ff1b546bf8c351ec9009e013808e80af01fc02b8ab68017002c6e6415796d22aec2768aac829b388c552413b8b8e001c2e041338f42370a088cd7b0dce35e2085cf01048904264a1824e820b23c454e40fb95ca21cc57540f78b26038a072c8ed1489038e41d80070ca9037e24c8db281a3117406888f2810b065404240d587a6007416d40598b3e016446240d19f72121400e895f0d7612a2067cdc50dd2371a05ec6f50df612f205dc0070c4d02e64388921134d02de10e8fa08157001c124406f9dba15ec3a8887a80b70d840b2405789ce2ad2001c7550006001c1a840539eca012c067400389961afc001893480431afc71840138852220c01489f48007000c30f8b9d0b721e4c3aa86d513561aac3a4801317620fdc0ca818f14ca26bc01f40038eaa00841bd800300a605ac0b088c70e5603ec01f8f011ec612341134053972e0082001c6d50d06016c0018f64804312940298021003a3eac00b8bd90c961d5400e805b097a1b5400a873b0f26028431290c90b721afc7dc8749007e0354198874480a7014c3aa86d517b2016c25e81d100ae001c2d985b91d1e1afc7db90c9007e124c17c874480af1d540298bd90c49014e3aa805700a6013c0378f6481030164027810a80df24cc4aa84a703623a5c03086b9093e0664259870b12be23cc154405b8e521a142cb404180920fda017c74118ed004e25e8749128d00361fc8413081e29ec3ac89e8801300ec0884007801e004c00484710156081c0038cef1b5e321c0068e5b1b6e331c23287850f1a1e2c3ce8775108a3ecc13e8005016e02e405880af015a0554279815902e6060c049865f1ade1f9c3de8289079e04ec7408d30801b001c2388cef0b7e290c0078013040e003412b40238142024a006c45d08da249c05e8da8800f16fc5218023001a11b42da8023002616fc521800d08ba11c40558007016a31d47028201031100362df8256800f00340098207000e15dc0078cc70f1a1dd43c287f70066008c06880090b760a5406f8155012604246a08d4309ba1faa006c013040e001c0078033004616fc2dd85b50daa18442a6862f10821fbc2af40078046034411c85bf1486003c00980d7001211c405585bb0b6a081c36a8ceb18aa33fc65d83cb005e339c3108007023a217c67185cd0bbe331417485130f3200343ba87ff00de3ae402d80df0a8e13cc020406f8daa319c23680a11f56090202dcceb01ae33a475c87eb09ba037a011c0d1047216fc521800f0026002423880ab0b7616d472d802319d6253c62a8cff19e232ec1e5802f0dce339c310800719c601042b186451c7a33a4255829680831b54308855f1d4a173466285ed1c360ba2011c4711cb61b540048e3901a208e42df8a43001e004c06b80ab0b7616d41038611198e1e2c422805b008223cc0378db1004618846ce80b11fda27ba011c45d0daa090432280230abe1d047f6860e80df00cc2dd85b5040e1b5430883cb08ca13b46d188410c42173416840418026081c2388e5b001e331c3c4883f0f1621143c6876d0f0a37f401981b701a208e400480ab0c22016c07185e300de02046888db11ad601041748ffd03da0794696828f05be18cc1448d4300462672020c0090b7e081c83b8773000e36946ce848501620102040c5e308e2396c11c800f002600242df820707961b9c04084f31b4634547078007001a02f405d8d8f0a2636ac6a3890f1a65038e009820708e2396c0078cc70f16211401980d1047216fc52180090b7616d436a8611108215342e685d10ba6197c6d88d991a660f2c03e8a451c7a2c4c1448da30dae1d24680862114d9034636a800901c638e4009847101ca0344675894f19e21b9c5bb40d181c616fc521800f0026035c004803301a203dc2768fed1b6103de00488f30daa38e42dd85b5040e184442085cd0abe19143108759171227bc20b8d0a81a3004c30882070156002400780e308e2396c663878b108a016c3c6877501ca1b5471c80d70b7616d407b904104fa001405e80b102aa36946cd8a5b13e614f43a480d080b700cc02d40e588e2038c72d80ab007e16fc521800f0026035c00485bb0b6a081c308845d08f203940198cc70f16211407b805b9912016c64140f7998e1e2441f878b108a1e343ba803320820a5413e8005016e04cc05780ad02e61de407b85e309e601bc0ae40f7908215342e6865f100a351a072c00901ae11e422e84711cb602ac2dd85bf0b6a33ac62a8cff19e20f2c01786e719ce07ac3108ccf11be201448c848705ee16b2071c0ab007e16fc521800f0026035c00484710b7616d410386d50c22039437087510e4a028471f80db023a3d9413281ff1fca17340168343108211742368ce9199e31d43cf8a3701c60b7c68d40e58b7e0024238826708ba03942bb8ceb07960bd467340e58b7e0bd42dd85bf18ce004c0048471040e03941e58ceb20ba3692072c00908e236746738013040e003c663878d0eea00cc2dd85bf18ce290c2da86d50c220f2c0728d9b0c4223ac08e845d000a173414e40e58026081c18c405b8dce21ac2a688408027004c007805a802711c40098c9280b711c4009805a81031b9c3768d7080df2104836876280b7016c26f80090156) (ReplayFast.packedGroup 6 0x34601a80d100da02fc4e2874281a310c430e807b040e0dec4fa815513e21b5423780b50d6a339c65380a59cae3782042c43312f901be0aa8de0801b31ec10a8035001a024202cc19d1331012e4e48b27055e27e2006cc7b001a0164096804a80b331ec024804d13e20a843138069017d003663d8035042a023c0aa837b039e1b543e7802b025a00a405a8ad5001a0164145836b0741003630e84cb001901663f6818a809731ec01a8215011e01240258955009a073c12388d1005223f40a68ec280270164003831300de03cc042828d143e069426f8029036a04045d2857b002625d424e8911014a3dd419a83c51f56054c25185311c9a291c09f40a5800e0c4c03780f3010a06940808ba50af6004c17980290eb212f40d38f65165d004e080802909be1d641468a1f0d220c04394872f1246343c0098f1f1f56128c298895f21ae23cc5168c26810b01bc00c86d5000e15f41c6406f800e0c4c24a82ef000e069400c80f3143e0a3402c875909be00a4042806f0c521dbc71784a3093a33e472186150a1d02163ac861f097a3eac115405980b2001c2b44059800e224400ac125002a10a402c80f3002a0a3412d8a1f0d7e0064310815d0c06037c18180071ea202a47d58f65117625a40a988d5010a12fc25c80a480b303cc00a8603041e1afc36a8007011610a47a880a9186224c200ac15d0c06037c0798303000e38bc5be8015058e3d440d080a9170e0974242812502561264068808b00b1034628880a581a211e45238b7105662bda00ac52b014a037c35f8603041e03cc7178b7d0b2a07a41468299002a001c09683030daa0c4c7b68aa70a3a2dfa00ac12d06061b5400a801d117624c40a58a4704fe1352052ce09014a065407988ed0c060a8c7178b7d1eea057406f82730daa29147f181c702aa2a9c4f880e9016a03ba0e3cc2b09921004645415d838e037e0798c3d000e0694037842900321d44050815d0be231743ec8891051a037c7dd415d81e630f400387510af622440ae828c80df1b54037851e82bb00640ae8f830da63d447dd41c7800e1ada0e2c617001e2b9a017cee704ba00ba0dec2e70c3237020bec9f302f906e67bf8c7282e3359c48d8d6e82af05c40508156835703a40d8817882af05c40d5802902ad06ae0d584e7151e00a40b841ab82e200a40b88057135a2aec20b81ab157a2aec4d686d501d20f541a082af1502180c81b83250606422c04582891ca62a5c54e41ab857e26b20b8c1ab02e228a451984f3156506ae0b884a3141105c60d58171151d06ae51584ef09462a2a0b8c4cd0a4a28d457e84a50da205c43a88e270cd60574714417189d228e42928afd094a1724218861a82c70c0c06dc0e91ca902ce35a80e318d616442c780da813302640594161923a3e1a088c1111af903be72d816281d303a408781b902e20a32074c1b901d203bc0d881ab02c22a820d5c1ab0ad106e60d58324835b0d1c5a941ab81d20d3408785a504ed05fe01e809100ee1b54049887f0e761e84050800f035a433400181ab1a2e06e445d8d5102ee3ddc0bf8d488373092c4944115822a20aa0d6c6270357001c0ed4011802207e20d1c3a51a6d068600387a4816f003c05b4191806206420ccc72311c1064e0078386831b2bec656418988c60a5a0c1c4e71c3905f63248a4914b905ee1ae80a106b505be003824e82d70a9c17881a0826f1ca456289fd05f9044e8648932820b2e1c7d140f3800e0c92075c6d501e6184c07581048207001c27e404f8af604ea020c04f008103f601f8cbc81f3164c09d40558b2a01545058061800e330a02ac0610c5a165450582350326063411d8101142a066c0e080f90b7a19642b180fd0d02015407ec5951416001c07c8695038a08ec3168235032606340808a15094e18342178d5280ab1654505800701f21a540e2823b038218b411a8193031a040450a80fd00aa066c78d82a5154e0a2452380e71acd03e631685951416040407e8113000e040c07c81e30b46255c710815f0e7a19f425187470d42216c42988270f660bac5a28b3f1f22276a030c59501c500662ad855302750006000849f16f500065738001171a028452889eb035601845a3816f03c600647c7816b0f6a1ecc3068b870f7a1f14278825116a6314409b870f06e100660f9847b00c22d1c57386d502f602a45c3825f060e057c0008b8d0e9e00641b48f0103aa16f45e4824f12b241ac468417b80c22d1c4f5817b16d505be4f58f5116d605bc0bdc30702be129c5c28bfd16c505be7a8816b93d62dac23d8b631aca101c1c1842b1abd018657382070daa07bc38981011a9a01847938ee716463acc3a08b7b0e521cbc12d8b6b078239cc71b88b113fa075484780b5193a437c17f8b63165a0e0c4938cd480c32c8c0b5802907fe01820b5cb2316d63b9c12d8b530e262dec12881ef0e821b545288c511d6639cc16081d5211e0c7486f805d0f7e168c5b187dd1aee3bb2000c001094e2e12000c6e11e5a2d1c4f5800114a2127c5b18b7b19862ff40b5825b170e2daa000c5250c3a0002030c30313d600a45c281ad01422e3459b800102be0c1c5a381ef1dce3acc128825b05820eac18f8b5280030a3c0508b8d00522e143a689eb035a01847968b53168e1b1c1a384e70a5a3b34411881f104217a4405884b0dde12945b9865713d6)) (q (ReplayFast.packedGroup 6 0xcc0038015166d00ce0998015851e00540198da1006e08fc11e82311b3e003430d8c7f1a1a15bc10d4037806600dc0968c7e806f00dc6cf862702a500de4488014806704dc00a8d53051605aa00acd85001e339c00a82070066367c006889d18fe00dc0918ca6806f367c007861b113100ce00a820719ce0a3c6c2800f020a00cc6a982390486343463f80431ddd00ce6738015020a001c27582071ee6361409b800f060600cc63f8245008a2d7c09d878501661e7402380370076022c48980650512016c1d38d6680cb0a3c0078d2b054a21445668d90806f31fc6738031040e011409d878d0eda019405780ad0166368c3c287a9020a003c5af8303048a06dc1ba86d50ace00ac01b81c7016a035c08f892f019207240618d3f1b3606f414c863b05c62aa46958253027a0c5c4168173070a1de40ad8a4a808f0a3c09b800f04ba01f40664037801e368c6738ca710b2366c63f8031040e04ec3c6876d00ca02bc05687850f520c0c08280070daa159c015812f016a034c0da81c91f66378469f8acf026a119483182e3022a14a2019cce7020a081c14786d5026e003c01a823b1a1a23b42c680470ace0e7c01b80330236329a00ac189006a005430186c8802b339c0c480151aa60874548807b0c35062667380151aa608746c28c7f008a36842bb8161122628ec0c482bf1521062609b8ee9051205ae1b58d6682c303a45cb415d824a329a00ac12d18fe36846c28ce70aee06443c387610346367c147821f0f0a37f47fe8d0d0606325c717875914aa00520a9c61b045a2a4209bc061026d04ee0c881058aee3682030c061064902de0f88e8e806f3d4414786d519ce34341038d53048a33846c28ffd0f2e37f43d78785016e329c01d8105006e34fc4478d9a826f36846cf86270389047621584f6820b031c49788f118d103b62ef837c81c715dc5e840b38166038c07684a31d5903b635a80ec81c71ad4071843101db004c07640e3820a038c2c785610d6a00642ae856b0b2a03dc2bd811d0c3a3b0c0498fab01ca3d445d4803d051a0584687846d0b9504760ae80ec820b038c35a80a118d503b6071859503ad03961ff8e431d85037e38686a4810f165409d806781da019c11c808707d1035621680e4810f035404380670472037c5378b8705e608e43a881db0c0638bc25e83610c6a10a4092849d09ae23cc10640d58512037a043c067047230e2033c0df0aa6021c06a8007020a07bc1448b871c8635440338bd2820b0354078c007166d035655781db0ea2021c02a80df03121554076828901aa187c40a80f11c4e3aac09b82fd139638dc23c820c81e33d940828f0a81ab3a2c49180d51e15021e043805b01e204742dc89a0823b37c4078c5bd1ca207bc4b5408782a6021c0f780070aaa20740788eab1e49021e06f8289023a000c7b38086823b172408e8df082a7054c003811d0b720c120a9c0df051216540768f6508562e1c10240678dfe1be4033842b170e28da06fc70b01be054c003881c82a715f40c480df0472154c1468fbb03de16f4076805b169a39446a440df8382062407680df0e160cbc2aa859500ce3eac10182db1e49037e2be870b051a03b42a981891f760a6450f859500ce080c7d581530a72037c21841539d0605ac0a986d1021a3aa421841c19d0626ec55741898afa298c4b586b10be210c402d40f181e20d5440e870a81e338dc818881d11e611e44d940878aaa1d3c2de8f0b1d1a0bec00e85a905b5016e0ed805b01e23d8c1f9841b04be021c07682890e163f5c190896d011e12ac086802d0c3a329c6cd81891b45016e02d80f183b62cda02dc1db03c608ec11c8f7300b609fc6bb836b1aa5016e0f1823b047203b402d899b011e00ec144879e80b7078c10381db0e2208ec5ea8e5b04e608e402d81cb0f0a1e7400c8f73051e2a4c7218d77019b34ac4288d9080b7078c0ed8711047603345ea8239040e070413986e10d2a16dc2de86ab00b603c4317865c83c72abc0edc007023a3a2c2b441d997e631fa0ebc293007d073e36a87190a7d047608e80a10c3e001c7b287cf007e073c7f282a30ad1073e0e78012823b0284049859501c617c400380a10c3e1d447b28fab04063c2c458811d1c2e075c7f287d90e1636cc7d141d7854a2e1c1f68fa31d55047605081cf000e3d94785801305122e1c214811d0946278c15d8a8a839f187c36a832c823b001c25180830ea6127425381a5023a1dbc27c845306ce3d9416287cf1f6e0a0208ec61f093a14c425380190daa128c04187531f562e5c4af88f3112a04720e3c0e91d2d070e01a805300d9069e0458930833b07cc7a8418b9bc625020acccd90422270c23288cb0422075c4e1414b8e9e16dc74a404f823a1abc0274133801a25aa085c0a9117503ce0ca8b7481df001c03d40e587fe3b0a068c491021501ee03d80a5806a0854112407b806a187421880a50ada15f4072823b026603441bd82070daa01ec4fa815519ce329c23780b51bc10396218861d001e02942be85530ada00d469d8325017e3dcc1bd8e43194e3b0c6738cd102aa30040d8816903862a82052c92b0862187401a8133014a3bc4068c15918023b0c0728b36814b00d4218861d02661b5403d89f1051227d40aa80d1003217241bd813b0d46081c2c980ef08de339c65380b5046e0292077c5fd1d85) (ReplayFast.packedGroup 6 0x164527822080b30534564404b824e024c1458f65060602cc35c804b06aa19c4635846d0932128c7cb8401073a08845e78ab880971ae47f2804b0ce22c6402e812b00b22e1c05f405980ba390c08e80d480973eac810804b06be02cc02e8887094612644eb842d001a2682025cfe5170e02341af40498092012c07484790892111422380a1028e01640bd8af90dba0b1c1368b2106160c9202cc6d5154e029c45d404b809201cc7f2808700961b641858e328097021c05d80491fca2e1c1a0835f0da20434381873900b2288c0c3804a811b017405f4087824e024c1458fe5170e3d940438f0b09460044104814c810f3f945c38627017d01ce0048478809302cc35c846d20523e5c0248f651f563f948108b870a6a01e44fa807306be1b5436886fd1fe619ac0ee83b90d1d01ce36a8f9704920d7c36886fd1fe619ac33185b11b05012623680b30d72028445e8c6b008600341f58112808b1d5403940398036012401c881d1de2019414380450093012403bc12d002d00e600d8215009204b40918039051607d4047406d842a0232024c03900da012482c8aaf1c1215a2034cb9900d607d41b2405d80ba076c021405d8c4e254c02e88071f45017602e870b17be02cc13c405d80d2001c02e8a4304f101a636a808701423eac7b2809300d201dc7138eab04f61cb4530407781423d940498069010e07fc059805d00ed021e0e180a11eca024c01f80698ea2021c37b806903b9021e36a8e271a2e09ec0434077901a2982034c0b31da9017600180950a5e29f2020c0071c51008e4f8828b02fe008c74e8dc280470a2c011803d2166024403b88d0804706fc01e828b02fe043c01183631ca603640078ae721162b0a011c28b004500ae1f18024802f017436a8007101a02ec05284b30e36015c68b801700d601a4002850d029e028c01581971421005e0e880ba800b025c0038627012e006c0448017000a010204bc8a7014a015c7a8856880bb01ac05d811702522804020c117000e029402b8acb00820f846a84005814a015c3008b9d13ea001c714873904f2203405683f906f600d403a86d500ba133428183e30ace11bc5658bc912ee030422e849908e613fc2b881551f1a183c0af80990a4e22044e389e513ce208c40f867b035e04c440588110bee17cc04b8439105a1dc40028c9d06d6327a060cb1f12f612a2056c0350c0202ec6dc4075814a015c30080c1000e000c01a8db880af3f8c029c4290021010606080a50daa00d41bd801b0086014c02b80bb085212cc0e88d17179201044db81f50516030c25480ad131d015e01a8d3b00da01d402488ac80a7010c01a80c71a7601b445380750092014c21484b31146051c07980df01da03fc02b836b1ad5031e05d842907c2045c56540c3896610a45ce8035163a117436a80410f9e00ac1038f19044633fa060c0a51c6102de0088e5f1fc5005600a811080eb00d469d800c803b38ac00e878b0a9a01d2057c0071e4e3b52056c4990dc901f6003824c80df27bc4f484d313cd0196006804280c7416446e40438766010c449404f8a223582023c8ed011d00be0e981d503de00ba021c2b712d6001c0318627020625e44b5800700c6040c5b0896b0c06001c36a886d00c6345c31383f91ca2010c5638c2f206d010e7288b81206d00de78d825b032a066c20d8f1680632554049401d850a1ba407140158dd6033a008c037026e005420d825d1aca010c01980f7090a366c0088bb31ea20e4c16f801d19ce15f43888f5901f100766d1801500862e6463f800f0062087c2bc81cd0f0a1ea400e804710b2329a023c03b125d00766d186311a7e03041644011802a00dc6b284851b3604dc20d825b04ba010c5cc8c7f0066164c0078f630a560e6c68685c5114229bc00e8011042636842be82dd1aa6339c69f82e10505010e01b828f002a00cc2c98137040e001c0238c7f009e354c11f80b30472339c6d18e571a1a3d440c880430f0a37f43fb81e705be019423d839b0836007412d86bf090a255c6cd82dd1a7e3ed4231815c80cb00dc019804f1aa608e400a8f5101c1013e00a80330606019411a80d1006e04dc0378b8704ba097c1f9860d002a00cc0238c7f0606019411a8ce7020a06443c287f70b261b5423d804f1b4602b473d80b500fa031c0648d3f1b3618cc22184ab12d901f61818065006e04dc0378b87002a00cc11a8ce70b261b54306825f009e368c007807c815b005401985930daa00dc037860d026e2e1c12f804f1b460c0c032823519ce003c01d807d994e21641b78d9a80df00540198037060602dc032c137002a00cc01b8047048a0a1c20d40479d8e338201bc033002a00dc18180f117322f6c3b24037806603c46a9803719ce00cc0598e57002a2e6463f81910f1a1db45ed8d0d008629342d18381001e141438a83a90d7e1f7c0af8825132e29bc05c84df093a038201bc033002a00dc42a8d52806f00540198ed70afa0c0c01b8bdb01f900de07880338c4e2cdc6cf8015026e368430d856f006600dc023828704b60a246738d6700ca2c2405a82070242329c0378c5080cb04dc02382891ace0a1c59b825b1b3e005430d80370daa09240f981f1053243240d38c50808f0054022c41b166d00de00a8b99152208b463f40339aa604dc00a8b3706d6359c144841a802b00cc00a85688067))) (q (q (ReplayFast.packedGroup 6 0xa40548431006502a6014861c81330c44025408180c200a430e8061103a0042030c04d02ee0184001806100520aac02b4061823201840148057009a25541f2806d8026189a030c02900ae01340308313000e010c02e8169025a332c45d89b10152183a030c30b020200a402b804d12aa02a42b4404d8052002c0d5805d0282051c03680af061e004c00d808b019233cc0218061009a2f6c4348bce80c3018400581ab01d2257403680af036200a4187801300ba006c0458057028233cc04c8601019209cc74f80ab07ee0e5404084a9016e07f40638555176d031e05b8e9f12ba05540658e45177e01643dc856d151902de2b185af177d02ae030800b035603a44ae806d015e00a418780130036022c02b814119e602640a183dd015502663008141143202645de8bdb173e3792057c0af0d7e1d540018029016d02be0368312815704b4066406d801606ac0a3814100ba0184014801b011602ec259867510d235ac303860e80c303a40d881450063002c0bc401b801e0c9406c806106060c446618103000e09e4036801b012606ac0a381451111006e0308119003601b403083251986001c3138d1701b209e4188810306160c0c1fc8325001e05fc01880ab04d2052407d406d80160186030832500d703643258cc280c3330c192806100da330c007832500d602bc494806114260d2c1b18d4880d701841928ad100d601b6002817f049d01ae1928061018e093c035806c818f05fc56840b9857e27ba05ace51168237d478a818c816306cc6b540a7848e00e4126404b80962aba052ca85152a28ac60c8a8e8097000c3aa80111c5e382c021804b055a0aec1fd89cc809700440258042812b001c63880b1130e087c6694027950a2a3c54a84e31515008e78081a100ad00865ef80c68017002c0148341060602941fc805700420c941448b87206e02e2010c0570016059c08580a507f20d041818021206e064a010c30b0016009c01080a50046015c007817701d2022c04480731266029c1f08095016a04b40508155015608146358396814b009c3138011000e0c94144804300ae103c5c380b8806f138c4ee4027955e002c01380a1006e00a43ad40378d7a009e188800b19860a240bb816d004e08e401b8541166e2e1c3a080e4804f330c1448027014a002c661817702da150400580a1051205dc59b85af170e039201bc4310052002a013c00b19860224144816702ee2cdc5c38405085621747618e4311de29142ad891903de121c013400b801601747f28036814b034c215405f882610444f5400b80be3f9400580a500e200da052c007006f2cdc5c3840508560042013c7f31322390a005c037004e00d402f800901260a2c7f28fab06be002c4c080a504921b64200821701ad029636c80b3000e08e4052845b08f2067a052c5551ba62cda005c35f004e00d402f809305163f947d58f650016143406880ab014a0922068c327180623ec2b1818b170e1b12052c30b05b21afc4ab400b86be0c9c013803500be0024049828b1fca3eac7b2800b014a09240598ad9059e193406884791dd5029660182ed03162e1c068400b86be0c9c7d5872d006e009c01a805f040e0024049828b04e63f9430880070156085c8308c0311f6158c29a84791c3e1004675800b1e322f3c0524037804e00d402f809305163f947d58f6506160c4424e835f172a03540038d17101a290c05580db15da0b6401b818a81b7001c36c833f08020654774810901af2f3c02140d59f563f9402f849d172a0d7c18580d101a72e1c59b40d187fe10b40728ec30ac6392c16c86d8817f010c4ec90c0814b22646c440718996040a02fc05f00ce29bc049828b00ce01c4052804980ce187c001862100923f94298831306be28344c040a5824e1afc008804300322f54025821f041207640d08e4280e3019c0248f651d1e3edc53784df00ba2e52033c0431fca019c20d8071009601241a08011099a14c441a80b880cf01240218fe500ce0032038c0930516049c50140679f462e1c2b4405f80ba2aba025c14d13520fec20984df13450126004804b0092019c35f86bd09963eac1af906714fa1b4424b88bf11e6017a033c0490096049c049828b1fca3eac1a080670b020d7c189805d14060c0c0388753067501c68338703014a22c40fd80be80cf012402580931f560d7c189805d1d56170c3c1806712a101260258009024e024c1458fe51f563d941aa80490256046443c80d10626034c06a807111e6035c77f86d903321cc447d8a6f008618841048e230021035e0d2845880e306e41818071175a0bb478586d9170e25b41fe84291d8503567d58fe5012609cc14581270012012c1aa804901a2034c181849d178e006422a8e3d11e605f478c8cff1b62265442c8b7702722dba069c0d3093a2f1c22a88f302fa088454540d3837208841058db081a304ac08c8879094e127c35f86ad0d7a132c5e380e70c3a251c76140458daa0112017c6d5005d033e36a8162819b1b5468140c98daa2a9a063c6d501b9030e36a80da81831b540b240ad8daa394a052c6d51259028e36a8d7e81331b545d440958daa203a048c6d507b1023636a864e810f1b542cc40738daa159a02cc6d50abd01260498009009611e41aa812705163eac1a08303093212942518059034a116c02b804902a22be41f088ba80b3) (ReplayFast.packedGroup 6 0x10e0b080650ea6127425384a3021a010c0c280650ea61274253826e80871c0c26b88f28023010c0018010809b06d408b804990f227d2023c0b9003d000e001805e808b000c05a404180062dca01fc003152100f600181ac8077000c5734039800637d2000c003000100d600182188063000c04d402d80061872015c00318a1009e0018a50804b000c5a3402380062d4a010c00313d5007e0018b8c8033000c215400980120a3200acd0500130024143801d170e128c02b4009850e00f40878009002a02247d6800301422aac7b78641003210dc00e8b87004625fa00cc3110ce1005600180090afe0a1c01e828b011e3eac00a8019008a007c339863d0c7e008405e8081170e31a40f78023846608d405f402180061c2433b8b36803f1ee40044019955609845234015807a3f1c004857f050e0a2c0b8813f0a62000c288850b0a6e1bd42168fab1eca028c0208c110c82023404840098012004e0018aae8013006401e80090462011c00e4009800600e4009810f1d46244c59b801900120a1c14582a1054a08d4391872b13160cf45238d6d003e285c00a401f9afa3fbc6a5401380060064143828b021e012c02280130a1e0c4401c80432022244c40e849f166e291c1508f0104fd006601e80890032012c03983110072071a00cc10f00720064054401d80062cda004c003050e034c0044015802a000c145870b050e00f408780b1066e022407a8b371bde13041b583731aa10056001873c8027000c009828b0e160a1c08780430072005419b80b10622127c48989b30ef6384a00ac00300860a2c385828701ea007442180e7002900760018b87054210ac0314013800606ea004c0030809001e001807a800b0d640224003800a025c003800b003a002400380030025007600e800700121afc036401d8016001a00bc147035500260108007000a189c001831302560464092801f0c22019c500802d007a00243ac8531084a127476a8333008625c42ac802502b200741084009800e008400280670c4e000c092801f00ba010c01184990012005a011c1b90a2212a45e78d6b090a23cc04e402180c2001a00fc05d099619c40038005199612640268627008600240248017804a35942b440098e6a0aec8054007800e000c25380110eaa00843144007800a15a400d86032116001c00480170036180c01f801f054a0a2402e8603007e007c78d8a52803f063c0cd805101d6244a00bc01b003e00fc004805d000a005c30f85951416071c7b28f0b094605844898f1b13122cea00bc01f007e010c00480050932128c0b08f0100ae12cc4898b9d07ee15a40348f1b054a0a2400b808b018a01740028157179e291c015401f8c4e002401f84990946008a004c05d0ce200142b4860321160c94003801f000a0c942b4803f0b2a180c505802700120a1c087879e804f06d402d400980ba1444004805d004e08741148c590612289a013c0050ad2180c845815f1e3e001419285690c0601744898f1b004d007e00480050ad2180c845832500ba189c56e83f9002e22a4034803b0116244c78d80a4802f00142b4860321160c9401e8074801300142b4860321160024874800918e200142b4860300ba005c56e84cf1a42082c0274017801200142b4860321163c7c00283250ad200fc02a860300ba244c0978ee91e3606d41448a47012a31bc0524009800a15a4301908b064a001e0458030800b001c00f800500b1001e0038009051605fa004c01f002e05ba003c01f000e05bc01a8364800f00f40bf828701760024001805d000e345c047807902060cf40dc8511148e35aa00fc06100120174003801f00e2144200fc09301760024005800300ba040c02b81b91ad601f45c58a468013007c087806b001205ba035c37b003f01dc00f405982de030c0bf401f8176000c521800702060174021806b003e01645ce807f179e0184527407f8086001c005802512e2184422e805d19960844030808f005a00f400e855880b3007c030805880fb017466482af201501660038d1700ba02ec001810314861894035801f00360f7402c803d129a092202cc00b011e01e46ef8a471ade30ac838401f817601ac02180031486040c02e80071a2e01f40b7817f13e200f40ea8b87003e0f747ef859f10ae010402c8b07100a10dc484807f0112143200fc16f007a05fc003801f173a01d6067808e80d702ec001810300ad01960da806480d300c404740658202016e0b0812e808318142f040218c023f8a006c04b00d6010c010800d06220302006c05b0082011437c8361135624dc34280a71e0210c4006405b80420104218805b06221f5a02dc04500421afc077805b16d901063a78040808b0264025814b004302cc02280210d72093c02540458cca198435c810f007a077c6fc80450042244c32c8b36804301d403480650d4e02ac3a78021077a10147614069884e008601c812300ca0db436786d30cca1a9c04389fb0d7202cc055874f03ee02b40348020815b00e414688a7033a3eea032c6650cc20192055c6610cca02ac032c107011a02cc2538a9f085a0192055c6f506d901163308665020e073c02240a9836200a446b409b959e27a2004c0e90011020604d856880030c440004033882a060a018c0e901590066040809900c200a40d880e900660064218861d1d863794018403380c2)) (q (ReplayFast.packedGroup 4 0x27ba002c00d000a008c4f7802b0062000400181af20de2084425800906820d4c1d889dc8013005c01189c7001a00144f7802b0062000400181af20de2084425800904b606044ee400d801a000415f898c80571384018400d801a005e147801c801b003400082bf138d003600082bf002e057c015800d13dd00ae01881a90002000c272906f1042212c370834f0762004c4ee801702be3cb44ed849f13de00c40d4800100061394837881f1022208c405815508ba27942568877010a279a00cc25b0011005e01881a90002000c272906f10561f3400c802b002e3bd2015c0130d2a117400e830302aa008c4198d4d164607bc3898ee71e4e1cbc2148839054e23dc1318195013d008e15f8000803300c400080470cb60d3c1bf4017857e006c00a834513b90006016800f00760084018874d0002007c0508027002a00ac1ed8022802b0d5400a4001801e00ec0008341002a00f2000c013003a000401884e71dfa00e459180528003003c02580010039005601a80088023133400b806e8007106400189de80170044298804300163d1c00c87530e121b3c00a40198016102c009804300222fdc00c40438106024a005c00b01060134008801902c212740da84a70946019448980430166078402783df008a3542027c753093a019425384a314d1) (q (ReplayFast.packedGroup 3 0x2c4f78fed0002002c805898d004227bc4ef82bd10120ac44cf89db138e2c8c3898ee713c2166c4f28289070635d2002c4a30001000e0148001804600240008003006200344c6800517ca27bc00a89dd068a375477e4005803a004c002802300120c0c419802f03de001c86f4005800a008c25289e2801b02840188009035e008c00089ef001a0d041a989dd0d8e00ca006c02313de00c400481af0362007400289e30002000c00883d520de279c41085e50fd22f341e889dd075e05140ba852313c1001e00382448013003c63c8000800b00040078c79003a003400283530031001600680a1000a057c0188023006e) (ReplayFast.packedGroup 2 0x3057e001c004803f000a0c2c0808001005206d40248064800b057c01280010016007c01480271012001402040098576000e0018007894e0002001c01b02be000400589ef0006263400289e30ce2004c003830b1012276a003c15f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29262 : (runProg 6 (evenMask 217) (s29262,get4 s29262 0) p29262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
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
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h34 h38 h70 h72 h76 h88 h90 h96 h98 h100 h102 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s29262 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3706,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z966,(R (R Z4864 u72 72) u100 100),Z966,Z966⟩,⟨(R u38 Z2034 38),Z5994,(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R u127 Z2840 127)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z3993 u26 26) u72 72) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1089 24),Z5221,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R Z2212 u44 44),(R (R Z6842 u34 34) u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3045 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4404 u26 26) u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1393,Z5412,Z1393,Z1393⟩,⟨Z2384,Z7291,Z2384,Z2384⟩,Z3222⟩,⟨⟨(R u15 Z731 15),Z4722,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,(R (R Z5579 u26 26) u90 90),Z1765,Z1765⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z7732 u118 118),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z983 24),(R Z4894 u72 72),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2050,(R (R Z6494 u34 34) u98 98),Z2050,Z2050⟩,Z2902⟩,⟨⟨(R u79 Z340 79),(R Z4048 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1176 u88 88),Z5256,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2280 108),Z7121,(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R Z3096 u44 44)⟩,⟨⟨(R u76 Z605 76),(R Z4476 u100 100),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1470 u31 31),Z5439,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7434 u34 34) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z757 79),(R (R Z4774 u72 72) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1824,(R Z5767 u100 100),Z1824,Z1824⟩,⟨Z2645,(R (R (R Z7752 u34 34) u98 98) u118 118),Z2645,Z2645⟩,Z3521⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,⟨Z1012,(R (R Z5074 u26 26) u90 90),Z1012,Z1012⟩,⟨Z2108,(R (R (R Z6562 u34 34) u98 98) u118 118),Z2108,Z2108⟩,(R u113 Z2946 113)⟩,⟨⟨(R u1 Z426 1),Z4236,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1235,(R (R Z5313 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2341,Z7185,Z2341,Z2341⟩,Z3119⟩,⟨⟨(R u79 Z645 79),(R Z4588 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1500,(R (R Z5514 u26 26) u90 90),Z1500,Z1500⟩,⟨Z2504,(R (R Z7591 u34 34) u98 98),Z2504,Z2504⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4796 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1920 u102 102),Z5823,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2694 u100 100),Z7822,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3602⟩⟩,⟨⟨⟨Z154,Z3868,Z154,Z154⟩,⟨Z1057,Z5186,Z1057,Z1057⟩,⟨Z2143,Z6768,Z2143,Z2143⟩,Z2992⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4320,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1343,(R (R Z5334 u26 26) u90 90),Z1343,Z1343⟩,⟨(R u38 Z2359 38),(R Z7246 u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3177⟩,⟨⟨(R u70 Z702 70),Z4676,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R Z1550 u96 96),(R (R (R Z5547 u26 26) u90 90) u100 100),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2533 113),Z7684,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3320⟩,⟨⟨(R Z915 u90 90),(R (R (R Z4818 u26 26) u72 72) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2007,Z5855,Z2007,Z2007⟩,(R Z2750 u118 118),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3718,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z971 24),(R Z4876 u72 72),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2038,(R (R Z6195 u34 34) u98 98),Z2038,Z2038⟩,(R u127 Z2849 127)⟩,⟨⟨(R u70 Z281 70),(R Z4004 u72 72),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u70 Z1110 70),(R (R Z5227 u26 26) u90 90),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R u108 Z2219 108),(R (R Z6847 u34 34) u98 98),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3056 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z4412 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1412 32),(R (R Z5418 u26 26) u90 90),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2395 u102 102),Z7346,(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R Z3227 u118 118)⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4752 u72 72),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1773,(R (R Z5583 u26 26) u90 90),Z1773,Z1773⟩,⟨(R u49 Z2607 49),(R (R Z7737 u34 34) u98 98),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z987 24),Z5058,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R Z6535 u34 34) u98 98),(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,(R (R Z2909 u88 88) u118 118)⟩,⟨⟨(R u79 Z346 79),Z4160,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1181,(R Z5275 u100 100),Z1181,Z1181⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z7131 u34 34) u98 98),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3101⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4502,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1480,(R Z5465 u100 100),Z1480,Z1480⟩,⟨(R Z2476 u44 44),(R (R Z7445 u34 34) u98 98),(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z762 15),(R Z4781 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1839 u34 34) u44 44),(R Z5771 u100 100),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨Z2666,(R (R (R Z7757 u34 34) u98 98) u118 118),Z2666,Z2666⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1019 u88 88),(R (R (R Z5105 u26 26) u90 90) u100 100),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2116,(R (R Z6567 u34 34) u98 98),Z2116,Z2116⟩,(R u113 Z2955 113)⟩,⟨⟨(R u65 Z441 65),Z4252,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1259 u26 26),Z5320,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2345,Z7195,Z2345,Z2345⟩,(R u63 Z3137 63)⟩,⟨⟨(R u79 Z656 79),Z4634,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,(R (R Z5519 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u49 Z2514 49),(R (R Z7633 u34 34) u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z885 u26 26),(R Z4801 u72 72),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u38 Z1932 38),Z5833,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2698 u100 100),(R Z7830 u118 118),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3616⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3876,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1070,(R (R Z5194 u26 26) u90 90),Z1070,Z1070⟩,⟨(R (R Z2158 u34 34) u44 44),Z6776,(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,Z3005⟩,⟨⟨(R u76 Z486 76),Z4348,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1364 u31 31),(R (R Z5338 u26 26) u90 90),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u38 Z2363 38),(R (R Z7251 u34 34) u98 98),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3195⟩,⟨⟨(R u70 Z706 70),Z4688,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5562 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),(R (R Z7691 u34 34) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3328⟩,⟨⟨Z939,(R (R (R Z4822 u26 26) u72 72) u90 90),Z939,Z939⟩,⟨Z2015,Z5860,Z2015,Z2015⟩,(R u38 Z2770 38),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z975 24),(R Z4881 u72 72),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u38 Z2042 38),(R (R Z6254 u34 34) u98 98),(R u38 Z2042 38),(R u38 Z2042 38)⟩,Z2859⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),(R Z4024 u72 72),(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨(R u24 Z1130 24),(R (R Z5232 u26 26) u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2229,Z6880,Z2229,Z2229⟩,(R u127 Z3063 127)⟩,⟨⟨(R u76 Z594 76),Z4440,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1440 76),(R (R Z5424 u26 26) u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2400 u102 102),(R (R Z7358 u34 34) u98 98),(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z745 79),(R (R Z4758 u72 72) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,(R Z5615 u100 100),Z1808,Z1808⟩,⟨(R u113 Z2622 113),(R (R Z7741 u34 34) u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3769,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z998,Z5065,Z998,Z998⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R Z6543 u34 34) u98 98),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,(R u49 Z2920 49)⟩,⟨⟨(R u24 Z372 24),Z4196,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z5296,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2326,(R (R Z7136 u34 34) u98 98),Z2326,Z2326⟩,(R u108 Z3109 108)⟩,⟨⟨Z618,(R Z4564 u100 100),Z618,Z618⟩,⟨Z1491,Z5491,Z1491,Z1491⟩,⟨(R u108 Z2491 108),(R (R (R Z7451 u34 34) u98 98) u118 118),(R u108 Z2491 108),(R u108 Z2491 108)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R (R Z4785 u26 26) u72 72) u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u38 Z1874 38),(R Z5777 u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2670,(R (R Z7765 u34 34) u98 98),Z2670,Z2670⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,(R (R Z5112 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2128,Z6749,Z2128,Z2128⟩,Z2965⟩,⟨⟨(R u65 Z450 65),(R (R Z4260 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1277,Z5324,Z1277,Z1277⟩,⟨(R u38 Z2350 38),Z7227,(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u79 Z660 79),Z4644,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1525 u26 26),(R (R Z5528 u26 26) u90 90),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2525 113),(R (R Z7644 u34 34) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z889 u26 26),(R Z4807 u72 72),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u38 (R Z1948 u6 6) 38),Z5843,(R u38 (R Z1948 u6 6) 38),(R u38 (R Z1948 u6 6) 38)⟩,⟨(R u49 Z2706 49),(R Z7852 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3883,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1075,(R (R Z5208 u26 26) u90 90),Z1075,Z1075⟩,⟨Z2169,(R (R Z6819 u34 34) u98 98),Z2169,Z2169⟩,(R Z3014 u90 90)⟩,⟨⟨(R u76 Z498 76),Z4364,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1375,(R Z5375 u100 100),Z1375,Z1375⟩,⟨Z2367,(R (R Z7256 u34 34) u98 98),Z2367,Z2367⟩,Z3201⟩,⟨⟨(R u70 Z714 70),Z4700,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5568 u26 26) u90 90),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2543 49),(R (R Z7696 u34 34) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3412⟩,⟨⟨Z949,(R Z4832 u72 72),Z949,Z949⟩,⟨Z2025,Z5903,Z2025,Z2025⟩,(R u63 Z2814 63),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3747,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,(R Z4889 u72 72),Z979,Z979⟩,⟨(R u38 Z2046 38),(R (R Z6410 u34 34) u98 98),(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R u24 Z2874 24)⟩,⟨⟨Z300,(R Z4036 u72 72),Z300,Z300⟩,⟨Z1167,(R Z5237 u100 100),Z1167,Z1167⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z7058 u34 34) u98 98),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3086⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4458,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1453,(R (R Z5429 u26 26) u90 90),Z1453,Z1453⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7377,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z750 79),(R Z4765 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1813 u100 100),Z5689,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2633 113),(R (R Z7747 u34 34) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1005,Z5070,Z1005,Z1005⟩,⟨Z2095,(R (R Z6554 u34 34) u98 98),Z2095,Z2095⟩,(R u49 Z2930 49)⟩,⟨⟨(R u1 Z411 1),(R Z4216 u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5308,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2331,Z7177,Z2331,Z2331⟩,(R u108 Z3113 108)⟩,⟨⟨(R u15 Z622 15),(R Z4576 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1495,Z5504,Z1495,Z1495⟩,⟨Z2495,Z7485,Z2495,Z2495⟩,Z3264⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4792 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,(R Z5785 u100 100),Z1911,Z1911⟩,⟨Z2684,Z7776,Z2684,Z2684⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1048,Z5173,Z1048,Z1048⟩,⟨Z2134,Z6760,Z2134,Z2134⟩,Z2976⟩,⟨⟨Z466,Z4308,Z466,Z466⟩,⟨(R Z1285 u90 90),(R (R Z5328 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2355,Z7235,Z2355,Z2355⟩,(R u127 Z3164 127)⟩,⟨⟨Z690,Z4660,Z690,Z690⟩,⟨Z1546,(R (R (R Z5543 u26 26) u90 90) u100 100),Z1546,Z1546⟩,⟨(R u113 Z2529 113),(R (R Z7649 u34 34) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z911 u90 90),(R Z4812 u72 72),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z2001,Z5850,Z2001,Z2001⟩,(R u113 Z2739 113),Z3649⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z3918 u26 26) u90 90),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u24 Z1080 24),Z5215,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2187 u98 98),(R Z6837 u118 118),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3018⟩,⟨⟨Z512,(R (R (R Z4384 u26 26) u90 90) u100 100),Z512,Z512⟩,⟨Z1388,Z5394,Z1388,Z1388⟩,⟨Z2377,(R Z7276 u118 118),Z2377,Z2377⟩,Z3213⟩,⟨⟨Z720,Z4712,Z720,Z720⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5573 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2550 49),Z7714,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3451⟩,⟨⟨Z960,(R Z4846 u72 72),Z960,Z960⟩,⟨Z2030,Z5923,Z2030,Z2030⟩,(R u63 Z2826 63),Z3699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z967,(R (R Z4865 u72 72) u100 100),Z967,Z967⟩,⟨Z2035,(R (R Z6130 u34 34) u98 98),Z2035,Z2035⟩,(R u127 Z2841 127)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z3994 u26 26) u72 72) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1091 24),(R (R Z5222 u26 26) u90 90),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R Z2214 u44 44),(R (R Z6844 u34 34) u98 98),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3049 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4408 u26 26) u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1394,Z5414,Z1394,Z1394⟩,⟨Z2386,(R (R Z7333 u34 34) u98 98),Z2386,Z2386⟩,(R Z3224 u118 118)⟩,⟨⟨(R u15 Z732 15),Z4724,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1770,(R (R Z5580 u26 26) u90 90),Z1770,Z1770⟩,⟨Z2594,(R (R Z7733 u34 34) u98 98),Z2594,Z2594⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z984,(R Z4898 u72 72),Z984,Z984⟩,⟨Z2055,(R (R Z6495 u34 34) u98 98),Z2055,Z2055⟩,(R Z2906 u118 118)⟩,⟨⟨(R u79 Z341 79),(R (R Z4136 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1177 u88 88),(R Z5270 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R (R Z7128 u34 34) u98 98),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,(R Z3097 u44 44)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4484,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R Z1471 u31 31),Z5441,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7441,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3250 127)⟩,⟨⟨Z758,(R Z4776 u72 72),Z758,Z758⟩,⟨Z1825,(R Z5768 u100 100),Z1825,Z1825⟩,⟨Z2647,(R (R Z7753 u34 34) u98 98),Z2647,Z2647⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3821,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1016,(R (R Z5088 u26 26) u90 90),Z1016,Z1016⟩,⟨Z2109,(R (R (R Z6563 u34 34) u98 98) u118 118),Z2109,Z2109⟩,(R u113 Z2947 113)⟩,⟨⟨(R u65 Z434 65),Z4240,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1248,Z5314,Z1248,Z1248⟩,⟨Z2342,Z7191,Z2342,Z2342⟩,Z3124⟩,⟨⟨(R u79 Z646 79),Z4624,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1502 32),(R (R Z5515 u26 26) u90 90),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2509 49),(R (R Z7593 u34 34) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4797 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1922 u102 102),Z5824,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2695,Z7827,Z2695,Z2695⟩,Z3613⟩⟩,⟨⟨⟨Z160,Z3873,Z160,Z160⟩,⟨Z1058,Z5188,Z1058,Z1058⟩,⟨Z2146,(R (R Z6769 u34 34) u98 98),Z2146,Z2146⟩,Z2997⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4324,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1344,(R (R Z5335 u26 26) u90 90),Z1344,Z1344⟩,⟨Z2360,(R (R Z7248 u34 34) u98 98),Z2360,Z2360⟩,Z3182⟩,⟨⟨Z703,Z4680,Z703,Z703⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R (R Z5548 u26 26) u90 90) u100 100),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2534 113),(R (R Z7688 u34 34) u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3324⟩,⟨⟨Z917,(R (R (R Z4819 u26 26) u72 72) u90 90),Z917,Z917⟩,⟨Z2009,Z5857,Z2009,Z2009⟩,(R u38 Z2761 38),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z972,(R Z4877 u72 72),Z972,Z972⟩,⟨Z2039,Z6235,Z2039,Z2039⟩,(R u127 Z2850 127)⟩,⟨⟨(R u70 Z290 70),(R (R Z4012 u72 72) u100 100),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R u70 Z1119 70),(R (R Z5228 u26 26) u90 90),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨(R u108 Z2223 108),Z6865,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3057 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z4414 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u76 Z1428 76),(R (R Z5419 u26 26) u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2396 u102 102),(R Z7351 u118 118),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R Z3228 u118 118)⟩,⟨⟨(R u79 Z742 79),(R Z4753 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1786,(R (R Z5584 u26 26) u90 90),Z1786,Z1786⟩,⟨(R u49 Z2609 49),(R (R Z7738 u34 34) u98 98),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z988 24),(R (R Z5059 u26 26) u90 90),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R Z6538 u34 34) u98 98),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,(R Z2910 u88 88)⟩,⟨⟨(R Z349 u72 72),Z4168,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z5276 u100 100),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2295,(R (R Z7133 u34 34) u98 98),Z2295,Z2295⟩,(R u108 Z3105 108)⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4508,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1481,(R Z5469 u100 100),Z1481,Z1481⟩,⟨(R Z2477 u44 44),(R (R Z7446 u34 34) u98 98),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4782 u72 72),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1843 u44 44),(R Z5772 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2667,(R (R Z7758 u34 34) u98 98),Z2667,Z2667⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1020,(R (R Z5107 u26 26) u90 90),Z1020,Z1020⟩,⟨Z2121,(R (R Z6738 u34 34) u98 98),Z2121,Z2121⟩,(R u113 Z2956 113)⟩,⟨⟨(R u65 Z446 65),Z4256,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1260 u26 26),Z5321,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2347,Z7199,Z2347,Z2347⟩,(R u63 Z3140 63)⟩,⟨⟨(R u79 Z657 79),Z4636,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1514 32),(R (R Z5520 u26 26) u90 90),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2515 49),Z7636,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R Z886 u26 26),(R (R Z4803 u72 72) u100 100),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u38 Z1938 38),Z5834,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R Z2699 u100 100),(R Z7832 u118 118),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3618⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3880,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1071,(R Z5198 u100 100),Z1071,Z1071⟩,⟨(R u108 Z2163 108),(R (R Z6783 u34 34) u98 98),(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3008⟩,⟨⟨(R u76 Z489 76),Z4352,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1366 u31 31),(R (R Z5339 u26 26) u90 90),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2364,(R (R Z7253 u34 34) u98 98),Z2364,Z2364⟩,Z3196⟩,⟨⟨(R u70 Z708 70),Z4692,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R (R Z5563 u26 26) u90 90),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u113 Z2540 113),(R (R Z7693 u34 34) u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3352⟩,⟨⟨Z940,(R (R (R Z4823 u26 26) u72 72) u90 90),Z940,Z940⟩,⟨Z2016,Z5863,Z2016,Z2016⟩,(R u38 Z2773 38),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z976 24),(R Z4883 u72 72),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u38 Z2043 38),(R (R Z6255 u34 34) u98 98),(R u38 Z2043 38),(R u38 Z2043 38)⟩,(R u24 Z2866 24)⟩,⟨⟨(R (R (R u70 Z297 70) u72 72) u102 102),(R Z4028 u72 72),(R (R (R u70 Z297 70) u72 72) u102 102),(R (R (R u70 Z297 70) u72 72) u102 102)⟩,⟨(R u24 Z1133 24),(R (R Z5233 u26 26) u90 90),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2241,(R (R Z7043 u34 34) u98 98),Z2241,Z2241⟩,Z3068⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4448,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5425 u26 26) u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2401,(R (R Z7359 u34 34) u98 98),Z2401,Z2401⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z747 79),(R Z4760 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,Z5628,Z1809,Z1809⟩,⟨(R u113 Z2623 113),(R (R Z7742 u34 34) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,Z5066,Z999,Z999⟩,⟨Z2083,(R (R Z6544 u34 34) u98 98),Z2083,Z2083⟩,(R u49 Z2921 49)⟩,⟨⟨(R Z375 u6 6),(R (R Z4200 u26 26) u90 90),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R u24 Z1192 24),Z5297,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2327,Z7154,Z2327,Z2327⟩,Z3110⟩,⟨⟨(R u15 Z619 15),(R Z4568 u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1492,Z5497,Z1492,Z1492⟩,⟨(R u108 Z2492 108),(R (R Z7452 u34 34) u98 98),(R u108 Z2492 108),(R u108 Z2492 108)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z788 79),(R Z4786 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1875 38),(R Z5778 u100 100),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2678,(R (R (R Z7766 u34 34) u98 98) u118 118),Z2678,Z2678⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1043,(R (R Z5113 u26 26) u90 90),Z1043,Z1043⟩,⟨Z2130,Z6752,Z2130,Z2130⟩,Z2966⟩,⟨⟨(R u65 Z452 65),Z4302,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1280,Z5325,Z1280,Z1280⟩,⟨Z2351,(R (R Z7228 u34 34) u98 98),Z2351,Z2351⟩,(R u127 Z3154 127)⟩,⟨⟨Z669,Z4648,Z669,Z669⟩,⟨Z1534,(R (R Z5529 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u113 Z2526 113),(R (R Z7645 u34 34) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3293 127)⟩,⟨⟨Z902,(R Z4809 u72 72),Z902,Z902⟩,⟨Z1977,Z5846,Z1977,Z1977⟩,(R u49 Z2707 49),Z3644⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3885,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1076,Z5210,Z1076,Z1076⟩,⟨(R u108 Z2174 108),Z6822,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R Z3015 u90 90)⟩,⟨⟨(R u76 Z500 76),Z4368,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1376,(R Z5378 u100 100),Z1376,Z1376⟩,⟨(R u38 Z2368 38),(R Z7263 u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3203⟩,⟨⟨(R u70 Z715 70),Z4704,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1659,(R (R Z5569 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u49 Z2545 49),(R Z7703 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3417⟩,⟨⟨Z950,(R Z4833 u72 72),Z950,Z950⟩,⟨Z2027,Z5907,Z2027,Z2027⟩,(R u63 Z2821 63),Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3749,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,(R Z4890 u72 72),Z980,Z980⟩,⟨Z2047,(R (R Z6411 u34 34) u98 98),Z2047,Z2047⟩,(R u24 Z2875 24)⟩,⟨⟨(R u15 Z308 15),(R Z4038 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1168,Z5241,Z1168,Z1168⟩,⟨(R u108 Z2274 108),(R (R Z7072 u34 34) u98 98),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R Z3092 u44 44)⟩,⟨⟨(R u76 Z602 76),Z4460,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1465,(R (R Z5430 u26 26) u90 90),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7379,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z751 79),(R Z4768 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1814 u100 100),(R Z5762 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2634 113),(R (R Z7748 u34 34) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3799,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1006,Z5071,Z1006,Z1006⟩,⟨Z2104,(R (R Z6555 u34 34) u98 98),Z2104,Z2104⟩,(R u49 Z2932 49)⟩,⟨⟨(R u1 Z414 1),Z4224,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5309,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2338,(R (R Z7178 u34 34) u98 98),Z2338,Z2338⟩,(R u108 Z3114 108)⟩,⟨⟨(R u15 Z630 15),(R Z4578 u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1496,Z5506,Z1496,Z1496⟩,⟨(R u108 Z2497 108),(R Z7486 u118 118),(R u108 Z2497 108),(R u108 Z2497 108)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4793 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,(R Z5787 u100 100),Z1912,Z1912⟩,⟨Z2686,Z7793,Z2686,Z2686⟩,Z3589⟩⟩,⟨⟨⟨Z139,Z3863,Z139,Z139⟩,⟨Z1051,Z5174,Z1051,Z1051⟩,⟨Z2135,Z6761,Z2135,Z2135⟩,Z2977⟩,⟨⟨Z477,(R (R Z4314 u26 26) u90 90),Z477,Z477⟩,⟨(R Z1286 u90 90),(R (R (R Z5330 u26 26) u90 90) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u38 Z2356 38),(R Z7236 u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z692 u6 6),Z4664,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R (R Z5544 u26 26) u90 90) u100 100),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2530 113),(R (R (R Z7650 u34 34) u98 98) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R Z3316 u96 96)⟩,⟨⟨(R Z912 u90 90),(R (R (R Z4813 u26 26) u72 72) u90 90),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z2002,Z5852,Z2002,Z2002⟩,(R u113 Z2743 113),Z3651⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z3984 u72 72),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1081,Z5218,Z1081,Z1081⟩,⟨Z2189,(R (R Z6839 u34 34) u98 98),Z2189,Z2189⟩,(R u63 Z3024 63)⟩,⟨⟨(R u15 Z531 15),(R (R Z4392 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1389,Z5400,Z1389,Z1389⟩,⟨Z2378,Z7287,Z2378,Z2378⟩,Z3215⟩,⟨⟨(R u15 Z727 15),Z4716,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5574 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2569 113),(R Z7716 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3452⟩,⟨⟨Z961,(R (R Z4860 u72 72) u100 100),Z961,Z961⟩,⟨(R u38 Z2031 38),Z5943,(R u38 Z2031 38),(R u38 Z2031 38)⟩,Z2829,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,(R (R Z4866 u72 72) u100 100),Z969,Z969⟩,⟨Z2036,(R (R Z6131 u34 34) u98 98),Z2036,Z2036⟩,(R u127 Z2846 127)⟩,⟨⟨(R u65 Z238 65),(R (R (R Z3996 u26 26) u72 72) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1094,(R (R Z5223 u26 26) u90 90),Z1094,Z1094⟩,⟨(R u108 Z2217 108),(R (R Z6845 u34 34) u98 98),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3050 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z4409 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1399 32),Z5415,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2390,Z7336,Z2390,Z2390⟩,(R Z3225 u118 118)⟩,⟨⟨(R u15 Z735 15),Z4732,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1771,(R (R Z5581 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u49 Z2597 49),(R (R Z7734 u34 34) u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3761,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z985,(R Z4901 u72 72),Z985,Z985⟩,⟨Z2064,Z6520,Z2064,Z2064⟩,(R (R Z2907 u88 88) u118 118)⟩,⟨⟨(R u79 Z343 79),Z4140,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1179 u88 88),(R Z5273 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R Z7129 u34 34) u98 98),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3099⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4496,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1478,Z5442,Z1478,Z1478⟩,⟨Z2454,(R Z7442 u118 118),Z2454,Z2454⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z760 15),(R Z4777 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1828,(R Z5769 u100 100),Z1828,Z1828⟩,⟨Z2664,(R (R Z7755 u34 34) u98 98),Z2664,Z2664⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1017 u88 88),Z5099,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2110,(R (R (R Z6564 u34 34) u98 98) u118 118),Z2110,Z2110⟩,(R u113 Z2952 113)⟩,⟨⟨(R u65 Z437 65),Z4244,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1254,(R Z5317 u100 100),Z1254,Z1254⟩,⟨Z2343,(R (R Z7192 u34 34) u98 98),Z2343,Z2343⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z647 79),Z4628,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1503 32),(R (R Z5517 u26 26) u90 90),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2510 49),(R (R Z7594 u34 34) u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4798 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,Z5828,Z1923,Z1923⟩,⟨(R Z2696 u100 100),(R Z7828 u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3614⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3874,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1059,Z5189,Z1059,Z1059⟩,⟨Z2155,Z6772,Z2155,Z2155⟩,Z3002⟩,⟨⟨(R Z484 u26 26),(R Z4332 u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1355,(R (R Z5336 u26 26) u90 90),Z1355,Z1355⟩,⟨Z2361,(R (R Z7249 u34 34) u98 98),Z2361,Z2361⟩,Z3187⟩,⟨⟨Z704,Z4682,Z704,Z704⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5549 u26 26) u90 90) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),(R (R Z7689 u34 34) u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3325⟩,⟨⟨Z935,(R (R (R Z4820 u26 26) u72 72) u90 90),Z935,Z935⟩,⟨Z2010,Z5858,Z2010,Z2010⟩,(R u38 Z2767 38),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3721,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z973,(R Z4879 u72 72),Z973,Z973⟩,⟨Z2040,Z6243,Z2040,Z2040⟩,(R u127 Z2852 127)⟩,⟨⟨(R (R u70 Z294 70) u72 72),(R Z4018 u72 72),(R (R u70 Z294 70) u72 72),(R (R u70 Z294 70) u72 72)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5229 u26 26) u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u108 Z2224 108),Z6866,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z4416 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1429,(R (R (R Z5421 u26 26) u90 90) u100 100),Z1429,Z1429⟩,⟨(R Z2398 u102 102),(R (R Z7355 u34 34) u98 98),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R Z3229 u118 118)⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4754 u26 26) u72 72) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1787,(R (R Z5585 u26 26) u90 90),Z1787,Z1787⟩,⟨(R u49 Z2610 49),(R (R (R Z7739 u34 34) u98 98) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3495⟩⟩,⟨⟨⟨Z35,Z3765,Z35,Z35⟩,⟨(R u24 Z989 24),Z5060,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R Z6539 u34 34) u98 98),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,(R (R Z2911 u88 88) u118 118)⟩,⟨⟨(R u24 Z359 24),Z4184,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z5294,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2318,(R (R Z7134 u34 34) u98 98),Z2318,Z2318⟩,(R u108 Z3107 108)⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4512,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1482,(R Z5471 u100 100),Z1482,Z1482⟩,⟨Z2478,(R (R Z7449 u34 34) u98 98),Z2478,Z2478⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z767 15),(R Z4783 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,(R Z5774 u100 100),Z1871,Z1871⟩,⟨Z2668,(R (R Z7763 u34 34) u98 98),Z2668,Z2668⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1021 u88 88),(R (R Z5108 u26 26) u90 90),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2122,Z6741,Z2122,Z2122⟩,(R u113 Z2958 113)⟩,⟨⟨(R u65 Z447 65),(R (R Z4257 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1273,Z5322,Z1273,Z1273⟩,⟨Z2348,(R Z7200 u118 118),Z2348,Z2348⟩,(R u127 Z3151 127)⟩,⟨⟨(R u79 Z658 79),Z4638,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1515 32),(R (R (R Z5522 u26 26) u90 90) u100 100),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2518 49),(R Z7641 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z887,(R Z4805 u72 72),Z887,Z887⟩,⟨(R u38 (R (R Z1946 u6 6) u34 34) 38),Z5839,(R u38 (R (R Z1946 u6 6) u34 34) 38),(R u38 (R (R Z1946 u6 6) u34 34) 38)⟩,⟨Z2700,(R Z7849 u118 118),Z2700,Z2700⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3881,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1072,Z5200,Z1072,Z1072⟩,⟨(R u108 Z2165 108),(R Z6791 u118 118),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3012⟩,⟨⟨Z492,Z4356,Z492,Z492⟩,⟨Z1369,Z5349,Z1369,Z1369⟩,⟨(R u38 Z2365 38),(R (R Z7254 u34 34) u98 98),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3197⟩,⟨⟨(R u70 Z711 70),Z4694,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u32 (R u24 Z1623 24) 32),(R (R Z5564 u26 26) u90 90),(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨Z2541,(R (R Z7694 u34 34) u98 98),Z2541,Z2541⟩,Z3357⟩,⟨⟨Z941,(R (R (R Z4824 u26 26) u72 72) u90 90),Z941,Z941⟩,⟨Z2019,Z5865,Z2019,Z2019⟩,Z2775,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z977 24),(R Z4885 u72 72),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u38 Z2044 38),(R (R Z6310 u34 34) u98 98),(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z2871⟩,⟨⟨(R (R u70 Z298 70) u102 102),(R Z4032 u72 72),(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨Z1141,(R (R Z5234 u26 26) u90 90),Z1141,Z1141⟩,⟨(R u108 Z2269 108),Z7046,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3071⟩,⟨⟨(R u76 Z599 76),Z4452,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1447,(R (R Z5427 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7361 u34 34) u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z748 79),(R Z4761 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1810,Z5634,Z1810,Z1810⟩,⟨(R u113 Z2624 113),(R (R Z7744 u34 34) u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3774,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1000,Z5068,Z1000,Z1000⟩,⟨Z2084,(R (R Z6546 u34 34) u98 98),Z2084,Z2084⟩,(R u49 Z2926 49)⟩,⟨⟨Z406,Z4204,Z406,Z406⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5303,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2329,Z7155,Z2329,Z2329⟩,(R u108 Z3111 108)⟩,⟨⟨(R u15 Z620 15),(R Z4572 u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1493,Z5499,Z1493,Z1493⟩,⟨(R u108 Z2493 108),(R Z7459 u118 118),(R u108 Z2493 108),(R u108 Z2493 108)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4789 u72 72) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u38 Z1880 38),(R Z5779 u100 100),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2680,(R (R Z7767 u34 34) u98 98),Z2680,Z2680⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1045,(R (R Z5114 u26 26) u90 90),Z1045,Z1045⟩,⟨Z2131,(R (R Z6754 u34 34) u98 98),Z2131,Z2131⟩,Z2968⟩,⟨⟨Z455,Z4304,Z455,Z455⟩,⟨(R Z1282 u90 90),Z5326,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2352,Z7229,Z2352,Z2352⟩,(R u127 Z3162 127)⟩,⟨⟨Z671,Z4656,Z671,Z671⟩,⟨Z1535,(R (R Z5530 u26 26) u90 90),Z1535,Z1535⟩,⟨(R u113 Z2527 113),(R (R Z7646 u34 34) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3295 127)⟩,⟨⟨Z903,(R Z4810 u72 72),Z903,Z903⟩,⟨Z1978,Z5847,Z1978,Z1978⟩,(R u49 Z2719 49),Z3645⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3886,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1077 24),(R Z5212 u100 100),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u108 Z2175 108),Z6826,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R Z3016 u90 90)⟩,⟨⟨Z503,(R (R Z4372 u26 26) u90 90),Z503,Z503⟩,⟨Z1381,(R Z5379 u100 100),Z1381,Z1381⟩,⟨Z2371,Z7274,Z2371,Z2371⟩,Z3209⟩,⟨⟨Z716,Z4708,Z716,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5570 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),Z7704,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3418⟩,⟨⟨Z951,(R Z4836 u72 72),Z951,Z951⟩,⟨Z2028,Z5911,Z2028,Z2028⟩,(R u63 Z2823 63),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z981 24),(R Z4892 u72 72),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2048,(R (R Z6454 u34 34) u98 98),Z2048,Z2048⟩,(R u24 Z2878 24)⟩,⟨⟨(R u15 Z309 15),(R Z4040 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1171,Z5243,Z1171,Z1171⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z7108 u34 34) u98 98),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,(R Z3094 u44 44)⟩,⟨⟨(R u76 Z603 76),Z4464,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R Z1468 u31 31),Z5431,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7424 u34 34) u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨(R u79 Z752 79),(R Z4769 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1815 u100 100),(R Z5764 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2635 113),(R (R Z7750 u34 34) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3810,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1010,Z5072,Z1010,Z1010⟩,⟨Z2105,(R (R Z6558 u34 34) u98 98),Z2105,Z2105⟩,(R u113 Z2940 113)⟩,⟨⟨(R u1 Z415 1),Z4228,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z5311,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2339,Z7181,Z2339,Z2339⟩,(R u108 Z3116 108)⟩,⟨⟨(R u15 Z632 15),(R Z4580 u100 100),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1497,Z5507,Z1497,Z1497⟩,⟨(R u108 Z2498 108),Z7581,(R u108 Z2498 108),(R u108 Z2498 108)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4794 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1918 u102 102),Z5817,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2688,Z7804,Z2688,Z2688⟩,Z3591⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,⟨Z1052,Z5177,Z1052,Z1052⟩,⟨Z2136,(R Z6762 u118 118),Z2136,Z2136⟩,(R Z2987 u26 26)⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z4315 u26 26) u90 90),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1287,(R (R Z5332 u26 26) u90 90),Z1287,Z1287⟩,⟨(R u38 Z2357 38),(R (R Z7238 u34 34) u98 98),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z695 u6 6),Z4668,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R (R Z5545 u26 26) u90 90) u100 100),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2531 113),(R (R Z7651 u34 34) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3317⟩,⟨⟨Z913,(R (R (R Z4814 u26 26) u72 72) u90 90),Z913,Z913⟩,⟨Z2004,Z5853,Z2004,Z2004⟩,(R u113 Z2744 113),Z3654⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z3988 u72 72),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1085,Z5219,Z1085,Z1085⟩,⟨Z2205,(R (R Z6840 u34 34) u98 98),Z2205,Z2205⟩,(R u63 Z3025 63)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4396 u26 26) u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1390,Z5405,Z1390,Z1390⟩,⟨Z2380,Z7289,Z2380,Z2380⟩,Z3216⟩,⟨⟨(R u15 Z728 15),Z4718,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5575 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2571 113),Z7717,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3460⟩,⟨⟨Z964,(R (R Z4861 u72 72) u100 100),Z964,Z964⟩,⟨(R u38 Z2032 38),(R (R Z5990 u34 34) u98 98),(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R u127 Z2834 127),Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z970,(R (R Z4867 u72 72) u100 100),Z970,Z970⟩,⟨Z2037,(R (R Z6194 u34 34) u98 98),Z2037,Z2037⟩,(R u127 Z2847 127)⟩,⟨⟨(R u65 Z239 65),(R Z4000 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u70 Z1108 70),(R (R (R Z5225 u26 26) u90 90) u100 100),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨(R u108 Z2218 108),(R (R (R Z6846 u34 34) u98 98) u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3051 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z4411 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 Z1401 32),Z5416,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2393,Z7340,Z2393,Z2393⟩,Z3226⟩,⟨⟨(R u15 Z737 15),(R Z4751 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1772,(R (R Z5582 u26 26) u90 90),Z1772,Z1772⟩,⟨(R u49 Z2598 49),(R (R Z7735 u34 34) u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,(R Z4902 u72 72),Z986,Z986⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z6534 u34 34) u98 98),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R (R Z2908 u88 88) u118 118)⟩,⟨⟨(R u79 Z344 79),Z4144,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1180 u88 88),(R Z5274 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z7130 u34 34) u98 98),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,(R u108 Z3100 108)⟩,⟨⟨(R u76 Z608 76),Z4500,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1479,Z5451,Z1479,Z1479⟩,⟨(R Z2475 u44 44),(R (R Z7444 u34 34) u98 98),(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4780 u72 72),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1837,(R Z5770 u100 100),Z1837,Z1837⟩,⟨Z2665,(R (R Z7756 u34 34) u98 98),Z2665,Z2665⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1018 u88 88),(R (R Z5103 u26 26) u90 90),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2115,(R (R Z6566 u34 34) u98 98),Z2115,Z2115⟩,(R u113 Z2953 113)⟩,⟨⟨(R u65 Z440 65),Z4248,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1256 u26 26),Z5319,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2344,Z7193,Z2344,Z2344⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z648 79),Z4632,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1504 32),(R (R Z5518 u26 26) u90 90),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2511 49),(R (R Z7596 u34 34) u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z864,(R (R (R Z4799 u26 26) u72 72) u90 90),Z864,Z864⟩,⟨(R u38 Z1927 38),Z5832,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2697 u100 100),Z7829,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3615⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3875,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1063,Z5193,Z1063,Z1063⟩,⟨(R (R Z2157 u34 34) u44 44),Z6775,(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,Z3003⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4340,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1356,(R (R Z5337 u26 26) u90 90),Z1356,Z1356⟩,⟨(R u38 Z2362 38),(R (R Z7250 u34 34) u98 98),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3194⟩,⟨⟨(R u70 Z705 70),Z4684,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5550 u26 26) u90 90) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),(R (R Z7690 u34 34) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3327⟩,⟨⟨Z938,(R (R (R Z4821 u26 26) u72 72) u90 90),Z938,Z938⟩,⟨Z2013,Z5859,Z2013,Z2013⟩,(R u38 Z2769 38),Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z974,(R Z4880 u72 72),Z974,Z974⟩,⟨(R u38 Z2041 38),Z6251,(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z2855⟩,⟨⟨(R (R (R u70 Z295 70) u72 72) u102 102),(R Z4020 u72 72),(R (R (R u70 Z295 70) u72 72) u102 102),(R (R (R u70 Z295 70) u72 72) u102 102)⟩,⟨Z1129,(R (R Z5231 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u108 Z2225 108),Z6878,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u76 Z593 76),(R (R Z4420 u26 26) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1430 76),(R (R Z5423 u26 26) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2399 u102 102),(R (R Z7356 u34 34) u98 98),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z744 79),(R Z4755 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1791,(R (R Z5586 u26 26) u90 90),Z1791,Z1791⟩,⟨(R u113 Z2621 113),(R (R Z7740 u34 34) u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z990,(R Z5063 u100 100),Z990,Z990⟩,⟨(R (R Z2081 u72 72) u100 100),(R (R Z6540 u34 34) u98 98),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,Z2912⟩,⟨⟨(R u24 Z370 24),Z4188,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u32 (R u24 Z1190 24) 32),Z5295,(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2319,(R (R (R Z7135 u34 34) u98 98) u118 118),Z2319,Z2319⟩,Z3108⟩,⟨⟨(R u76 Z612 76),(R Z4560 u100 100),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1490,Z5486,Z1490,Z1490⟩,⟨(R Z2479 u44 44),(R (R Z7450 u34 34) u98 98),(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4784 u72 72),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u38 Z1873 38),(R Z5775 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2669,(R (R (R Z7764 u34 34) u98 98) u118 118),Z2669,Z2669⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3849,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1022 u88 88),(R (R Z5111 u26 26) u90 90),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2125,Z6748,Z2125,Z2125⟩,Z2961⟩,⟨⟨(R u65 Z449 65),(R (R Z4259 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1274,Z5323,Z1274,Z1274⟩,⟨Z2349,(R (R Z7217 u34 34) u98 98),Z2349,Z2349⟩,(R u127 Z3152 127)⟩,⟨⟨(R u79 Z659 79),Z4640,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1516 32),(R (R Z5525 u26 26) u90 90),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2524 49),(R (R Z7643 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z888 u26 26),(R Z4806 u72 72),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 (R (R Z1947 u6 6) u34 34) 38),Z5840,(R u38 (R (R Z1947 u6 6) u34 34) 38),(R u38 (R (R Z1947 u6 6) u34 34) 38)⟩,⟨(R u49 Z2701 49),(R Z7851 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3620⟩⟩,⟨⟨⟨Z194,Z3882,Z194,Z194⟩,⟨Z1074,Z5205,Z1074,Z1074⟩,⟨Z2168,Z6818,Z2168,Z2168⟩,(R Z3013 u90 90)⟩,⟨⟨(R u76 Z496 76),Z4360,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1371,(R Z5374 u100 100),Z1371,Z1371⟩,⟨(R u38 Z2366 38),(R (R (R Z7255 u34 34) u98 98) u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3200⟩,⟨⟨(R u70 Z712 70),Z4696,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u32 (R u24 Z1624 24) 32),(R (R Z5567 u26 26) u90 90),(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨(R u49 Z2542 49),(R (R (R Z7695 u34 34) u98 98) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3395⟩,⟨⟨Z948,(R (R (R Z4825 u26 26) u72 72) u90 90),Z948,Z948⟩,⟨Z2024,Z5895,Z2024,Z2024⟩,Z2806,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3742,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z978,(R Z4886 u72 72),Z978,Z978⟩,⟨(R u38 Z2045 38),(R (R Z6311 u34 34) u98 98),(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R u24 Z2872 24)⟩,⟨⟨(R (R (R u70 Z299 70) u72 72) u102 102),(R Z4034 u72 72),(R (R (R u70 Z299 70) u72 72) u102 102),(R (R (R u70 Z299 70) u72 72) u102 102)⟩,⟨Z1142,Z5235,Z1142,Z1142⟩,⟨(R u108 Z2271 108),Z7050,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3075⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4456,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1452,(R (R Z5428 u26 26) u90 90),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7363,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z749 79),(R Z4762 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1812 u100 100),Z5683,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2632 113),(R (R Z7745 u34 34) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1004,Z5069,Z1004,Z1004⟩,⟨Z2086,(R (R Z6547 u34 34) u98 98),Z2086,Z2086⟩,(R u49 Z2927 49)⟩,⟨⟨(R u1 Z408 1),Z4208,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5306,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2330,Z7176,Z2330,Z2330⟩,Z3112⟩,⟨⟨(R u15 Z621 15),(R Z4574 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1494,Z5503,Z1494,Z1494⟩,⟨Z2494,(R Z7472 u118 118),Z2494,Z2494⟩,(R u127 Z3263 127)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4791 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,(R Z5783 u100 100),Z1897,Z1897⟩,⟨Z2682,(R (R (R Z7768 u34 34) u98 98) u118 118),Z2682,Z2682⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1046,Z5168,Z1046,Z1046⟩,⟨Z2133,Z6757,Z2133,Z2133⟩,Z2971⟩,⟨⟨Z459,Z4306,Z459,Z459⟩,⟨(R Z1283 u90 90),(R (R Z5327 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u38 Z2353 38),Z7231,(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u127 Z3163 127)⟩,⟨⟨Z683,Z4658,Z683,Z683⟩,⟨Z1536,(R (R Z5531 u26 26) u90 90),Z1536,Z1536⟩,⟨(R u113 Z2528 113),(R (R Z7648 u34 34) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3296 127)⟩,⟨⟨Z906,(R Z4811 u72 72),Z906,Z906⟩,⟨Z1999,Z5849,Z1999,Z1999⟩,(R u113 Z2738 113),Z3647⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3906,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u24 Z1078 24),Z5214,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u108 Z2178 108),(R (R Z6829 u34 34) u98 98),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R Z3017 u90 90)⟩,⟨⟨(R Z510 u90 90),(R (R Z4376 u26 26) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1382,Z5393,Z1382,Z1382⟩,⟨Z2375,Z7275,Z2375,Z2375⟩,Z3210⟩,⟨⟨(R u70 Z717 70),Z4710,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5571 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),(R Z7710 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3420⟩,⟨⟨Z953,(R Z4837 u72 72),Z953,Z953⟩,⟨Z2029,(R (R Z5915 u34 34) u98 98),Z2029,Z2029⟩,(R u63 Z2824 63),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z982 24),(R Z4893 u72 72),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2049,(R (R Z6455 u34 34) u98 98),Z2049,Z2049⟩,Z2891⟩,⟨⟨(R u15 Z320 15),(R Z4044 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1174,Z5246,Z1174,Z1174⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z7118 u34 34) u98 98),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,(R Z3095 u44 44)⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4468,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R Z1469 u31 31),Z5436,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7425,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4770 u26 26) u72 72) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,(R Z5766 u100 100),Z1817,Z1817⟩,⟨(R u113 Z2636 113),(R (R Z7751 u34 34) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3813,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1011,Z5073,Z1011,Z1011⟩,⟨Z2107,(R (R Z6559 u34 34) u98 98),Z2107,Z2107⟩,(R u113 Z2943 113)⟩,⟨⟨(R u1 Z424 1),Z4232,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5312,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2340,Z7184,Z2340,Z2340⟩,(R u108 Z3117 108)⟩,⟨⟨(R u15 Z634 15),(R Z4584 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,(R (R (R Z5511 u26 26) u90 90) u100 100),Z1499,Z1499⟩,⟨(R u108 Z2499 108),(R (R Z7590 u34 34) u98 98),(R u108 Z2499 108),(R u108 Z2499 108)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4795 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1919 u102 102),Z5819,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2691,Z7820,Z2691,Z2691⟩,Z3593⟩⟩,⟨⟨⟨Z148,Z3866,Z148,Z148⟩,⟨Z1053,Z5183,Z1053,Z1053⟩,⟨Z2142,Z6767,Z2142,Z2142⟩,(R Z2990 u26 26)⟩,⟨⟨(R Z481 u12 12),(R (R Z4316 u26 26) u90 90),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1341,(R (R Z5333 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2358,Z7241,Z2358,Z2358⟩,Z3175⟩,⟨⟨(R Z697 u6 6),Z4672,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R (R Z5546 u26 26) u90 90) u100 100),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2532 113),Z7653,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3318⟩,⟨⟨(R Z914 u90 90),(R (R (R (R Z4816 u26 26) u72 72) u90 90) u100 100),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2006,Z5854,Z2006,Z2006⟩,(R u113 Z2745 113),Z3656⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3992 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1087 24),Z5220,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z2210 u44 44),(R (R Z6841 u34 34) u98 98),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u63 Z3037 63)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4400 u26 26) u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1392,Z5408,Z1392,Z1392⟩,⟨Z2381,(R Z7290 u118 118),Z2381,Z2381⟩,Z3219⟩,⟨⟨(R u15 Z730 15),Z4720,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5577 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2576 113),(R Z7730 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3462⟩,⟨⟨Z965,(R (R Z4862 u72 72) u100 100),Z965,Z965⟩,⟨(R u38 Z2033 38),(R (R Z5991 u34 34) u98 98),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u127 Z2837 127),Z3704⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29262 ok29262)
