import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s19936 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 9150449846254446313516) (lf 155659) (lf 155659)) (node (lf 96218744414351) (lf 909832139498405930) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553951430) (lf 7231970444888118886438) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3211601)) (node (node (lf 5301739535) (lf 954868679756480564) (lf 5301739535) (lf 5301739535)) (node (lf 103916399648923) (lf 1062960569982378058) (lf 103916399648923) (lf 103916399648923)) (node (lf 2007277) (lf 129757136912476) (lf 2007277) (lf 2007277)) (lf 8855193839290336739344)) (node (node (lf 8043618171440365453450) (lf 1008916280579260480) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14295834821) (lf 1098987168514752520) (lf 14295834821) (lf 14295834821)) (node (lf 66528305913909) (lf 909834882237677636) (lf 66528305913909) (lf 66528305913909)) (lf 774704901304713244)) (node (node (lf 100617059360903) (lf 1117024657305698416) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241689613) (lf 9003074034455920082956) (lf 6241689613) (lf 6241689613)) (lf 1958079) (lf 837761893560385576))) (node (node (node (lf 11074117765) (lf 1117015864433901612) (lf 11074117765) (lf 11074117765)) (node (lf 102266796662930) (lf 1826896) (lf 102266796662930) (lf 102266796662930)) (node (lf 138003542139083) (lf 111062620389426) (lf 138003542139083) (lf 138003542139083)) (lf 3342691)) (node (node (lf 10035389081661512728588) (lf 1080980466318344244) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 68723570860077) (lf 1099005865245966440) (lf 68723570860077) (lf 68723570860077)) (node (lf 13282196226605859799080) (lf 1044932977064869938) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 837748699420852240)) (node (node (lf 121508719730829) (lf 1008919579651063880) (lf 121508719730829) (lf 121508719730829)) (node (lf 57729259987013) (lf 8117306059743079727116) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528305946681) (lf 1044943972181082182) (lf 66528305946681) (lf 66528305946681)) (lf 1008901984511967260)) (node (node (lf 101716168335525) (lf 111063492804616) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535523123217) (lf 108862657576996) (lf 44535523123217) (lf 44535523123217)) (lf 3187075) (lf 1008908582387138600))) (node (node (node (lf 5033271307) (lf 7896107279136445759534) (lf 5033271307) (lf 5033271307)) (node (lf 93696104730989123407757334) (lf 945860937054306354) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820701) (lf 12617187388) (lf 6241820701) (lf 6241820701)) (lf 3424633)) (node (node (lf 1286291) (lf 7379562420672666271798) (lf 1286291) (lf 1286291)) (node (lf 864795044787617948) (lf 1098969576328445960) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 8389533805) (lf 1062950674377605176) (lf 8389533805) (lf 8389533805)) (lf 1008911879311458320)) (node (node (lf 1564827) (lf 9150566955237920948296) (lf 1564827) (lf 1564827)) (node (lf 57729796874249) (lf 9395961868) (lf 57729796874249) (lf 57729796874249)) (node (lf 8389615723) (lf 1098999263142838360) (lf 8389615723) (lf 8389615723)) (lf 1008908581581832220)) (node (node (lf 102266259734699) (lf 882810539720867852) (lf 102266259734699) (lf 102266259734699)) (node (lf 117661972979858) (lf 9002839860469435924516) (lf 117661972979858) (lf 117661972979858)) (lf 3178789) (lf 8855392010868080934952))) (node (node (node (lf 86321394720907) (lf 1116988373421981742) (lf 86321394720907) (lf 86321394720907)) (node (lf 66524279119913) (lf 909834883244310596) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843423) (lf 120959835799626) (lf 1843423) (lf 1843423)) (lf 95665833664558)) (node (node (lf 14429905047) (lf 123157517140022) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601592) (lf 846777889042399240) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13577380161132323242064) (lf 8707773033276978577468) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 1008923973939544080)) (node (node (lf 15101075617) (lf 1080987070099226708) (lf 15101075617) (lf 15101075617)) (node (lf 6241787979) (lf 7453367388276404027404) (lf 6241787979) (lf 6241787979)) (lf 1056863) (lf 123155772309532)) (node (node (lf 95119232770189) (lf 891817740586237988) (lf 95119232770189) (lf 95119232770189)) (node (lf 134705007206611) (lf 8560235096289913225252) (lf 134705007206611) (lf 134705007206611)) (lf 3350935) (lf 954857684640104492)))) (node (node (node (node (lf 1204357) (lf 9150485875051465343020) (lf 1204357) (lf 1204357)) (node (lf 1071961176664260774) (lf 1098983323848310826) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798001593970114710) (lf 1098969576328855590) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3424597)) (node (node (lf 11745239183) (lf 105561438289972) (lf 11745239183) (lf 11745239183)) (node (lf 7010609527555859234970) (lf 1044950569250971730) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2007205) (lf 134156257230956) (lf 2007205) (lf 2007205)) (lf 1008900884195016720)) (node (node (lf 85837127663781805736280076) (lf 7896161332227578953792) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821732469624815622) (lf 134148203872264) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13724936101522781667380) (lf 1044942872669454404) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 7600833263271384809500)) (node (node (lf 100066833784966) (lf 105012755791880) (lf 100066833784966) (lf 100066833784966)) (node (lf 100949364644900102929465358) (lf 7748380198661611896868) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8658067569) (lf 963862685005807656))) (node (node (node (lf 1105927) (lf 1116987273910353964) (lf 1105927) (lf 1105927)) (node (lf 33538661834789) (lf 14765514844) (lf 33538661834789) (lf 33538661834789)) (node (lf 9224371956933029675210) (lf 107764488110136) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3285391)) (node (node (lf 9731948684) (lf 1080981565829988404) (lf 9731948684) (lf 9731948684)) (node (lf 68723839311925) (lf 846766893925957640) (lf 68723839311925) (lf 68723839311925)) (node (lf 16712016073) (lf 7453331383668640809016) (lf 16712016073) (lf 16712016073)) (lf 954842291477315600)) (node (node (lf 778273) (lf 8043735289215570313288) (lf 778273) (lf 778273)) (node (lf 44535120453641) (lf 6936741460621285212172) (lf 44535120453641) (lf 44535120453641)) (node (lf 113643749955258445950812216) (lf 9003056051943247773766) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 819740897712701468)) (node (node (lf 101166412513444) (lf 120959097602056) (lf 101166412513444) (lf 101166412513444)) (node (lf 7583965201) (lf 120957285662756) (lf 7583965201) (lf 7583965201)) (lf 3350935) (lf 8855301938875533361192))) (node (node (node (lf 13624254603) (lf 8855392014166615818286) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651925142) (lf 1098983324385181746) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890977949) (lf 134153036005436) (lf 123709890977949) (lf 123709890977949)) (lf 3187075)) (node (node (lf 1745029) (lf 864791192335286326) (lf 1745029) (lf 1745029)) (node (lf 103916332482716) (lf 13153894408) (lf 103916332482716) (lf 103916332482716)) (node (lf 16175177901) (lf 8707908139066776682552) (lf 16175177901) (lf 16175177901)) (lf 7896107262643771342864)) (node (node (lf 8191210140627507527822) (lf 9150666034429723279432) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13490503876) (lf 134149814779916) (lf 13490503876) (lf 13490503876)) (node (lf 68727329366109) (lf 9003074078436385194076) (lf 68727329366109) (lf 68727329366109)) (lf 864776898684125212)) (node (node (lf 1417261) (lf 945832893937762316) (lf 1417261) (lf 1417261)) (node (lf 51133264076883) (lf 8560136017098110894116) (lf 51133264076883) (lf 51133264076883)) (lf 3326245) (lf 8855401018067335692328))) (node (node (node (lf 95117487743109) (lf 954863182198259764) (lf 95117487743109) (lf 95117487743109)) (node (lf 136902151184567) (lf 1044942872669577284) (lf 136902151184567) (lf 136902151184567)) (node (lf 141302345474209) (lf 720976) (lf 141302345474209) (lf 141302345474209)) (lf 109959484866627)) (node (node (lf 1946378259) (lf 1008911882130030650) (lf 1946378259) (lf 1946378259)) (node (lf 869299194305118368) (lf 990895278289027080) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1153054011731837160) (lf 1098981670956695612) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 1117015862554853392)) (node (node (lf 417827) (lf 1080980467123880020) (lf 417827) (lf 417827)) (node (lf 7315480645) (lf 8707745985290935238668) (lf 7315480645) (lf 7315480645)) (lf 974959) (lf 7084324435803647606824)) (node (node (lf 130303739125901) (lf 945846088077295652) (lf 130303739125901) (lf 130303739125901)) (node (lf 16443416787) (lf 9003001990056021557284) (lf 16443416787) (lf 16443416787)) (lf 3473729) (lf 94566321913900)))) (node (node (node (node (lf 80273610948740) (lf 9150539918246993887276) (lf 80273610948740) (lf 80273610948740)) (node (lf 1466419) (lf 13154902084) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 103365502009386) (lf 66526426865737) (lf 66526426865737)) (lf 3277145)) (node (node (lf 11745222791) (lf 1080973869248479284) (lf 11745222791) (lf 11745222791)) (node (lf 1548349) (lf 127556167467096) (lf 1548349) (lf 1548349)) (node (lf 7047274535) (lf 846774591849726002) (lf 7047274535) (lf 7047274535)) (lf 7084333429808762830864)) (node (node (lf 12684861595) (lf 1008923977160769600) (lf 12684861595) (lf 12684861595)) (node (lf 118211393151111) (lf 1062977062656868360) (lf 118211393151111) (lf 118211393151111)) (node (lf 8121147447) (lf 8117513256112264724548) (lf 8121147447) (lf 8121147447)) (lf 1008900885000323100)) (node (node (lf 22542605918217) (lf 105014769303560) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532684431) (lf 6936741473815424745508) (lf 131405532684431) (lf 131405532684431)) (lf 8657969217) (lf 1116985074618105896))) (node (node (node (lf 13355835527) (lf 1116988373152989230) (lf 13355835527) (lf 13355835527)) (node (lf 64325524332597) (lf 15839256684) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956382669815962) (lf 120958627840056) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3482023)) (node (node (lf 5570453523) (lf 1080983764853276724) (lf 5570453523) (lf 5570453523)) (node (lf 33538661785629) (lf 90165859352584) (lf 33538661785629) (lf 33538661785629)) (node (lf 136905372803241) (lf 8117414170323392626744) (lf 136905372803241) (lf 136905372803241)) (lf 1080943082922737680)) (node (node (lf 188431) (lf 954873080487510088) (lf 188431) (lf 188431)) (node (lf 48933703852101) (lf 8707628891700623392780) (lf 48933703852101) (lf 48933703852101)) (node (lf 136905641238713) (lf 9003002010946742485066) (lf 136905641238713) (lf 136905641238713)) (lf 927827290380206108)) (node (node (lf 127555698237604) (lf 129749620613128) (lf 127555698237604) (lf 127555698237604)) (node (lf 50033618231379) (lf 6789203550022498926628) (lf 50033618231379) (lf 50033618231379)) (lf 3326217) (lf 7822320299542938452008))) (node (node (node (lf 13624369291) (lf 963865986091106350) (lf 13624369291) (lf 13624369291)) (node (lf 35737953558581) (lf 882810542942093372) (lf 35737953558581) (lf 35737953558581)) (node (lf 1008927827197329564) (lf 120959433146436) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3506557)) (node (node (lf 5838921751) (lf 9150485880549023481910) (lf 5838921751) (lf 5838921751)) (node (lf 516151) (lf 15570108424) (lf 516151) (lf 516151)) (node (lf 7449731119) (lf 882808886426894396) (lf 7449731119) (lf 7449731119)) (lf 9150485859658302554128)) (node (node (lf 1319069) (lf 8043744299713359953998) (lf 1319069) (lf 1319069)) (node (lf 1663051) (lf 9002839847275296391180) (lf 1663051) (lf 1663051)) (lf 114852675792889672658419804) (lf 900805695703154716)) (node (node (lf 33538124898317) (lf 1062954524816015372) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327672045651) (lf 882795692287361060) (lf 64327672045651) (lf 64327672045651)) (lf 3162419) (lf 123156577615912))) (node (node (node (lf 702640716170477700) (lf 100063880069172) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12953526441) (lf 945864786217418822) (lf 12953526441) (lf 12953526441)) (node (lf 1153045214564941984) (lf 16375513168) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 7084252365015470014480)) (node (node (lf 10537361547) (lf 8855337977568157040698) (lf 10537361547) (lf 10537361547)) (node (lf 1153027620231119008) (lf 107758045659144) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 140753663541480) (lf 1098981670956761148) (lf 140753663541480) (lf 140753663541480)) (lf 6420223628153316507676)) (node (node (lf 10773132748219717271556) (lf 1117015867252473942) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7315480589) (lf 8707773006888699510796) (lf 7315480589) (lf 7315480589)) (lf 2105567) (lf 8855211866882985787432)) (node (node (lf 130304812884109) (lf 1044940127917113380) (lf 130304812884109) (lf 130304812884109)) (node (lf 16443416773) (lf 103365233573926) (lf 16443416773) (lf 16443416773)) (lf 3178821) (lf 819749698503360556)))) (node (node (node (node (lf 2483134469) (lf 1008926174841880620) (lf 2483134469) (lf 2483134469)) (node (lf 102266796662930) (lf 13556768842) (lf 102266796662930) (lf 102266796662930)) (node (lf 51133398278219) (lf 8707709972986590625834) (lf 51133398278219) (lf 51133398278219)) (lf 3514795)) (node (node (lf 1187857) (lf 1080977167783411764) (lf 1187857) (lf 1187857)) (node (lf 68723839311931) (lf 1044956066809110620) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642281) (lf 891810588660383794) (lf 66528037642281) (lf 66528037642281)) (lf 8855220860888101011472)) (node (node (lf 14832378013) (lf 123158188228672) (lf 14832378013) (lf 14832378013)) (node (lf 117661570228358) (lf 6936714439023520940044) (lf 117661570228358) (lf 117661570228358)) (node (lf 16577650871) (lf 1098986069003272260) (lf 16577650871) (lf 16577650871)) (lf 783712100559470620)) (node (node (lf 31338833158153) (lf 103360468844552) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092016033906830) (lf 97867541135396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17248952545) (lf 1008906383363850280))) (node (node (node (lf 891803995751956615) (lf 7822284274044454305838) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11363716799950966136868) (lf 860290894866645042) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8389369947) (lf 107764756545596) (lf 8389369947) (lf 8389369947)) (lf 3195253)) (node (node (lf 1728659) (lf 15033401396) (lf 1728659) (lf 1728659)) (node (lf 106115557187757) (lf 11140382728) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315742795) (lf 8117450199120411656248) (lf 7315742795) (lf 7315742795)) (lf 1008906381753237520)) (node (node (lf 1319055) (lf 9150548940839411433544) (lf 1319055) (lf 1319055)) (node (lf 48933166948361) (lf 107761535320076) (lf 48933166948361) (lf 48933166948361)) (node (lf 1121531563521933496) (lf 1098999263142838352) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1080949679992504348)) (node (node (lf 96218878664843) (lf 860280996711710732) (lf 96218878664843) (lf 96218878664843)) (node (lf 120410953392339) (lf 9002812838871671652388) (lf 120410953392339) (lf 120410953392339)) (lf 3440925) (lf 900812292772921384))) (node (node (node (lf 24740957921293) (lf 1117015864568119342) (lf 24740957921293) (lf 24740957921293)) (node (lf 66524816023607) (lf 1062954528037240892) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 13288210502) (lf 1826911) (lf 1826911)) (lf 94566322036780)) (node (node (lf 1761431) (lf 9150539923744552026166) (lf 1761431) (lf 1761431)) (node (lf 1564855) (lf 97861903990792) (lf 1564855) (lf 1564855)) (node (lf 1974385) (lf 8707746011679214305340) (lf 1974385) (lf 1974385)) (lf 8855391997673941401616)) (node (node (lf 1581217) (lf 1008923978502946900) (lf 1581217) (lf 1581217)) (node (lf 13826089098) (lf 846753701665669132) (lf 13826089098) (lf 13826089098)) (lf 114852675792886373586534460) (lf 1008923974744850460)) (node (node (lf 59927477723173) (lf 12819136548) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327403610181) (lf 8117477209723059650596) (lf 64327403610181) (lf 64327403610181)) (lf 3424567) (lf 819749693805723692))) (node (node (node (lf 774704907479523460) (lf 123157785034804) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 33539064487979) (lf 1098987173548294214) (lf 33539064487979) (lf 33539064487979)) (node (lf 1941737) (lf 15570108504) (lf 1941737) (lf 1941737)) (lf 756683905725431824)) (node (node (lf 14698111123) (lf 1080987068354396218) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 108857020432392) (lf 680003) (lf 680003)) (node (lf 7718199347) (lf 891820483728162884) (lf 7718199347) (lf 7718199347)) (lf 1008898685977034780)) (node (node (lf 1368103) (lf 123159933059162) (lf 1368103) (lf 1368103)) (node (lf 7315628113) (lf 1062926485121859596) (lf 7315628113) (lf 7315628113)) (lf 2056383) (lf 1008901985317273640)) (node (node (lf 1062952877763674252) (lf 12819152934) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 103367511432038939215052822) (lf 120957419880486) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3342661) (lf 837764097012875308))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864785694777147436) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384971431) (lf 105014769680426) (lf 131403384971431) (lf 131403384971431)) (node (lf 999917328870719638) (lf 8560136018197622521894) (lf 999917328870719638) (lf 999917328870719638)) (lf 3162451)) (node (node (lf 5301985295) (lf 123158187737140) (lf 5301985295) (lf 5301985295)) (node (lf 138001394393267) (lf 120959097602128) (lf 138001394393267) (lf 138001394393267)) (node (lf 1941701) (lf 134155183489116) (lf 1941701) (lf 1941701)) (lf 9150341744470226436112)) (node (node (lf 1286173) (lf 8855337980866691924032) (lf 1286173) (lf 1286173)) (node (lf 116561655931012) (lf 5906235400) (lf 116561655931012) (lf 116561655931012)) (node (lf 68727329169461) (lf 8117477227315245695044) (lf 68727329169461) (lf 68727329169461)) (lf 6715389547731715719196)) (node (node (lf 819750800968704134) (lf 105015977697340) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7315431437) (lf 91270471270436) (lf 7315431437) (lf 7315431437)) (lf 9445859000902036996286) (lf 864783491727261736))) (node (node (node (lf 13221601413) (lf 123156846051372) (lf 13221601413) (lf 13221601413)) (node (lf 33538930286643) (lf 14093639762) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510733373595) (lf 11946033202) (lf 121510733373595) (lf 121510733373595)) (lf 3178857)) (node (node (lf 10035389081661512712200) (lf 1117009263874179124) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 68723570860061) (lf 1099008064269221996) (lf 68723570860061) (lf 68723570860061)) (node (lf 16712081641) (lf 9003001997752602951730) (lf 16712081641) (lf 16712081641)) (lf 864770297587728400)) (node (node (lf 8117414157133615939724) (lf 8855365006862502707272) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 40136939708425) (lf 8707601870102859120652) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500640313) (lf 1044943972181147718) (lf 66527500640313) (lf 66527500640313)) (lf 8855220867485170778140)) (node (node (lf 128104447402149) (lf 115461539381256) (lf 128104447402149) (lf 128104447402149)) (node (lf 62127843434513) (lf 111061680865316) (lf 62127843434513) (lf 62127843434513)) (lf 3219847) (lf 8855274917277769089064))) (node (node (node (lf 9597722763) (lf 900815591307804718) (lf 9597722763) (lf 9597722763)) (node (lf 101717107957927) (lf 105015306551346) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718556701) (lf 120958896275516) (lf 68725718556701) (lf 68725718556701)) (lf 3449251)) (node (node (lf 1745043) (lf 7822284278442500816950) (lf 1745043) (lf 1745043)) (node (lf 105565801365676) (lf 11945787400) (lf 105565801365676) (lf 105565801365676)) (node (lf 68727060930605) (lf 1098979471933505592) (lf 68727060930605) (lf 68727060930605)) (lf 9150449830861283524624)) (node (node (lf 1237135) (lf 1080987069293920328) (lf 1237135) (lf 1237135)) (node (lf 57730333745161) (lf 120955675049996) (lf 57730333745161) (lf 57730333745161)) (node (lf 8389615707) (lf 1062977062656868440) (lf 8389615707) (lf 8389615707)) (lf 837755300919853084)) (node (node (lf 95669055742090) (lf 882782499154460684) (lf 95669055742090) (lf 95669055742090)) (node (lf 119860996235410) (lf 846766895268331556) (lf 119860996235410) (lf 119860996235410)) (lf 3195173) (lf 9150539916047970631720))) (node (node (node (lf 95117487743115) (lf 837769590141796404) (lf 95117487743115) (lf 95117487743115)) (node (lf 66524816023593) (lf 107758515585092) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827035) (lf 129755928952906) (lf 1827035) (lf 1827035)) (lf 136347495333923)) (node (node (lf 1515671) (lf 1116992771468492854) (lf 1515671) (lf 1515671)) (node (lf 96718788228421268288241696) (lf 1098979471933243400) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13577380161132323209296) (lf 9002920938456868274236) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 1008926172962832400)) (node (node (lf 303139) (lf 1117015867118256212) (lf 303139) (lf 303139)) (node (lf 7315529803) (lf 882782498147827724) (lf 7315529803) (lf 7315529803)) (lf 1007735) (lf 774711498374479912)) (node (node (lf 130303739125925) (lf 909832139095752740) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832804051) (lf 1044925280483475492) (lf 14832804051) (lf 14832804051)) (lf 3375425) (lf 123156845461548)))) (node (node (node (node (lf 1138823) (lf 900814491796176940) (lf 1138823) (lf 1138823)) (node (lf 1071961176664260750) (lf 12819251250) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106603593) (lf 8707908129171172032550) (lf 48934106603593) (lf 48934106603593)) (lf 3424599)) (node (node (lf 13892722831) (lf 954873077803057204) (lf 13892722831) (lf 13892722831)) (node (lf 9224227824150620029082) (lf 1062964968028889170) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1613989) (lf 6936804531906789441586) (lf 1613989) (lf 1613989)) (lf 8855211853688846254096)) (node (node (lf 10478164998020038606860) (lf 1008922877649125440) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 118211393167559) (lf 127550328864776) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712114389) (lf 1062957271447371844) (lf 16712114389) (lf 16712114389)) (lf 7822194192156302082076)) (node (node (lf 100067236438150) (lf 76972189384712) (lf 100067236438150) (lf 100067236438150)) (node (lf 131405532717255) (lf 8707610890496253411364) (lf 131405532717255) (lf 131405532717255)) (lf 8658067521) (lf 981877083783725096))) (node (node (node (lf 2617319431) (lf 864786790262145070) (lf 2617319431) (lf 2617319431)) (node (lf 64325524299827) (lf 14967079004) (lf 64325524299827) (lf 64325524299827)) (node (lf 8191345281055680184474) (lf 111063023042616) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3375473)) (node (node (lf 87970662170764) (lf 1117010363385823284) (lf 87970662170764) (lf 87970662170764)) (node (lf 35738221912093) (lf 891802890870751240) (lf 35738221912093) (lf 35738221912093)) (node (lf 16712016041) (lf 846777890384609336) (lf 16712016041) (lf 16712016041)) (lf 963849490866274320)) (node (node (lf 221207) (lf 1008922878185996360) (lf 221207) (lf 221207)) (node (lf 57730333745223) (lf 7231889365801174908940) (lf 57730333745223) (lf 57730333745223)) (node (lf 113643491687329514818043960) (lf 1062960569982255178) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 837755296490618908)) (node (node (lf 127554691580068) (lf 127556167467016) (lf 127554691580068) (lf 127554691580068)) (node (lf 62127843385361) (lf 127554355527716) (lf 62127843385361) (lf 62127843385361)) (lf 3178761) (lf 9150449844055423057960))) (node (node (node (lf 11476787339) (lf 9150539919346505515054) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651826838) (lf 105015709204536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733455517) (lf 111063828348996) (lf 121510733455517) (lf 121510733455517)) (lf 3219847)) (node (node (lf 116558702723204) (lf 7822320307239519846454) (lf 116558702723204) (lf 116558702723204)) (node (lf 105565801250972) (lf 655368) (lf 105565801250972) (lf 105565801250972)) (node (lf 16108069036) (lf 9003056044246666379320) (lf 16108069036) (lf 16108069036)) (lf 8043681215233716191248)) (node (node (lf 2214830097) (lf 1080973870054113352) (lf 2214830097) (lf 2214830097)) (node (lf 127556839325892) (lf 7231952416195958210572) (lf 127556839325892) (lf 127556839325892)) (node (lf 68727329366077) (lf 9003074085033454960744) (lf 68727329366077) (lf 68727329366077)) (lf 7822320292945868685340)) (node (node (lf 33538124898341) (lf 76972190007308) (lf 33538124898341) (lf 33538124898341)) (node (lf 48933972369477) (lf 8707709969688055742500) (lf 48933972369477) (lf 48933972369477)) (lf 3326247) (lf 8855419032465845207080))) (node (node (node (lf 95118293082253) (lf 123157516566580) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639145) (lf 1062957277017636932) (lf 12416639145) (lf 12416639145)) (node (lf 140752589668572) (lf 14764703824) (lf 140752589668572) (lf 140752589668572)) (lf 6346382602065745772560)) (node (node (lf 3959660571) (lf 864793391358541882) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620231151800) (lf 1044938474622779400) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153054011731837160) (lf 990895278289256508) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 123154967003152)) (node (node (lf 1351717) (lf 1008926177660452950) (lf 1351717) (lf 1351717)) (node (lf 5033730061) (lf 9002893890470824935436) (lf 5033730061) (lf 5033730061)) (lf 2105595) (lf 7379472340983537303592)) (node (node (lf 103915460010125) (lf 105014367027236) (lf 103915460010125) (lf 103915460010125)) (node (lf 134705007206597) (lf 8707908128071660404772) (lf 134705007206597) (lf 134705007206597)) (lf 3506497) (lf 7084369473998944649260)))) (node (node (node (node (lf 872488965) (lf 954857687324721196) (lf 872488965) (lf 872488965)) (node (lf 32439284441139) (lf 13154115652) (lf 32439284441139) (lf 32439284441139)) (node (lf 12691900403601495457864) (lf 11409162282) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3391835)) (node (node (lf 13892706439) (lf 1117002666804314164) (lf 13892706439) (lf 13892706439)) (node (lf 35738222026805) (lf 127550328922200) (lf 35738222026805) (lf 35738222026805)) (node (lf 1908841) (lf 8117414167024857743410) (lf 1908841) (lf 1908841)) (lf 7379481334988652527632)) (node (node (lf 14832345243) (lf 9150548936441364922432) (lf 14832345243) (lf 14832345243)) (node (lf 963883583378350214) (lf 1099005860212703240) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7986667575) (lf 9002956971651933814852) (lf 7986667575) (lf 7986667575)) (lf 8855211860285916020764)) (node (node (lf 57727112241189) (lf 1564680) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071978770998051014) (lf 7231889378995314442276) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 17249018097) (lf 92367298658344))) (node (node (node (lf 11208417415) (lf 95665833541678) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864357) (lf 15838576735) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810525) (lf 127555697705016) (lf 1810525) (lf 1810525)) (lf 3506545)) (node (node (lf 1237139) (lf 1117012562409111604) (lf 1237139) (lf 1237139)) (node (lf 68723570810925) (lf 1044925280483049480) (lf 68723570810925) (lf 68723570810925)) (node (lf 132506789159081) (lf 8560136028093227171896) (lf 132506789159081) (lf 132506789159081)) (lf 1116971880478572560)) (node (node (lf 86441664369572614215221262) (lf 8043744296414825070664) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729796874309) (lf 97865930522636) (lf 57729796874309) (lf 57729796874309)) (node (lf 1153058410315284712) (lf 120952453791824) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 954848888547082268)) (node (node (lf 1400875) (lf 134153237331976) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 6936777502612443775012) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 3490065) (lf 1008916278968647720))) (node (node (node (lf 13624500363) (lf 8855419035764380090414) (lf 13624500363) (lf 13624500363)) (node (lf 31339772813353) (lf 909830485197799484) (lf 31339772813353) (lf 31339772813353)) (node (lf 123160135155868) (lf 127556503011396) (lf 123160135155868) (lf 123160135155868)) (lf 3539325)) (node (node (lf 1237139) (lf 900819989354315830) (lf 1237139) (lf 1237139)) (node (lf 516143) (lf 15838576648) (lf 516143) (lf 516143)) (node (lf 16175194319) (lf 882808886963765308) (lf 16175194319) (lf 16175194319)) (lf 900799098633388048)) (node (node (lf 12953329821) (lf 1008923978100293710) (lf 12953329821) (lf 12953329821)) (node (lf 6107553867) (lf 7231970430594467725324) (lf 6107553867) (lf 6107553867)) (lf 114852675792889672658288700) (lf 1008922875233206300)) (node (node (lf 59927477723179) (lf 1062926485121916940) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135158341) (lf 8117450188125295378468) (lf 64327135158341) (lf 64327135158341)) (lf 3375413) (lf 9150666016837537234984))) (node (node (node (lf 774698310208405636) (lf 864793387331960884) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16711688377) (lf 108864469663814) (lf 16711688377) (lf 16711688377)) (node (lf 140752589668512) (lf 129756465823826) (lf 140752589668512) (lf 140752589668512)) (lf 1008892088101863440)) (node (node (lf 12550643867) (lf 900822188377571386) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 1044942872669356040) (lf 565315) (lf 565315)) (node (lf 140753663525096) (lf 8560280145480326545468) (lf 140753663525096) (lf 140753663525096)) (lf 756690502795198492)) (node (node (lf 10773132750418740527108) (lf 123159664623702) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6241787973) (lf 76971720179724) (lf 6241787973) (lf 6241787973)) (lf 2105535) (lf 9150359772062875484200)) (node (node (lf 846771849111306380) (lf 1062954526426628132) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098999269653364932) (lf 107763280150566) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3195205) (lf 7084387488397454164012)))) (node (node (node (node (lf 4630618117) (lf 8855419034664868462636) (lf 4630618117) (lf 4630618117)) (node (lf 12483739827) (lf 14966931530) (lf 12483739827) (lf 12483739827)) (node (lf 104576584825608357357961290) (lf 101167015591986) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162467)) (node (node (lf 44531361898505) (lf 1117005965339246644) (lf 44531361898505) (lf 44531361898505)) (node (lf 33539064504365) (lf 1062970465587028060) (lf 33539064504365) (lf 33539064504365)) (node (lf 62129453998121) (lf 8560181060790966075442) (lf 62129453998121) (lf 62129453998121)) (lf 9150368766067990708240)) (node (node (lf 12684861581) (lf 1080969472007602240) (lf 12684861581) (lf 12684861581)) (node (lf 1646665) (lf 7231862344203410636812) (lf 1646665) (lf 1646665)) (node (lf 2039929) (lf 8707854102468317904964) (lf 2039929) (lf 2039929)) (lf 7084333436405832597532)) (node (node (lf 57728185999397) (lf 107764957872136) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436465225) (lf 101166076067876) (lf 5436465225) (lf 5436465225)) (lf 17248952513) (lf 8855256902879259574312))) (node (node (node (lf 40134926016521) (lf 8855301942174068244526) (lf 40134926016521) (lf 40134926016521)) (node (lf 1499191) (lf 846774592856358962) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 108864268189756) (lf 6241869853) (lf 6241869853)) (lf 3277173)) (node (node (lf 12013723795) (lf 1117024657037197364) (lf 12013723795) (lf 12013723795)) (node (lf 106115557187741) (lf 846767993437601800) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315742763) (lf 8707746009480191049784) (lf 7315742763) (lf 7315742763)) (lf 9150404794865009737744)) (node (node (lf 1564833) (lf 963880279742267464) (lf 1564833) (lf 1564833)) (node (lf 57729259970569) (lf 111060070252556) (lf 57729259970569) (lf 57729259970569)) (node (lf 1153058410315186360) (lf 990907372917162066) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 1116978477548339228)) (node (node (lf 102815948431499) (lf 12818939916) (lf 102815948431499) (lf 102815948431499)) (node (lf 120410819158163) (lf 6936804524210208047140) (lf 120410819158163) (lf 120410819158163)) (lf 3490077) (lf 1008919577503580200))) (node (node (node (lf 1946296333) (lf 123156980269102) (lf 1946296333) (lf 1946296333)) (node (lf 66524279136297) (lf 1062952873400983612) (lf 66524279136297) (lf 66524279136297)) (node (lf 778331) (lf 134153707094086) (lf 778331) (lf 778331)) (lf 123156979630115)) (node (node (lf 12282159251) (lf 1008923976489680950) (lf 12282159251) (lf 12282159251)) (node (lf 1564847) (lf 97862440861704) (lf 1564847) (lf 1564847)) (node (lf 62129722695761) (lf 9002893916859104002108) (lf 62129722695761) (lf 62129722695761)) (lf 9150539902853831098384)) (node (node (lf 1843361) (lf 8855401042256591503444) (lf 1843361) (lf 1843361)) (node (lf 14631395466) (lf 8117414146134136815628) (lf 14631395466) (lf 14631395466)) (lf 1056891) (lf 1008926173768138780)) (node (node (lf 59926403915789) (lf 860285396368900132) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672045637) (lf 90165859713060) (lf 64327672045637) (lf 64327672045637)) (lf 3506487) (lf 837764092583641132))) (node (node (node (lf 1140973579) (lf 1116994970222805044) (lf 1140973579) (lf 1140973579)) (node (lf 94905178124558541550665754) (lf 111057050468426) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2007273) (lf 15838576728) (lf 2007273) (lf 2007273)) (lf 7379454313390888255504)) (node (node (lf 12550627467) (lf 123157785575482) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 108857557303304) (lf 1613893) (lf 1613893)) (node (lf 2007157) (lf 891820484265033796) (lf 2007157) (lf 2007157)) (lf 8855193845887406506012)) (node (node (lf 88859811120682653817520134) (lf 1117024664016584816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241787917) (lf 1098955282677694476) (lf 6241787917) (lf 6241787917)) (lf 2023663) (lf 9150368779262130241576)) (node (node (lf 1062952877763625100) (lf 12819185706) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 103367511432038389123694614) (lf 127554489745446) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3162439) (lf 7379562415175108132908))))) (node (node (node (node (node (lf 1106053) (lf 1008916279237083180) (lf 1106053) (lf 1106053)) (node (lf 131403384971407) (lf 1044940128319766570) (lf 131403384971407) (lf 131403384971407)) (node (lf 1108007568553951382) (lf 9002893904764476096550) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3277139)) (node (node (lf 9731956875) (lf 1080969471201902644) (lf 9731956875) (lf 9731956875)) (node (lf 103916399583387) (lf 115455096979538) (lf 103916399583387) (lf 103916399583387)) (node (lf 1941669) (lf 129757942218856) (lf 1941669) (lf 1941669)) (lf 774698304234946576)) (node (node (lf 10478020867438799962124) (lf 9150485886046581620800) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1630279) (lf 127550328799240) (lf 1630279) (lf 1630279)) (node (lf 13724936103172250681428) (lf 8707773037675025088580) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 7084324429206577840156)) (node (node (lf 100067236446375) (lf 107764958093380) (lf 100067236446375) (lf 100067236446375)) (node (lf 7315628045) (lf 6936723459416915230756) (lf 7315628045) (lf 7315628045)) (lf 2105473) (lf 900812289283096616))) (node (node (node (lf 1351813) (lf 9150666019036560490540) (lf 1351813) (lf 1351813)) (node (lf 31339638579237) (lf 1564760) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003407855819) (lf 134152364916786) (lf 138003407855819) (lf 138003407855819)) (lf 3211625)) (node (node (lf 87970662170764) (lf 116556554731572) (lf 87970662170764) (lf 87970662170764)) (node (lf 35738221977645) (lf 9395339272) (lf 35738221977645) (lf 35738221977645)) (node (lf 16175145161) (lf 9003056040948131495986) (lf 16175145161) (lf 16175145161)) (lf 900799095143563280)) (node (node (lf 270363) (lf 927851482723237960) (lf 270363) (lf 270363)) (node (lf 48933703852103) (lf 91268860657676) (lf 48933703852103) (lf 48933703852103)) (node (lf 113643749955258445950943320) (lf 1062958370959065158) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 9150368772665060474908)) (node (node (lf 128105521160359) (lf 12818513928) (lf 128105521160359) (lf 128105521160359)) (node (lf 7583965257) (lf 11006509092) (lf 7583965257) (lf 7583965257)) (lf 3260675) (lf 7379562412976084877352))) (node (node (node (lf 10403029131) (lf 7896161322331974303790) (lf 10403029131) (lf 10403029131)) (node (lf 7010591510958326464662) (lf 1044940128856637490) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369885) (lf 127555966140476) (lf 8389369885) (lf 8389369885)) (lf 3473785)) (node (node (lf 1286277) (lf 1008911881861595190) (lf 1286277) (lf 1286277)) (node (lf 105565801365660) (lf 12348489736) (lf 105565801365660) (lf 105565801365660)) (node (lf 7584194605) (lf 8707854095871248138296) (lf 7584194605) (lf 7584194605)) (lf 864770301614358544)) (node (node (lf 1564823) (lf 1117015866312949832) (lf 1564823) (lf 1564823)) (node (lf 128106595147973) (lf 127552744914956) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389615675) (lf 1099005860212703320) (lf 8389615675) (lf 8389615675)) (lf 7379562406379015110684)) (node (node (lf 102266125508746) (lf 909832137485139980) (lf 102266125508746) (lf 102266125508746)) (node (lf 119861130453138) (lf 846766895805202468) (lf 119861130453138) (lf 119861130453138)) (lf 3260709) (lf 954855488301465640))) (node (node (node (lf 95118293049483) (lf 864791188308672564) (lf 95118293049483) (lf 95118293049483)) (node (lf 106115288719529) (lf 990899676537126980) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827031) (lf 134153975529546) (lf 1827031) (lf 1827031)) (lf 136347495456820)) (node (node (lf 1515681) (lf 7379562422871689527354) (lf 1515681) (lf 1515681)) (node (lf 11806492703664705601568) (lf 882808885621522440) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13577380161132188991568) (lf 990895278289190972) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 8855419019271705673744)) (node (node (lf 319523) (lf 123159530405972) (lf 319523) (lf 319523)) (node (lf 5436432397) (lf 882782498684698636) (lf 5436432397) (lf 5436432397)) (lf 1007727) (lf 6715389554328785485864)) (node (node (lf 103915460059277) (lf 909817291058266148) (lf 103915460059277) (lf 103915460059277)) (node (lf 134704470319301) (lf 1062939679261392932) (lf 134704470319301) (lf 134704470319301)) (lf 3408193) (lf 1080958476085526572)))) (node (node (node (node (lf 1204359) (lf 1008922876306948140) (lf 1204359) (lf 1204359)) (node (lf 1071961176664227982) (lf 12819300408) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 66526426882133) (lf 9003056034351061729318) (lf 66526426882133) (lf 66526426882133)) (lf 3178841)) (node (node (lf 11745222795) (lf 963880277192015924) (lf 11745222795) (lf 11745222795)) (node (lf 9224227824150619963546) (lf 1098993770618060882) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1099008067021340836) (lf 828760193340211250) (lf 1099008067021340836) (lf 1099008067021340836)) (lf 774698309066784784)) (node (node (lf 10478164998020239958028) (lf 8855392024062220468288) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 113812943986823) (lf 129749620555784) (lf 113812943986823) (lf 113812943986823)) (node (lf 16645005524) (lf 1098986069003206724) (lf 16645005524) (lf 16645005524)) (lf 7895981168451274506268)) (node (node (lf 1384489) (lf 105014366601224) (lf 1384489) (lf 1384489)) (node (lf 113813078204559) (lf 9002758795676143108132) (lf 113813078204559) (lf 113813078204559)) (lf 8658034801) (lf 123156577026088))) (node (node (node (lf 4764803079) (lf 900815587817979950) (lf 4764803079) (lf 4764803079)) (node (lf 64324987412517) (lf 15570821224) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029675162) (lf 12348686392) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408241)) (node (node (lf 10738606222) (lf 117656066375732) (lf 10738606222) (lf 10738606222)) (node (lf 68723839311917) (lf 90165322481672) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638012073) (lf 7748479288848530505784) (lf 15638012073) (lf 15638012073)) (lf 981863889644191760)) (node (node (lf 221199) (lf 8855392028460266979400) (lf 221199) (lf 221199)) (node (lf 48933166964745) (lf 7453250294686092181516) (lf 48933166964745) (lf 48933166964745)) (node (lf 113643749955258445145505848) (lf 1098989367538155594) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 864776894657495068)) (node (node (lf 1044936279962468516) (lf 127550328922120) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12396716465226540187664) (lf 129753378816036) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3211529) (lf 864783495753891880))) (node (node (node (lf 13624270987) (lf 954858786836348974) (lf 13624270987) (lf 13624270987)) (node (lf 9076653868811560468630) (lf 1044940129259290680) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890928797) (lf 13153992772) (lf 123709890928797) (lf 123709890928797)) (lf 3391869)) (node (node (lf 1237015) (lf 1008916279908171830) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 720904) (lf 532543) (lf 532543)) (node (lf 7584211023) (lf 9003074058645175894072) (lf 7584211023) (lf 7584211023)) (lf 1008916277358034960)) (node (node (lf 4362346525) (lf 1117002667073142856) (lf 4362346525) (lf 4362346525)) (node (lf 15570903238) (lf 8117396131735627300876) (lf 15570903238) (lf 15570903238)) (lf 68727329235005) (lf 1008916278163341340)) (node (node (lf 24741897609229) (lf 990868890211549196) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327403610195) (lf 9002857874867945439268) (lf 64327403610195) (lf 64327403610195)) (lf 3162411) (lf 1080987067146436648))) (node (node (node (lf 95118293049477) (lf 1080963973643681844) (lf 95118293049477) (lf 95118293049477)) (node (lf 136901614297257) (lf 1062957271447494724) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709958095008) (lf 15570108496) (lf 123709958095008) (lf 123709958095008)) (lf 6420169578360718196752)) (node (node (lf 6107144219) (lf 7822320309438543102010) (lf 6107144219) (lf 6107144219)) (node (lf 9445602264933595545760) (lf 891820483057057800) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507124990184) (lf 1044938474623008828) (lf 132507124990184) (lf 132507124990184)) (lf 1080943083728535568)) (node (node (lf 10773132750418941878306) (lf 8855419057754612645974) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 7315628107) (lf 909804095912099852) (lf 7315628107) (lf 7315628107)) (lf 2105591) (lf 7895981175048344272936)) (node (node (lf 130304812884133) (lf 990896932388569124) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832804037) (lf 9003056033251550101540) (lf 14832804037) (lf 14832804037)) (lf 3522881) (lf 1008906383632285740)))) (node (node (node (node (lf 2483101701) (lf 1008923975818592300) (lf 2483101701) (lf 2483101701)) (node (lf 30240126951443) (lf 13289119814) (lf 30240126951443) (lf 30240126951443)) (node (lf 12691900403601495457864) (lf 129753781469226) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3490139)) (node (node (lf 13892968591) (lf 109959484866612) (lf 13892968591) (lf 13892968591)) (node (lf 35738222026797) (lf 129749620613208) (lf 35738222026797) (lf 35738222026797)) (node (lf 62129454243881) (lf 9002857882564526833714) (lf 62129454243881) (lf 62129454243881)) (lf 7822203192758487072784)) (node (node (lf 10805813389) (lf 1080987068757049408) (lf 10805813389) (lf 10805813389)) (node (lf 113263121064070) (lf 6272631652368769122316) (lf 113263121064070) (lf 113263121064070)) (node (lf 16712130775) (lf 990899676335767620) (lf 16712130775) (lf 16712130775)) (lf 9150359765465805717532)) (node (node (lf 31338833174537) (lf 105015306240008) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998050958) (lf 8117333094534983532580) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 17249018081) (lf 7084369471799921393704))) (node (node (node (lf 13355901063) (lf 8855256906177794457646) (lf 13355901063) (lf 13355901063)) (node (lf 64325524299813) (lf 16376127604) (lf 64325524299813) (lf 64325524299813)) (node (lf 6241869909) (lf 129754720993336) (lf 6241869909) (lf 6241869909)) (lf 3539313)) (node (node (lf 1269907) (lf 131956428636212) (lf 1269907) (lf 1269907)) (node (lf 68723570810909) (lf 1062939679260966920) (lf 68723570810909) (lf 68723570810909)) (node (lf 136904835670185) (lf 9002857885863061717048) (lf 136904835670185) (lf 136904835670185)) (lf 79173159125008)) (node (node (lf 1319067) (lf 1008923977697640520) (lf 1319067) (lf 1319067)) (node (lf 44535120437257) (lf 101164465455116) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445854497302812360888) (lf 127550328864848) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 963856087936040988)) (node (node (lf 90068884532266470469812234) (lf 860277698176778252) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438002440724053245970) (lf 801730898994544676) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3522833) (lf 8855337967672552390696))) (node (node (node (lf 7453250302387237781643) (lf 981880384600621102) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279136309) (lf 945859282216828988) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510666338460) (lf 129755526299716) (lf 121510666338460) (lf 121510666338460)) (lf 3383707)) (node (node (lf 1237127) (lf 1008922876978036790) (lf 1237127) (lf 1237127)) (node (lf 1581247) (lf 16375513096) (lf 1581247) (lf 1581247)) (node (lf 16175194287) (lf 8117450201319434911804) (lf 16175194287) (lf 16175194287)) (lf 1008919575892967440)) (node (node (lf 15100813469) (lf 1080987069696573518) (lf 15100813469) (lf 15100813469)) (node (lf 120410416439435) (lf 7453331359479384997900) (lf 120410416439435) (lf 120410416439435)) (lf 114852675792889672121417788) (lf 8855392004271011168284)) (node (node (lf 59926403964941) (lf 1098983321835044876) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133264076869) (lf 891802892078989348) (lf 51133264076869) (lf 51133264076869)) (lf 3424565) (lf 1080956277868068904))) (node (node (node (lf 774704907479523466) (lf 900822184887795764) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16711622825) (lf 108858027212870) (lf 16711622825) (lf 16711622825)) (node (lf 942183) (lf 134154512400466) (lf 942183) (lf 942183)) (lf 702640715028725776)) (node (node (lf 14698127515) (lf 8855392020763685584954) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 1062957271447273480) (lf 581699) (lf 581699)) (node (lf 7852679251) (lf 9003002003250161090620) (lf 7852679251) (lf 7852679251)) (lf 7084306414808068325404)) (node (node (lf 11611218085) (lf 9150666042126304673878) (lf 11611218085) (lf 11611218085)) (node (lf 7315529797) (lf 1062926485121794060) (lf 7315529797) (lf 7315529797)) (lf 2056439) (lf 774711503206318120)) (node (node (lf 1062952877763674276) (lf 1062939679261450276) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1761367) (lf 11140726822) (lf 1761367) (lf 1761367)) (lf 3260741) (lf 7822257251347178405932)))) (node (node (node (node (lf 4630814725) (lf 9150566939844758159404) (lf 4630814725) (lf 4630814725)) (node (lf 12215279762) (lf 1564752) (lf 12215279762) (lf 12215279762)) (node (lf 104576584825608357357895706) (lf 103366038880306) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3195235)) (node (node (lf 44531361882121) (lf 113258019799092) (lf 44531361882121) (lf 44531361882121)) (node (lf 33539064504349) (lf 1098999268176199772) (lf 33539064504349) (lf 33539064504349)) (node (lf 66527500509225) (lf 97862441107506) (lf 66527500509225) (lf 66527500509225)) (lf 783705508321542160)) (node (node (lf 14832345229) (lf 1116998269026631744) (lf 14832345229) (lf 14832345229)) (node (lf 44535120453701) (lf 7453223273088327909388) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528306077785) (lf 9003002007648207601732) (lf 66528306077785) (lf 66528306077785)) (lf 7379481341585722294300)) (node (node (lf 57727112224777) (lf 107758515421192) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965263) (lf 103365099356196) (lf 7583965263) (lf 7583965263)) (lf 17248821441) (lf 9150404808059149271080))) (node (node (node (lf 79791760605864921497911300) (lf 864786794288775214) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339772796967) (lf 882810542271004722) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 12617121852) (lf 68725718605853) (lf 68725718605853)) (lf 3309941)) (node (node (lf 12013756563) (lf 131949717749812) (lf 12013756563) (lf 12013756563)) (node (lf 103916399599773) (lf 91264834125832) (lf 103916399599773) (lf 103916399599773)) (node (lf 7181262891) (lf 9002902921859335503928) (lf 7181262891) (lf 7181262891)) (lf 1008908580776525840)) (node (node (lf 1269911) (lf 1008926176720928840) (lf 1269911) (lf 1269911)) (node (lf 57730333810761) (lf 9395896332) (lf 57730333810761) (lf 57730333810761)) (node (lf 1153058410180968632) (lf 1098993765584666706) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 85770228891676)) (node (node (lf 102816082649227) (lf 801717705861644300) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953375891) (lf 828752496758816804) (lf 120410953375891) (lf 120410953375891)) (lf 3522845) (lf 9150512894450206359592))) (node (node (node (lf 3020038157) (lf 9150666020136072118318) (lf 3020038157) (lf 3020038157)) (node (lf 35737953542185) (lf 1098983325056270396) (lf 35737953542185) (lf 35737953542185)) (node (lf 778327) (lf 13556645962) (lf 778327) (lf 778327)) (lf 123156979802158)) (node (node (lf 14429642899) (lf 1080987068085960758) (lf 14429642899) (lf 14429642899)) (node (lf 1581121) (lf 1044932977064558600) (lf 1581121) (lf 1581121)) (node (lf 13577380161132323242088) (lf 909830484191166524) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 954842294161932304)) (node (node (lf 12953329809) (lf 1008926177526235220) (lf 12953329809) (lf 12953329809)) (node (lf 119860593516682) (lf 8707709956493916209164) (lf 119860593516682) (lf 119860593516682)) (lf 1056887) (lf 1080987066341130268)) (node (node (lf 59927477723149) (lf 860290893927120932) (lf 59927477723149) (lf 59927477723149)) (node (lf 12544308438262509879364) (lf 1044925280483409956) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3359035) (lf 864785690750517292))) (node (node (node (lf 1140973575) (lf 102262903357492) (lf 1140973575) (lf 1140973575)) (node (lf 94905178124558541550600218) (lf 1044946171204460618) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1908933) (lf 16375513176) (lf 1908933) (lf 1908933)) (lf 7822176171160722800656)) (node (node (lf 14698111115) (lf 7822320312737077985344) (lf 14698111115) (lf 14698111115)) (node (lf 5704851525) (lf 1044943972181000200) (lf 5704851525) (lf 5704851525)) (node (lf 68727597867093) (lf 8560181070686570725444) (lf 68727597867093) (lf 68727597867093)) (lf 9150341751067296202780)) (node (node (lf 100617059377319) (lf 131956428734576) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315529741) (lf 8707854071681992327180) (lf 7315529741) (lf 7315529741)) (lf 2023615) (lf 783718702461075496)) (node (node (lf 1433647) (lf 860285396771553322) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 129753513033766) (lf 135804116164807) (lf 135804116164807)) (lf 3342663) (lf 7822284272944942678060))))) (node (node (node (node (node (lf 1138821) (lf 8855337969871575646252) (lf 1138821) (lf 1138821)) (node (lf 855780147877691534) (lf 1062954526829281322) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1108007568553853078) (lf 1044926379995037734) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3293523)) (node (node (lf 9731956871) (lf 1116998268757737524) (lf 9731956871) (lf 9731956871)) (node (lf 102816351084699) (lf 1044950575089516626) (lf 102816351084699) (lf 102816351084699)) (node (lf 2007237) (lf 134155988795496) (lf 2007237) (lf 2007237)) (lf 7084324422609508073488)) (node (node (lf 10478164998020239958042) (lf 900825486912454720) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 98531217785703672605851654) (lf 129749620490248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13724918087124272185396) (lf 107758045757508) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 7379472334386467536924)) (node (node (lf 95668787273862) (lf 129755190755423) (lf 95668787273862) (lf 95668787273862)) (node (lf 1695823) (lf 747687703466000420) (lf 1695823) (lf 1695823)) (lf 8658067577) (lf 954855485616848936))) (node (node (node (lf 1613957) (lf 1080958476891324460) (lf 1613957) (lf 1613957)) (node (lf 64325255864371) (lf 778328) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410684874907) (lf 103366441533496) (lf 120410684874907) (lf 120410684874907)) (lf 3309929)) (node (node (lf 87970662170764) (lf 123159664312372) (lf 87970662170764) (lf 87970662170764)) (node (lf 35738221977629) (lf 11006148616) (lf 35738221977629) (lf 35738221977629)) (node (lf 16175145129) (lf 7231970454783723536440) (lf 16175145129) (lf 16175145129)) (lf 927820693310439440)) (node (node (lf 270351) (lf 7896161336625625464904) (lf 270351) (lf 270351)) (node (lf 57729796874311) (lf 93467883945996) (lf 57729796874311) (lf 57729796874311)) (node (lf 113643749955258445950943288) (lf 1098987168514900038) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 783712105391308828)) (node (node (lf 128105521160357) (lf 6376062984) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436416017) (lf 11006574628) (lf 5436416017) (lf 5436416017)) (lf 3285391) (lf 1008911880922071080))) (node (node (node (lf 11476770955) (lf 1008922876441165870) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651925158) (lf 1062954527366152242) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890978005) (lf 129754989428796) (lf 123709890978005) (lf 123709890978005)) (lf 3539321)) (node (node (lf 1745053) (lf 9150449851752004452406) (lf 1745053) (lf 1745053)) (node (lf 864795044787617948) (lf 12616957960) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 8389500973) (lf 9003002001051137835064) (lf 8389500973) (lf 8389500973)) (lf 7822320286348798918672)) (node (node (lf 1564815) (lf 123158725099592) (lf 1564815) (lf 1564815)) (node (lf 127556839325892) (lf 129751768203276) (lf 127556839325892) (lf 127556839325892)) (node (lf 16846119099) (lf 1099008059235991640) (lf 16846119099) (lf 16846119099)) (lf 1008911880116764700)) (node (node (lf 102266259726474) (lf 909804096918732812) (lf 102266259726474) (lf 102266259726474)) (node (lf 1744981) (lf 8117414159328276348964) (lf 1744981) (lf 1744981)) (lf 3309861) (lf 1008923975550156840))) (node (node (node (lf 86321394720901) (lf 900819985864507444) (lf 86321394720901) (lf 86321394720901)) (node (lf 12953526455) (lf 1044942878508122180) (lf 12953526455) (lf 12953526455)) (node (lf 1827023) (lf 14093533264) (lf 1827023) (lf 1827023)) (lf 109959484866595)) (node (node (lf 12349341846) (lf 7822284280641524072506) (lf 12349341846) (lf 12349341846)) (node (lf 11806492703664705568800) (lf 103359999082504) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 132507192107241) (lf 1062952873400860732) (lf 132507192107241) (lf 132507192107241)) (lf 1080987065535823888)) (node (node (lf 352291) (lf 9150666041026793046100) (lf 352291) (lf 352291)) (node (lf 6241738821) (lf 8117450174931155845132) (lf 6241738821) (lf 6241738821)) (lf 1007711) (lf 6862963506918730334248)) (node (node (lf 130304812884139) (lf 945860936114782244) (lf 130304812884139) (lf 130304812884139)) (node (lf 14295916741) (lf 1098968476817227812) (lf 14295916741) (lf 14295916741)) (lf 3440961) (lf 1116987273641361452)))) (node (node (node (node (lf 1204363) (lf 8855392013067104190508) (lf 1204363) (lf 1204363)) (node (lf 8781505959233624260750) (lf 12819333180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526426882121) (lf 101166478721066) (lf 66526426882121) (lf 66526426882121)) (lf 3211609)) (node (node (lf 13892706443) (lf 123158724673588) (lf 13892706443) (lf 13892706443)) (node (lf 9224227823600260169882) (lf 120952655151192) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274567) (lf 9002839868166017318962) (lf 7047274567) (lf 7047274567)) (lf 6715398548333900709904)) (node (node (lf 10537361549) (lf 9150539929242110165056) (lf 10537361549) (lf 10537361549)) (node (lf 118210990497927) (lf 134148203937800) (lf 118210990497927) (lf 118210990497927)) (node (lf 8121147479) (lf 945863679793578052) (lf 8121147479) (lf 8121147479)) (lf 8043555121041219354652)) (node (node (lf 31338833174565) (lf 90166329114632) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532717199) (lf 93469494558756) (lf 131405532717199) (lf 131405532717199)) (lf 8658034753) (lf 1080956277062271016))) (node (node (node (lf 11208351879) (lf 954858784151732270) (lf 11208351879) (lf 11208351879)) (node (lf 33538930286629) (lf 15570108511) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029609626) (lf 12348751928) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457393)) (node (node (lf 10738606220) (lf 123159932780596) (lf 10738606220) (lf 10738606220)) (node (lf 68723839311901) (lf 945846087204503560) (lf 68723839311901) (lf 68723839311901)) (node (lf 136905372803273) (lf 846777890921480248) (lf 136905372803273) (lf 136905372803273)) (lf 123154966413328)) (node (node (lf 778267) (lf 9150539933640156676168) (lf 778267) (lf 778267)) (node (lf 57729259986953) (lf 8117333081340843999244) (lf 57729259986953) (lf 57729259986953)) (node (lf 113643749955257345633878072) (lf 8707854105766852788298) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 900805692213329948)) (node (node (lf 127555698237606) (lf 129755190755336) (lf 127555698237606) (lf 127555698237606)) (node (lf 1728595) (lf 134151425392676) (lf 1728595) (lf 1728595)) (lf 3293449) (lf 7600959370658021179432))) (node (node (node (lf 11476885643) (lf 8855401021365870575662) (lf 11476885643) (lf 11476885643)) (node (lf 1515577) (lf 1098983324787834936) (lf 1515577) (lf 1515577)) (node (lf 123160135155924) (lf 13154058308) (lf 123160135155924) (lf 123160135155924)) (lf 3416479)) (node (node (lf 3691175955) (lf 8855337975369133785142) (lf 3691175955) (lf 3691175955)) (node (lf 516155) (lf 14764703752) (lf 516155) (lf 516155)) (node (lf 7584210991) (lf 7453367414664683094076) (lf 7584210991) (lf 7584210991)) (lf 8855337954478412857360)) (node (node (lf 4362346513) (lf 8855392031758801862734) (lf 4362346513) (lf 4362346513)) (node (lf 15570903236) (lf 8707691942095406694412) (lf 15570903236) (lf 15570903236)) (lf 68726792364093) (lf 8855337961075482624028)) (node (node (lf 59926403964965) (lf 1044912086343999500) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995625029) (lf 7453367401470543560740) (lf 51132995625029) (lf 51132995625029)) (lf 3359023) (lf 1117015864165466152))) (node (node (node (lf 6346382602072256233604) (lf 1116992771199516724) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16711622839) (lf 1098986074036666436) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564941984) (lf 15838576720) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 702640710196887568)) (node (node (lf 10537361555) (lf 1008916280176607290) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231151776) (lf 107757508788232) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 140753663541484) (lf 1062952873400926268) (lf 140753663541484) (lf 140753663541484)) (lf 6346436651858344083484)) (node (node (lf 10773096719422698307588) (lf 1080987070233444438) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6241738765) (lf 8117477196528920117260) (lf 6241738765) (lf 6241738765)) (lf 2105583) (lf 1008900885805629480)) (node (node (lf 130303739076749) (lf 990882084351082532) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443482325) (lf 101166210285606) (lf 16443482325) (lf 16443482325)) (lf 3547567) (lf 9150404810258172526636)))) (node (node (node (node (lf 4630585349) (lf 9150548925446248644652) (lf 4630585349) (lf 4630585349)) (node (lf 92487031319405306755432466) (lf 13557555274) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1549304248486494280) (lf 8117414162626811232298) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3318163)) (node (node (lf 7600842263877932630150) (lf 954876376337989684) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35738222026781) (lf 134153237332056) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528037642313) (lf 882803388868755506) (lf 66528037642313) (lf 66528037642313)) (lf 1008901983706660880)) (node (node (lf 12684894365) (lf 1117015865776078912) (lf 12684894365) (lf 12684894365)) (node (lf 117661167575174) (lf 90169349013516) (lf 117661167575174) (lf 117661167575174)) (node (lf 16712130743) (lf 1062957271447437380) (lf 16712130743) (lf 16712130743)) (lf 774704906136551452)) (node (node (lf 57727112241161) (lf 105015977410568) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998018190) (lf 8707628904894762926116) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 17249018049) (lf 7379517376979811090472))) (node (node (node (lf 13356032135) (lf 8855274920576303972398) (lf 13356032135) (lf 13356032135)) (node (lf 11363716799950966136882) (lf 16375513183) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725718605909) (lf 134152767569976) (lf 68725718605909) (lf 68725718605909)) (lf 3178869)) (node (node (lf 1466515) (lf 136354475212852) (lf 1466515) (lf 1466515)) (node (lf 68723570745373) (lf 1098968476816801800) (lf 68723570745373) (lf 68723570745373)) (node (lf 1117024664621220008) (lf 882806687403638840) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 7084369458605781860368)) (node (node (lf 1319063) (lf 8855401035659521736776) (lf 1319063) (lf 1319063)) (node (lf 57730333745221) (lf 103363488743436) (lf 57730333745221) (lf 57730333745221)) (node (lf 1153058410315284664) (lf 134148203937872) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 123155771719708)) (node (node (lf 102816082665643) (lf 738667311078342668) (lf 102816082665643) (lf 102816082665643)) (node (lf 102158438020455122562727954) (lf 8117369123332002562084) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3391773) (lf 9150485872852442087464))) (node (node (node (lf 1155085) (lf 1080987067549089838) (lf 1155085) (lf 1155085)) (node (lf 35737953558569) (lf 990896933999181884) (lf 35737953558569) (lf 35737953558569)) (node (lf 123160135106716) (lf 134153572876356) (lf 123160135106716) (lf 123160135106716)) (lf 94566321848355)) (node (node (lf 1499287) (lf 8855392018564662329398) (lf 1499287) (lf 1499287)) (node (lf 1564859) (lf 891810587452260360) (lf 1564859) (lf 1564859)) (node (lf 16040714415) (lf 8560172059089269456956) (lf 16040714415) (lf 16040714415)) (lf 1008922874427899920)) (node (node (lf 1319057) (lf 9150666037728258162766) (lf 1319057) (lf 1319057)) (node (lf 14631420107) (lf 846753701128798220) (lf 14631420107) (lf 14631420107)) (lf 114852565098911132447113276) (lf 954848891231698972)) (node (node (lf 33538124849165) (lf 860280998322323492) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327672078421) (lf 8560181053094384680996) (lf 64327672078421) (lf 64327672078421)) (lf 3359031) (lf 1116985074887098408))) (node (node (node (lf 774704907278172292) (lf 954865381221548084) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1116998273120780456) (lf 1044943978019749958) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 13060808272824844697634) (lf 14764703832) (lf 13060808272824844697634) (lf 13060808272824844697634)) (lf 6420223621556246741008)) (node (node (lf 12550627475) (lf 1008923976758116410) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 1098986069003108360) (lf 614467) (lf 614467)) (node (lf 7852679219) (lf 9003056046445689634876) (lf 7852679219) (lf 7852679219)) (lf 7379454319987958022172)) (node (node (lf 94569275629700) (lf 1080987070501879898) (lf 94569275629700) (lf 94569275629700)) (node (lf 5436383245) (lf 1098955282677628940) (lf 5436383245) (lf 5436383245)) (lf 2056431) (lf 7379481348182792060968)) (node (node (lf 1062944631225090188) (lf 1098983323445657636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106587207) (lf 11140792358) (lf 48934106587207) (lf 48934106587207)) (lf 3293509) (lf 8855274919476792344620)))) (node (node (node (node (lf 1155205) (lf 1080987067414872108) (lf 1155205) (lf 1155205)) (node (lf 12483715218) (lf 778320) (lf 12483715218) (lf 12483715218)) (node (lf 121510733439179) (lf 107764085456946) (lf 121510733439179) (lf 121510733439179)) (lf 3309923)) (node (node (lf 10035389073414974177288) (lf 123159530078260) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 68723570860085) (lf 1062977068226936936) (lf 68723570860085) (lf 68723570860085)) (node (lf 13282196222757367775272) (lf 1098976173398556722) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 819734300642934800)) (node (node (lf 14832607389) (lf 7896134315027861192776) (lf 14832607389) (lf 14832607389)) (node (lf 48933166964805) (lf 738667310608580620) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528306077753) (lf 108857557385286) (lf 66528306077753) (lf 66528306077753)) (lf 8043564128240474112028)) (node (node (lf 57728185999369) (lf 108864469516296) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436465169) (lf 107763145932836) (lf 5436465169) (lf 5436465169)) (lf 3162371) (lf 7379535391378320605224))) (node (node (node (lf 9740205152082650513412) (lf 7822320302841473335342) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93696104730989123407855638) (lf 891817741525762098) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369941) (lf 115461338054716) (lf 8389369941) (lf 8389369941)) (lf 3342709)) (node (node (lf 14161436819) (lf 136347764326452) (lf 14161436819) (lf 14161436819)) (node (lf 106115557073053) (lf 1062940778772611080) (lf 106115557073053) (lf 106115557073053)) (node (lf 1941613) (lf 990893079265935416) (lf 1941613) (lf 1941613)) (lf 7379562399781945344016)) (node (node (lf 1269903) (lf 8855419050058031251528) (lf 1269903) (lf 1269903)) (node (lf 48933703852041) (lf 115458116829196) (lf 48933703852041) (lf 48933703852041)) (node (lf 8389615731) (lf 9003002015344788996178) (lf 8389615731) (lf 8389615731)) (lf 7084387479601361141788)) (node (node (lf 837765199746654346) (lf 846753702135431180) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 981902380739747986) (lf 828752497295687716) (lf 981902380739747986) (lf 981902380739747986)) (lf 3490079) (lf 1008922876038512680))) (node (node (node (lf 3020136461) (lf 1080959576402952238) (lf 3020136461) (lf 3020136461)) (node (lf 66524816023605) (lf 891820484734795844) (lf 66524816023605) (lf 66524816023605)) (node (lf 778319) (lf 13556711498) (lf 778319) (lf 778319)) (lf 95665833492515)) (node (node (lf 12282159239) (lf 1117015865104990262) (lf 12282159239) (lf 12282159239)) (node (lf 11806208975238779568160) (lf 1098976173398310920) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13577312605488510992464) (lf 8117477222917199183932) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 8043744265628499492880)) (node (node (lf 15100813457) (lf 8855419056655101018196) (lf 15100813457) (lf 15100813457)) (node (lf 5436432453) (lf 9002857861673805905932) (lf 5436432453) (lf 5436432453)) (lf 1056879) (lf 1117015863360159772)) (node (node (lf 103915460059301) (lf 882810541331480612) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510330785989) (lf 1098968476817162276) (lf 121510330785989) (lf 121510330785989)) (lf 3391803) (lf 900814488306352172))) (node (node (node (lf 3154255887) (lf 900825483422728244) (lf 3154255887) (lf 3154255887)) (node (lf 103916399648939) (lf 1062960575552520266) (lf 103916399648939) (lf 103916399648939)) (node (lf 1908901) (lf 127558113624156) (lf 1908901) (lf 1908901)) (lf 1008898685171728400)) (node (node (lf 14698373275) (lf 7896107289032050409536) (lf 14698373275) (lf 14698373275)) (node (lf 11953868501719538221060) (lf 1062958370958917640) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 68727597867061) (lf 8707755023276515573828) (lf 68727597867061) (lf 68727597867061)) (lf 756690507627036700)) (node (node (lf 96218610196615) (lf 136354475245688) (lf 96218610196615) (lf 96218610196615)) (node (lf 7315628101) (lf 9003001976861882023948) (lf 7315628101) (lf 7315628101)) (lf 1958111) (lf 819747494782468136)) (node (node (lf 11142328850567594852366) (lf 860290894329774122) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116066455) (lf 134151559610406) (lf 135804116066455) (lf 135804116066455)) (lf 3490127) (lf 8855301941074556616748))))))
set_option maxRecDepth 524288 in
private def p19936 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe0c59a4d1b82a6368a32ac0a109c216d62da86348c9f134c274464d8616101a325c4d309e1192605f821e8c87001400680ca8c7718742ac4631803e354a317c01f1b0518a616c8dc28c430cbc6e2461985ae379a30bc3711a35185600b8dbe8bdf07646e443b5859a36c2184c5991b210c1e17a830685cf0b3417341b582ce06d2120c2f5061105ee168824082cb05940bd417182c605c20b6c16302d905ce0b18172842f05a410b42e3859a0b8a170c2cd05c10b7e16682de85f30be41da43b385f20eca20ec45b08390e2622f83888837116c20d45ed8bde17b22dac5ef0b6904ce30c81328b7718642dd45ff8c3217fa2f0c6190c2916ce30c85b28b9317842e445b18bc216c2303c6170c0d187e318862e8c13190c30445d58c861752305c6430c151876327864c8c27193c30945df8c9e177a2eec6550bb9175e32a85d68c3718a431d46118c521842307c64b0c1d180632586008b7f19242df42cf8c920b3a301c6490c0511de30e84768b7f186c23b45a58c4211da2cfc61f08ed04ce2df81328007169400142cf8b3e000a13dc2cf04f509f6167827c87f711741fd43f988ba0fe21dbc2f9076d11ce230847285e305841784dbb88ca36ea237c15508dd35d616d8d7484130b6c104420f85b6083a1ccc467073110a623184288727119c1c9439788ce0e5a123c2d9048d092e16c824a849b0b64126428f85ae0a3a144c2d7051110262328408880f1194203440588ca1012124c2d90491100623284008807119420142eb85aa0baa176c2d505d90ba616a82e88863118c218442d88c610b2215c463085510be231842e88db1184236446b88c211aa238c46108e137461378dd09af311946bc4d7d85b235f26f6c0ad005e061a6f5c0b90195375e23f8dd7030d176632185d89bd313542754de7836e0a226f2c1570159378e249834e9bc3141c17f85f70c79377e0a982ee9bbb05641774ddb805e374c0c34dd982b6039a6ebc0370695375601b83189ba70244046801085ff0bcc17f4dd185b2145c06b82489b9f03ac08345bd8bde16f26e6c40d0f8d091616c80d70489190632186409b9702fc1e0428b85ae0a2a40ec0b90785205e40b83b1103937260ee8b169b8f02e41e04dc5891e00b424f803f0c4f189c2d7c6170b5d370e06b824a851b0b5c1464dc181e6048a5bec58709fe154a106c2db04192dbe16a815305d12d9e5938b3703a62d1a239c59908e50bc62ce82f08c5b22ec459862d117d0db65b7836d16ce0da45be436d96de0db41b38b689b7f0cec17f436d86da2dbe5b88b6f06fe2d826dec5750ad614ea5f9cbf3032e314a6ddc0d90809346e1b7836b1a3517de30b85f69b7304d409e80e69b6f00840bb4db585aa16740b082ec85a716740b082ee83ff133c169807f03fd18b62c48543098210e42aa84e10c9a193c3164db3811202aa6d8c58b05c505760ae82ee9aa701ac0328d53005e00426d7c0150a7936b60af8d0a8ba316746d640af8c921742054c0af027202a26d6c46102c211ca6d5c08b014d36a65cf819117e508fe168823e8b5b16b42f94da78062025418c4b739a0e0e0c5b945cf8caa173a2dbc64f0b6d36960ac8d2b81b2039a685c089015901e65d28bf503222b2a03ac075000e01e2680c04906b12dd6637836918b92db616a859704d20bc25b1cb6d1a162d8c6804b6d96da0dac1b48b7496db34ac1c18b6c9b470b541784da1825a02826cfc15d015a00c404583189b3b05740574b6386e20da45b1439588ce02541ca4d9b80920d6a6ccc15d0159365e00f80b30021365606b815904ce039a237c461089a11ba6c9c46305ae151c2c14d9182c20bc26c7c0bf043936360448d8b82ba02926c4c15701cd361e2e185ad8c9616b229ec163046a07640b945398a7a15b429c4d85833a2eca6c1c06f021e04540a44d81850a05226bfc2350a9614226bec51901c209220b7c01b02ce07340b74d7b8a8e087a6bcc51901c210126bbc4d309dd35d626a820c9ae7011c0374d7188c211ca6b7c033031135b607284f381c60522276c4ed0ade13ca2e5c05306b102ce05a80b30291026e04d85ca872b135c1ca420b85b6082a2e5c5cb1add354e087811500ca052405980710022043c08a8d528bf7119c1ca45cb891635b22d4c5a90b9516862d085fa9adf00545d245cd8c9217326b6c0171899181606c81488b4f169c3024307891e0c1a312c49f0b47168c312420785b6081a06fc491093d036e06f80db002135ae06a80d300210bbe16a82ee918f13bc23c84f08f3b00dc0c442e5859a0b923cac79504be094412e879c8f2b1e5446382530f551e5612a82610f2935a659381db1829359e58b8bad03aa2e3a6b2c1db1691239e14d88e69ac702dc10e4d61826e04f40914c9582a2323e06b80e6979b03c407a835a977b0e0c6674bb382c605ba5d8cbb11766323a5dccbbd1772088c1178bb4977332441128bc297672ecc5e6822519292ec65d88231044608bc5dc4d5d9aba08c41178bae9abf15cc2b580f305152ece11382331765356e5ce822d1839323e6ad8bb1991e08ac11a8bb0991f2f041148c8e9abb2e6c11a8c369ab72eec645822d1969356662384db1889355e646894319570e9c1cd86d4991b0e941ce8920977b32345de8229195535560178d53806605226a8c01f0195353e0ee81d3164d35360e981d9171d) (ReplayFast.packedGroup 6 0x365e0238d969c9b011c03b4d4b9c8e352c72485231c972d140ed8baa9c932cd40ed8b9a9a9732142918c349993392466485211a95392628e85231999391e5d38c7b03b62d026b2cbaf1aca3222697c50f0a51340e1b686171a060e0c6974e45898a13044144e438b16150c21c8de89c830b5c07981489c7f03cc1464e3d89ae02541cb4e3b839a276245dcb9d166e07346084345868a06aa35dc0d11175177e7138bb084fb09f42ef85e48b9f094435d41ff829e07fc2c885cf0bc60b9a71cc059162d38560a5858900b6385229fc14b0b6616ec29f45db81a2144c09985db047d38de0488181041938d606180c9002138ce1dc840482cb00ac0b248bf89ae22fa716c22d15a91d7e222875e9c4f02dc10c4e2581c2101a6e2cdd3041935ce1098c1c917f025410648bb8a2608fa45bc59d08e1221e00f8d7280df007c03747e78372082a23bc5a308ed1cee04a8dc48d67168c2f94571827e02b2066c6b3019a389c45d40cd8d6603341ce8571116d1ace35988b7019a0ea420e88ba8c5703d42248122819b033461e873b0fce18ac71288868c571cec3f380cd0c5638ac45f8e2d11751cee39d86050c5538c60ab8d0a9c5f35ac0734b7596ea3132713c4dd116d2af65828aad03262af270dc2671b69386617281091c2716ec2f54e0f81020282315c0cd1c32221c31587e71c4a30f243dc8b305fd20c663781d9174918ae70c86b30e76221c0668c3d0c5601b445b88bf053221ec7098e0f1061384e45f858b02aa015c70d8e151176166408e84708c57221c45b8155019a30f445f858b053221ec7138dc1106211342868c710a9611cc63780cd1176133c270862b0b9e07fc0d9848503e51cee39d8e19110e03347098c3c9c5b130c2658c6e9c33033470c4e2b8b360572077c0ef01e20042707c0f30c32383c05b8dd29c532d0c59c83671675389e0798619036e383c05b81f3004a374a712c2ad117d13461a984d10711388e2cd82ee9c43054c6e04e1f893e38762d185c29c1f03cc7074e1b819a053c4438e1985a622da630cc6107020dbc6254c6198a20dac6304e1782a2039a70ac4c10cab01fc2678654892b0abc24a4e13855e22fa708c59b1bb9383e0db87910aee0a32302c06b0151119623286049c1b162c6f445858b3613c2066c585019a22dc2cc8de69bd30b942aa8db38c3a1792316c0c5018200422c2c8bb116e161406688b702aa11b46f486b3019a22dc0aa88bb05220484224862d099e36cc4184de9819a22dc45d8291117e16242608de9110e053c70385e50bd2187430f84e10aca15542198e0982aa11b26f4c8bb117e130406688b702aa167415f87e7099601745a3812108e116f62ce85bc9b4307141034d91825a226a459c5c90bf1224e03480a881b7036c12540cd819a22da329c59b0b7918d62a384308b7b05642de43f980d2018c00843098a2603441fc426582ae02920d1c0d704910336066863503460c2416541a38c6a166439d88bf04ca03341488653110e0b142c5814d11261acc02d81a3115701fc44d41a3906213543c8808d036e132426a82091bd2068c0fb88a3803e01c244dc2e51c060282449c86f03e202a2437c4a709d9199604380ac8ca70334184c2d504e20c2231ac265117e1cec14888bb0b12130431a856f0b3a221c16582c50ca620c40db820b012a1992329c4cf0ca51e460db820a8c6b22ec45f84c10b121cec2228265052218d44438e0b0ca617942b28d908ccb226c26686539c16192e6fa84e08c6b03340b085bd84e2368a2afc5bd0ca5099606685851176166413286b3074e0e7c449889b0966192a132c0cd0b0a22ec2cc8635015207c4165815f0b0a22ec2cc863505aa0c24132866511260e6c2af466582be12cc6d680ad010e062c331c485035518d627784ed09a612cc44d839b112516161d4839d0d6615c644d815f0a81033606688b68ac7022c6f2455f9136150604580ac8a7f368408444dd8b3237c224ac58b05c90336066841d8b32360a20dc13f014d0fee076843d06a3150c20e40cd916e38242b985710ade161445d87910522167445f8887098203340aa83510d66053c1d482e50bca17a430e861f09c215942aa843308d90d463c888bb1c1216142b785710ae616740668887117e1304148841b06a2224c24d84df0c6a17b4170824f10dd0d460aa846d117622fc26084490c5a133444d808b0bf60e5c1a8830b07f622aa20dc791117638242c2856f0ae215cc2ce80cd02aa22fc2608291073a0e9444d8893011617ec1cb8351061622ac23683fb8866112422688b31146150c1d885550836178432840cd910e22fc26082910cca198c39d82c5088a382c2f385e50bd2182c30e861f0ab215542b185650a82150c29f84e109ba22cc1d4839d074a125407f86b31136224c2df815f01160e5c31b8149060a0c2c28380cd11560fe41e683fa89cb03fc2a3842e89bf13942af84de9c1705347034e099b0622da703c59105c938162aa856509c1380e2d985ea9c0302241054dff811237226fec61f09c537ee6288377168537e602480769bef0dd459c4df58bda18d26f9cc2f07b230a26f8c15f1ae137be0aa84709bcf05446b84dc989aa082a6e2c4d70415370e0f58db69b7f169c2fa4177804a05da6d8c1971755364630e855485e30b541784d8382b635c2437c257192a21ba6a9cc351852)) (q (ReplayFast.packedGroup 6 0x150c6f449a198c238a24cfc15904e6368a4cdc037062d26562c9853a883704d420d499184fe090c10c498d8a3a104a4c4ce1d176524e6121818882cb12440b2448f891e0cbc24f486384860872323c0d90805188e00e81728c0f06ec07d82888bdb007c065800f00ed171e20f881c8b83163c17185af0a510b1e0f882d705aa0b1a27cc00f00e50ede0a68e18842f02c427c83b68003000410b45bf85321f722d7c5ed0c8d16a616b82d905aa218c43282970e5116962d485f88b3f078474145358012003c038447782c606444c9416393f23a640b14387823601da0b7c23302e100f600b82ff0b5a00f20b6c1c703e5058e4fc8163070e06847374167833e005c0b3416382c627e40b6824102de12044f889f71cda033428e89ea82df05b41208e930ae615f42cf816f14ee29e42998e93019a1474539416f85b20b6c16a84770a6a2a84736816f031a060c13b8029135629341918e6082df00740b885c70bee05bc17f83d9152114d62b9857d0a6a14cc190801d05b20b540668277031a05c42e385af07ee26cc28e89a48a6b15cc2be8535149603322cfc48102d911de533899b033a0054197802d1cbd090617a824108ee120453742418482276225cc0b907d20f02120c4b9048208a424082d705aa2974162811f02362a741c089d484830bd47498a49048229142cf819d1329167e2d2801d0b3e2eca2d2c2d705aa072474689fd03960b0c51c459f8642171c2e185f70b460bfc73e83c70a36143225ec2d905aa39ca25cc2f5045a282a23bc9df045a28f2183c87b02e105b60b6830687ef00b401f430794160bd616b82d90435090616b82d9043628fa0b6c16d145905be18f8a9082db05b40b7899b135e0da44d0824105ea12ec4c842f586d2268417a84f913460dfc1c189a91b36262217ac01d05e60c1c0b485a50b920e1c0c682f517650e1e16c82db03090c1e749848f133d0bd616b82db0392073c0e089fa82df26340b6c2d905b605b40c6818482db05b47498a1482db05b44ef89f306d2278c24782f502d209044eb84bb02de167c27c89e706fe0e0c4f68d9b136905be00b832f005a3a6a0b6c32f005a00540b68a6b1d2a0b5c16a8171176608a40e48a510582076c08d89c082db005416b82d502da05bc1c1830702e22ecc11481c9039e27fc74589b8860f0cbc180c02d1d2905be00a832f005a281c74a82d705aa05c45d9816f045207244e88e8b14b105b616b82db02da090453f836b13a20be602381c684830b5c16d822180a6071a0b6c38306d205b40238053138905b616b82db038d059e2fc85b1007d058e4fc8e9305ae0b6416d848b08fa121c241818503160634014800b001a071c110816d02ce0c6c180816314f22a8452489f71546282417a848f02d2005425d81cf176617042d085bf048213e41fa83c11519058e18d82d705b2088416d81c705f228fc4ed8a4513fa291c17a848f02c6005425d81cf176617042d085bf048213d452042f986360b5c16c8221028a15f40b484f7060e101c1e082f9070e27841e68a70870f147416b82db038e123c73a849f13ae11dc31142f989ee29dc4f88a87002a08b41fb83cd016205c430382f8860f29cc54882f509ee05a418d82d705b6071c24784bd0b4216fc23b8307140e0e1c25c8359140112f62e089eb002a3a5a23bc48f05ea12f20b3c9f91d26122c23e848709060b6c16c8185031a062c16b800b038e0034110816d005200141818477152229cc16b82db038e280c4f5832f002a2a5c0b3848f05ea24e4521822d02e2170425ec5a10b7e0c1c25e84bb070e0d6453f493989ee290a0b6c9b3135e267c4d5898d1322265425d82f5091e058c0e784f7045a16fc2e0816c88ef0b5c16d81c7031a3a4c49c89b3135e267c4d5898d1322265425d82f5091e0cac28e816309ee11dc24f49399d2615f40a28407078e0b5c16d81c7031a27841968939140a147451a4a0593e22a7c5028015039e3a7674a8bb29d3716bc01f4939865a15cc2be853312720fdc74d83e7150d3a6e73a83e713cd39d600a862093c329dc4f08a3f14f2005427b822d0a3a141c73a81709d33051409d82d905b606140d280e69c3f387c0b84e97845a05c274acd87007d32ae28e86208c0f181c2e342cf859e16ac01f4a4187ea0f045204921995624841cf86cc9d270b6416d8e91806e062a525ca4b1d222a5c28f8a909d23148c2908aa09497292c526851d149d3a3e00580709b37107c6cd42c782420b1a741c2d705b63a0a746c2d705b60702745c11b05813a2614b887c9d0f17ec18c4e85823a3542395c72d0e560a6439e4e83808e06fa740c32f091e00b41204e7f8ae615f429d4e7d8642123c24f4e7b89f202c417c4e7982e639de2838e758c361712739ce6d04ed39c627b85069cdf051409d80e69cdb15cc2be853291cb0aa41da45e38bc621fc14c88748bc70a7c15488e48a270a6406885130426094411f83b50bae178a44dc591029e226a459c8b317651f9e0088dd30fcd1496287840f0a4939ae2b78d709cd304f42184e67856a23aa732c56d0af613aa174c15905d1398e19b849e9cc300540cc82331cbf00fc6c381709cbb03fc2a3842c9cb7165429b4e59810a021c0084e57889a380e2ca8dee916f380c173416182c222da72ac5951ae1394e28980d102f539460cc8baa9c9f2b14619819d1735) (q (ReplayFast.packedGroup 6 0x66c5534aeb833a064c55c4abb89ea1422554cb8515d62aa40c98aba970b300c5e481971709300e0c8819d180535365668bf703222e9a69acd35064534966928d359a6a0cfc1988ac89a6b2b2c19c8c4c9a4b34946344d2f98de073c609452b893214aa684c40d1269306660c8acb18da0cec6264c1998320ccc1a08ac898332b4419a8c5288cf21e42b880ad08ce3422603cacd174e067463c4bdd852e30625c3c7cf081e1f1a55ecabd17ba065c0ce8b8697bb2f740c88c069a4b2b3419a8c4e9a3f2e940ed8b3c982b305468f4d2386c60dd46254c159a9a30540e58bac982330440ea8c469a4307446a78c149a3f304462381cf1739306607583b697972d7460c81cd179514ae2c7852b05cd323664689429a0716441734c5f9682313c1b58c5e89c316442704ce1985e31e428f8c7c99af37d47034c8f991e0dcc1b08cce991f337c1af8cd4865303e419449ff82b639aa31dc2a90c762df230bc1df0355015609e814300aa35aa13dc15b04d6323a095c9ff025609ea1b6c36d1a06185c1c283811a0918ee222863a8a5716bc2954a7f8b5e29fa362c6c5056a1a8a4fcc29d053e1d22083c2b5020d279e4fc89e6993f0e7c4aa4c9189fe161c0a7825f11ca23262d78d2e8d87222412a88c88d6f035c6ec40bf817e0f0a2e7c5cf0d6e1b0a2e7c5cf04be096434f45cf8b9e033236ec4ff0a021b7233ac67505520abc33746758cea0a9c35a4bc3861a00e2585c0051d1d2c0e0dd805495f7057c6d54ae78b1e0b8a474c74711d20a8c48c475f8ebe25fa572cc9f04522f7a1ddcbc3192208b46744329886210bc1dd8456864f2b941948341064e2bea194cb0b0652348a572cb031a3e0cbc69a49f993f20cdc1a18ae493f3335c19c8aea93cf33b4669833b15cd0c8e4fc832316051d0e14982a705521d0a43cc13719c11d064f388fb0e820ad443c490984be234247fc8ff1212103c20688fc9a2f0a2c0e34833816e39623fcc2a90ff11c6638c82af106529ae15382a90e4d15fe0228043029108162c0857f0406081453541c18b0215fc0e08aff1b01001e0028007012d0a0605e82810431342601883149227013c0a44909920a102c48748ff922623fc208890899ff37940a18d888ae304d42b84cfd89fe13f439941078a8610f4076810695df002c0488da08b7303ac28089e30b72041202fc05f15dd33ee2868d468107020c2ff85ea99f3035c1358d8896fb053415382e2876b053415783b50b5e14a2083c1070abf157c5be4ce1828602b257cc44315f10c7e260831e8a53161c27e8528948b33845228cd88abb0ad4382453b896a14ea297c25f0ec514ae297855d0a553186135818a961b1294578caf1160b120c1a747c58a0213fc3e240dd880e03742004aff8096070a57ec94d1262140444a4af98aa6157c0834af58a060332579c4ff09fa1e1a578c4a509d92bbe158858709fe131c222810b0abe156256ec0e104992ace559822d15b92bb609a842c81bb03741e14a6b94d6052231dc63b0bc92a8e38982a70fc90c8e68f83231a0d2a86070824a8c27053415783b4863f0bf468b41258c261792086c10d161a2bfc18f8af4821b043467f832d1a2d043619183391a49042e085812502192a7e1f18e84953b37546d382068d6f1adc12a86a28f371e6c128878e952f19241264a9181fe0a3a546c4c712952a1e01b818682cf13fc0b34a6b827e29ac10345b98baa16e253fc58709fe14a252cca590fde09444004a79823601d253bc27104e612da539c4c1101529c61b8838894df179c2ec8e5294d70a140278da094cf0a140e24a5984aa097c3f54a518a3e351a409c7e1102613fc4084a4d8ade15ec2994a4b89821dd2524c7ff0982200a3fcc4ff04be32d23f9c7f305520a4c3fc47f38fe60a7c4014a4796aa0da45a94a4586d62d72020c04700e5000e0208002948709ac6b148298a0614044144a418ee2131c3ea41698f5a0adc37a400382d2000a2edc45d0bb528fe1d48e149157053c4554a058916375a268c3d91409020e04184d0947b166c6d14a15802a36120b2c19702c912560a684948c570554315461582b634aa179c2f30c2928261f4881c940f0b0c16580f3051d281619c82fe940702cc0654a018a3238924ffc511047d27f607a842c93f327e419a832919f527e657d831d15e127de018814893e70e9c1d286e693e3067c728432193ee0c844f9832f13e10c864fb832115de0c9c57949f793f227cc4fb89f093f30c8457649f793e60d0467c49f193e234224f9c33506760c8c69049f186820ca467e432193e22c141908af893e30ccc18e8afc93db122423f84bc88cf119c045814893d711744b849e785260a5c39b49e3842608da4f0c05108460d6a4cfc597133d02ae0af80aa85db054c17649df83d201ca359c6b31cc5276e21e875893af0e743dd49d5816e032a4e8c11b00dd27160ce8170860f007418345fd823635422d8c5b10bf91416121821a8833046c16542f7843a0a3a10bc5490a09059e280896881630cec0b3400385ee085c0588002842f106410b45a7816e087a231c2431ac5000e2d3800288c31184231844e9383118423184528c1f183c2f949b98b2213340a783a3136b0b9c6fe85e8936736cc2a949af81720efa4d5c46308ce0d5a4d4c4450752016c0a58589055e364470c49a58a8e03fc14649a38b16) (ReplayFast.packedGroup 6 0x101a1d6c481090e0c7618e83ac882719fc1d487cc8717116418e838b0b0610841d6c41314c90e2e4c28375130d0c761b9837914d9037618e83ad0af60f1c06e838b0c690eb618e839706160eb2199c33313390eb604c8487075a12fc22d84e91be235dc2e144e9897e116c49e83a51aee25da1d6c09909020f1c5368a9507962074545431d863a17ec1cb830b0132121c240847b09d20eb43658a6314d20cf426d8d8312851b2e04c848709020dd41d6ca6d152a0f2c1ea8a8b083e2a6a18ec09909a61834243848108f618d420f838b08d60c741a389430d960eb453646cb86ea136c534463581321204243863515020d7c536460d8af61834200463586c60dd4530423f8ade15b411f40f981f20042192c3a912850c761928a63063a29d2192c3250662297a306c577071639a42024469827e0e342184401880610040a1857b072d117e22e845b1b0616644b683a90dbe057c236845d08b616644b6845f12a211a41d485410dbd171e02d83b68b87171c2e1893e8b8f0e9c1d286e48b870ea436544a181160e9c371448d81fe18d21d9c4d30bf50cd60f88334867f0f442a6823515750556028835a8047008c0248070813302640aa847d07662a4c19f89ac87670cf41a089a682ab026423e8483144e13b40aa419b88be11744a989eb09a6164c2744155833628dc28e8099091a136c1d9847d08be11740aa894312de36144aa415580461174250834d0b8629345b18e550b2a04e40aa853300e22c2c28a80491d0d170e22f845d12ae36144ba44a1926e25242ca8da0891b120c51943b389060ecc26d8a3287670ecc241848b14660df41bc89b70942273411a811f137d0ece241848b076627d41be89b68767120c24683b3004e170a1d9c48313a60f1c2e38603076627241ef83791399171e1e3845d0c1a26344e545c393a6136c2e384a1931600540ce81710b86168c250851d1395171e11680cb016e26f2246c48306fa28ca0cdc09908fa28ba0b7c19b02dd0cd600f8df88133284c51b89cf01320cd41b9841386ea2a6a1d6c37315350cd619a848506e627bc00e8a8f08ba0f6428e841305fd02661bb8099146e0cd41d68a7d002e0dd44c7848513610eb604c83ad091a12144f48d9b06be2792246c43306ea0d7c70f44138c1e104a1d6c9b7090a0dd44e94099939e124c51b833502d600742468a7d06ee0d7c04c83ad046a271c0f88a531b3629521d6c09903920d7c00e8a7d0b8e188a04cc35f099602641d68601823a01d21d6c01d14fa271a04cc4d9003a29f422f8099075a18042f982ff07b2272c50c8d9b1445273e51b8335145e11e44e749c793922a244e349cf950a005c53e8375139d2a161ba89b094f70f8c40e45c7878e0f641ed8a8f150a171c53d4a8987c6171a4e7c373139d29f61e98a7c939f0ddc1af89ce94fb0bfc6df83b2939f387c23c89cf153229f46cd8a889c3f2a6c4e98a811b362a2a1d9c45b08ba13d41d9433386660cc4549499d94d20cf45314335866a298c19f899c866b0cd419889a69c33010c02485fa8b4316847404e158a2a36ea6fcc11b1bf102c601580b09c0f0b6428b85829bfb014c1ad4df5806e0c526f4c15b08d913e600484f89aab35540c54dd784e60bc257ecafd15ea222c27f892e95eb13f457a4db18a6214326d5cc890706315a464c14f0b1e23241734da7829e0ab417240e18a3203826d0c5150a6508fe185864d02860e5a10ac215047d3646269859909e13616185834c9b0315a42714d698a2a101a6b3c4d3118d02ae04480aa9a1316542354327864611f419347c598fa320c1ea8c568c97133432547b19a121ec23e1c7c50f8521de2f188769a9f16542384d45818a030416d8dd30292349e078862c8f8703343e185030fad239e24b878e916f09ac64a4877920e0a4c47947fd916e02823fac7fd10ee1f8414987f490ef0a9414a88768ffb1ff447388809137125c296480b91361f7c3fd82a91015226e44d887f055a225244dc2a50566241a3edc3a31135034e06980d7043916fe3ed85bf0fd134263e184970f812a5e013830281c303845008d79150e2a5a682c56b0aea14ca5e5cd5918792e2e06b824c970f056c72a464b8b22192c17043898b2613c2096c12d071123a66a2832f1a4d1d063a088e88ebb25dc4be843d0eb92dc64a38901055e1d32268c01709a1271600a89c496c716546f84aa18a322a8258acb15128923465c588d104b6098c4604b61970e1eca468c8d104ae241258ccb6316320dd41be836316c12da667085210a46321a594c1d517952c466b38b111ad207345a34b159a1224aa0eacb1503a92c6658c836506ee341258ccb6906be2dc258ac1dd03a6076458a41d583aa2c640e78b2883ab076c0ea4c0b974a188c6264c03974e31e40c98bf687370e941cd895497d704f42164b2b8876257243dc87b0396075c5954b9186f60e0462649d793ae1f325c5c7a50f6e09643cb44e189c2340a588cd67039e35a255fcabf190907560ea81dd17212afe569819d17592ad655a8c0b17d606445884ab597162ad40c98abe971706745c54b9389c2381a24dc49d0936259a270cdf509c121ee5c981d11635188e311801d10f52e2e5c5819717d52ae60cc8ab897f712440c98e1e9793005c6f04aeb89ee1422568cbc915a22bac5534bc9979236c45c14bc9833a06445fd4b8595a2)))) (q (q (ReplayFast.packedGroup 6 0x3324e1c48108f214ca01ac03513ed26fe02d853e937b014c0e148f781260042033c54511ed018603080671ad526de54383951be90e8e1d1867e936b011c4ef4137888e11c409b8e32814f030405343f7802e0fdc740455784be29fc4724525892e14922a8c2af0c2636cc2ab412d887204b211fc23f1b0504b626684c10b12150c09686510aa125de24c840889e315dc2784953829e0b9a49bc2af12ed1d0e1eb895288bb133c49b43b785ba1d0a10ac2af076d08162c6845c819f033c10a41c1840a07024d9c01d176509a62cb826888ef11dc4ec431181260c424d8c14f1a05026604c8a1e8b7309542dc463b8b1618ea1cdc39b1919176e1278b6885a30b442ed49ad88822caa4d3c29313f126760498bc293331cec54e418f831e2e0c5cd8195154d263e6978ba4931b30fc1e78c3893172c9c0e58b1688430a4c1288420930f2fc44c38b9c91ef03ac47b498783222b1a4c2c58b1b4d260e131849907fd049e0a78126930333d45e3822d192525de21e85528ab309cc28640a782ae03143168e5900c2029a1fcc0a91bca021c1fc45578ab2156c2ab4975823a25be02488a292db37343df493d928e1d3421e893c893f12440c9849e92bb162c4d982e092af065c5c449559ab631224a9c3d9079a34421e4c3d707aa0f2468942a385462222360c14d02961b02463c4d30b26231a215c45708550ffe2c889b4831f063c1ff453b8b2a14ea125c517049514ae131852a92a32d4c1b38b5486a7303c5cd81cf186904b62ff85e1073a0d4c096835092870a8c6e74127899a049a49fcc2918560da461a49378b22138a49ac36b19c511661d484588aa7150c2c585529227076c5e242478a2e091a432c0f305111d0e4328742922315d42b5853691f3035c1378dd88d970afc1a342eb85760baa124c15904ce035c365824885df15ac17748f78a062be21e9cd3b1a2a0f4c6a0439389a60e4a175cd5f1bbd09a613482ea91b709a428b8249026e2db2459c79d117d14be3b4852f0ee5226e0a88e4090cb0abc225474388961d0c74447db82b2166c1338da28eb31ecc3e784110f7d1cfe4f987b28e57079c16546e58ada18a236fc0fb160508be119822f19e11b2e2b68da28cab0474704464f917e0d6231ac25f0f1d18362ca8de68bdf0b140fd45dd857e2dba2ebc01d11660bfa2e9ca511a85170e09488f886530ca422945b1811602141ac45af83f6011c0fa41b58ada15ec278400184f200040da456798e231a41ec8c4c8ac3096c432452d81ae35ba28cc2911a422d9a25cc5ef175a075c5a344a18a322b72246c26b1d210fde2d883f688d30fb454b4301942a0674180445f881a14b222ec50f081e226a22dc27105d111660a5805b0ca90c462698311072d0d1e2cb834688971cac3a189f90e7d109620f8a088843084c645412787462e4a06ec15301b9028e24281b0813f027c09380a2881316342f385e90c82187c6c0852c876f162c076843d076d100604087da84fb0a5c70580eb04f900f619d803c82530a7c09441bf837e012c489418f831e064456243ff95722fba1fecaf30f250f966d58b8116d60dd45bb43e19646072c59843ad880a052405c8e58871f047c0fd438b96e60df41ba8b64870f391441284c713010c765008a8715410c2e12f82a909fe08da176c047003e0e1a095c19d142a3874247412984aa084c2a284ff0252174c4f141298bae177409540fd970e143207cc0fd01f1037615f8e22813318d404c8481090e037468081290132120424382ec8253274c1ba89c281bb0264240848701ba15b4094830b0c6a0c7420f8dba866727cc19241298252026422e848708f60ccc1a7893482530c2c06e856b013204a4223846d026a120421683e506390c2e06e856d07160c2c22f438b88b6037422e896b0ada02645048dba861737a453d8dba85cb154c6d98ae6825f36cc172412981ba02642ca850c81bb18d404c848108f6193c19980dd075a04a46c18459083e108c21084010c1a11a4185812f128615f41ff83a90292055c36640dd875a04a46c180dd0132116c4ae83e108020c2c49e83338132121c23d8332825f02642408487071504a61d680dd1b0611744ac845b12d6112c4b9875902520ad445341298132360c06e845d12b2116c4b5844b0eb225cc1f5843309f6159c09781290ac2154c32885bb02120ddc1be848114d90bb61be837714d9066e12c83b481bb037428d83c70a1a026206ec0dd013213ec2b3812f0252158422e8d8303361d64176829115f225ca176cd8308ba03740cd8759114e27ac22d896b078e026422c82ed130612e41fe8dd1071e02dc0ab8d510dc2266404e89be87fb116c22e896b11b6358c51d821311ee0e4607f854705150e3e28b8dd101ae169c07f848d1b260e3c0a4434784e60baa176c2b512e5066e6c180dd08ba27ac4b988a7068e066c154891104e60bb21a3c0dd1b060a440cdc09908ba121c240847b033625bc1a38a6d14b612e408f8a8b079e2a6a1a3c4db145d03761c8809908b60ff406e893d06160d1a06ec39101ba0ff422d84a087fb037409c8d70872303741c88409084a0ff41c9841f07590d1e243847b068d13a62d78526875b0eb404c44258722037420483fd08010c9619286cc87fb15d41fe84688813051c0a184590b0610241c68634881310242128392872303740a1857b0722) (ReplayFast.packedGroup 6 0x6115800080cf0a7c033452582a22822158c2b10ab9107e2c68524832b0654506404183c201021efc01d05fd003e20f83df06b6003c1e1429d853a16e21afc35f146e31741b58b3c8a832e7c62a81db167112ce2a084b287170e2c63d424d8b0e1e8415482af0e6d022611a822b176d021604284c90112035c460874d14be2de4126496386fe31aa495c945058924261bd837316a523064608084920324045a38df7167924064808c4d070631ba480c37d06ee315226ec4dd185915062a0837306f232ea466c1f704fe07ea460c0b707f11e8644182b50e8d161e3b08919054e22e2172c58705c91d3667c80888c6f230412889088a83330465b837f197d137661a8375185112ce6628cb906ea32fa0cac163032a264a044c08919fd119e31b896285ef003c07d82f686531e643e8878d0f9e04a43d04089811213741278085065212cc054805700d611f40ab82710a822a6c2334541928e1d345b889010c261114257ce13021502261948157119a11fc7158de50ae22a6c0448add04ee12bc2a048cd8652021405481e503d637fc0c28b0d0a8311f42a045278b0e13fc293474195aa0ce462b4605919a251a2a0c60502ae150426e808507f22db40618d3508ae24ac3a687b308821fea194c4ed01522e0c042806b02ae13740f485411a0238ac04284f10ae20fe414683290e82120c53e4b83810a07c427642a3854621ca4d3c9a71ccd013e02781c688bf143c22f47fb959e2fe40c88ba88fbf1cbc43f82af112918163028084814f1fec404825f0fbd02166f280a9010a021c71a80a70bd92e06154877496db199418a4af182f2058c2b88032895f12bc5784b6b8fd22db43ee45bf8fe616fa2aecb6b0aba200a513c52d02ae289a5bcc17902c6055c2b88a2696ef05dc4e04b7589aa0612400c26116de20025b9c033030d2dbe12e826301992db6157870096d70aa4153871696d3339c5ab838319a120564068821081a20525b3c37506fa2d4a4cbc163132e06444ee481996a20e1466348179cba372c4a24811902e2042057c0af094110de21b8818965f24f4574cbc715d2067467941d1964207445ca473d83ae072c597472d85621cb4156873c839b305c5ad81cd178d281e10e8a0696cb163c5ee49c19382393a5acc4450df12d565cf8c57045a307a594c2d702912c7e6d48ac886c31e541b043e196520f840e881d7172d294658f8a5116b1014602880f906b9289e5138dec92f725ec72e4a3b99de28ec5f24b2b98720ce45634a479656291a598c7850f4a09443cb4b2b86e22ef22b0c4a11bea28021b0c361019a098c2b04b27983223420e9cc0f186a074c6134b23966a30d40ee8c268a3314646088b6696072e74622819d158d073e4fd8a31039e27624c5c4a703611d265cd81cb181d0ac615282b105661d2245dc8bb1316075c0e88b8e95e707247468af295f3309c59a81d7173512e625c8b9d166e076c6234af393f638ec4dd435f946e0ddc1af8b3a93a315fc4e84a3d82b228f2533c04f14cd2bae0a98a3c9523280c0d4497b9b1e25122bdc57b0ade14da4a2c547152123be483887f09fe2412466c8ef119a251444744f18ad613c246ec035062d170e4bd85c311b9025e007809692db25b43e74ae781b215fc71a8d5095bb00cc0c1419b8a22066a561c0911c6923164628916928b04a44a24abb828604e407345d39992174a020c02100812a2e16d81bd050a2a2a55cc50b14991b7636e86a8953b013c0e248c1918209544824a9b8276051c0564a998096025a54aca95153233dc2908cec9533147c2918cf0952b32d4659851d195d2a4e0d3834e951f15ac1454a8d8856114253ecc8f14fa3342545cd6b02912a16245834e9503379403a416982d20aac15686fe94ff05442324a7d991e33941b38cdc94eb090c7484a738afe01ca536c4810a7129a6077814894cb02dc008454f8a92153c62448c584aa2312531ca590fb21f7412c80cc94c3347c6374a5f8ada15ec2774a5b9c9230d252ac8a70199294e5ed8d37045a3272453c8a7111d29460ec8a3b83ae2de2453c40f114d160e2c182d7058928e607d80f781ee00421d0c67f07421eea51bcb39189a0d946254a33890611f42764a2f96ea348c631835f18a9119e2338d3494570b6406b8148944f055c0448148944718b40384a21888e38cc2b68470806700cc0178148935f0f8c4d74a1f93ee043c0a44a1b94ba08b451c4a19809e0522509ca1314e6201a509c4c515191dfe643819d15a90d863ca877f019a09643c1403586c200d244dc361113506fe1b081be875b0d841d64a0986c235122bfc3610afd280e1b08d5493f30d8470349f786c2280a4fac3611c8127ce1b08d968c5f0d84317463186c218c24f8c3611ad913ce1b084f281670d84059458386c2160a0a4c361029127064f88b8488c30d8401a831486c327041b08461145527be20688a69383031c1b089c1145516b600a82ff0b5a278a4f5cd8713c527a61e589e58672175a4f1c0150056064401f49ab801e0712325c0191cf118ee1168aea8c6f103c4ac43619356286c1b08a208b9b0e74325450984be13fc25dc4c10c7502be5438a00800313dc2a584bb0a1218dc2e680af0001277e04780931c69274e1c28c54939f308c638822d1749273658b8b33045a2d224e5cc37173608b460d49c9954e38b456149c78466)) (q (ReplayFast.packedGroup 6 0x2140ca8d53023a12ca18ec4d51b89098648287a50f0a097c3db41dd86c20c7452a8b6104c2097448b4195927e25bc6a94169819a27bc44f410d83ba05a40868195045f121c29c4195821a05a424589c1032a1dcc24385b883a711a42384169821a06540e9822f183205a4590876a82d32aec6dc816902b628ac17881951832201c4688c32845f04341a741d3821a06541a78e65183226543b5880916f22702086c47d02d2074c0ca822f0c2a36e455d8e6f02b6039c51588dd08fe03540c4818f0ee21dac525810c87332b146148339185d0d4e525877083a711f40e9422f883a05a20e9c169170e05a4178831b032a18546dc8abb02b63764515847f01aa06240c787730ed21d943b6825917de30bc5628c29173610342d64195832a2e1c0b4419582d206540e9815b045e11c42cc84ca845f05a4178811f0595083633d87a50f5e049c3da41dd82d2107426541d382d20bc46dc8abb02b605dc5158a3b1576065408d8a80832b05a46da8db91576056c51581d303ba0d840ca41dd83ba074c55d8db902d2056c5158db516e22c8c2458a85164d074e55d8db902d2056c5158db516da077410681d3090a120c60c88d10e92309a0e9c1dd041a2db455d8db902d2056c5158db516e2074c2458b26841b05a40ad8473150a132c5b841dd88fe11e45b84195890a2be20b4c1dd041a29b40ca876f045e39bc55d81951b720e640b4822f059505a61a9822f03ba08347378abb032a36e40b48c9514fe0d844b684850a1a29043c6416982d21f3c2408a9486a705dc063822f041a0654165816906a62a5451380cc86a708bc06382cb041a06541f889e7068f0d3c3d9422f947a132c0eecabb032a18bc64a81dd068e08bc3b743478c5e2aec443811b04c908be0bb879906a507763178c95032a077415d899f065107763178177018e2aec7378db914fe06541a3850d12da07743b1822f1481077660a8b6d03b918be52d899f0c5d1e663cc87a704a21e325b8cc1516da12e252dcb710c5f0b2c443435394b618bc1a94b71910e08340ca8db902b2365407380d502b2368c2b5876f02ee1f3c2dc8d630a1a0b2471a828f008e352a545ca8b0591221e0ca888716e21dba5bcc4890b712dc60bb8c14910f06545b688870edd2db655d8b6d0c5d221e0bb84b88733325453f8b88841b08345c784ca841b083423f8195172a2aec6f2820d08fe065403a811b182a1dba106c20d1cde2aec6dc888716f205440628e2f00a62e142548b7111ba0e625c2cabb170a18bc5c7847f032a0e8c530876e96f32aec5c2862f041a267c23f819516f11f1e3e3840b0f7d221e23f8e6f157606546dc80d91b4a29fc6c4888716f32de43b74b8f8946083623c820c9713031c160c96d06c230ba106c2c1041a11fc0ca8b8f1b12035c5c44b8f858211fc0ca8b8f192a01d45cacb110edd2e3e10682c108fe06545c4c76f06c20d4a160cb8508f20b025c2cabb04ca2db66c4801f008e35aa160c195157611fc160862f0ede104c53042c188f20b024dec9bd16310b065b68abb010a18bc106847f192a065452f876f0582068a5b6c085157618bc106819506c22b1459a8c2d013a19fa317c01f008e3a0c6b5862e841b11fc0ca81591b2a369417480e71b4603542b5859b031212dc18d820d16da25b423d8bf7174e31f46178acd005639825b6c0c716da38d2106c1591b4615bc55d8d9501ce03540c4820d05aa11e44f989bd06c52e0e3b9876504aa1d8a5bbc7b70f2e09543c24b7188f615ea482cb6f120a098443f4195832a2dda400cb6f10021f72160c4b904fe0b02528c47d069128ee1b08a5a944f357451d8a51189106565b8852d01ce05446dc8195144e11e423e807512012de616584b896e311fc0c747ef84c2094c3f74b6d85ee0b2259dc3970126061a558cba515960664616409589ae0252107cab1065e2f5204ac095041d2c86590853896532a1c1a44b218912270258ec11100651b8e21e86e29637125c63c4b0d9af21e746b7840294fb089c5cc422f845e2f141188be694a308cc5ce4a41977e32bc11a8cc2947735746134a37898a2902504c3a90d5d21de1bb8cd88e8b21dc48382b50e8926b672e8a0892271ee43d282990f3d21de15482a70ea1178e2f188771129077651d81dd14a11d4e1d48c9e87c326b43a941dd83ba244a0eac1d507c1239e686822d192d22ce26b83188863115407cc0f90861000661e8c711846304c0008c6e900f1dac4048499100d086e0fb88b303f502f646682c4817702f405d8b2904351276066849d0f0a1264448449d893a239a4e9ca371672274c6284a37946e0dfc1c08b46946f32041c18b4284ff2c4413f84b8941327f41624999973a175c61c46a793320ea41ce86a693331ac41cf8898931308ac11a8bb49183262424f48b3836e0b12155c2b7055622223e2cba3184208b46324365919a087a1b1c7c506c60d945a3436386fa0d8c59d47c5967a31741b88c6e86cb0d9463147bb8aca383239bcc2917361cdc31147a1838e0e446fe474d916638f222cc58d08b1006e00e801a879f0f3c69e45db8f8a176c62783db18ed1cde6f98c368bb70f641eb8c508b73176c6708c330a3a30da1d1c7cd07461eea1e2c3c507e5006e00d8b168b0f38dc3f3455d93322a1a14fc29f0aba2f4c1b78b1a8abb0d9c1b58b20853f2c745e7838117b1) (q (ReplayFast.packedGroup 6 0x1b60af817902c601b2132c0f31405078e250882c80db106c501404f82463704027403d807a07a40f18265009609940438e3504ca021c2d8806d1341078e01e81e903c6079c0d9824f069e0e041e281ff06be2b42114c95504522e641158bae83ff1e943da867b03fe1dda1e2c381007a07a40f181e703560d7e1af805308c61e821c0c34f007a078c0db83c5070212fc2f186df04de1d321e2c381007a06e40db834f03d2079c240864f04060f1413b8e371c690e0601e81e3035605fc0dc81b7069e07a40f38481070206e471a4381839201b42f188c30701193e327835e80db18b422b401180ca01b400843b780ca18b201ec03d03de0edc0d5834795a20d1a1dbc03d076e1b9e0bc8163018218c21dbc03d03de07c41db81ab069e1b9a1dbc03d069e07c40f78745039203941db8d0b1bda2bc4630429790ea21fc14b872e8ea72a1c18043e1915e0f82180cb9d158e0054180448d891a06aa180cb9d188a2b1c1808c3a876f14d46a888a301ca038c1e383b70afd16962d28dfb18d516965c88b3906e62cf20b2c5a502c9176e1518a0e87ef05e40b1403d8152121401e43c595fa178c624403d807a0f140c6826b04ea06ac28685db1d220d2c57e8c7d18ae2b546438c5b162a0fd41fb45db878a06ac0f9803d04ea09ac071817f0a4a0b1439d850d08ae358c1a7894515fa355c49e8d38878b07cc01e80e5078a09bc3a9844b15a212042ed444b82f2060c0b1844a8ea707cc14884bf0e760d3c36fc20d1aae11665d28c6d033a2b2a1e2c1f3007a039428684bd078a143422c8ad10bb71b7c08f85da8dbf115c2edc5db0f7d11660c3844b963a190a1e2c1f3052200f425f873b0a1a0d3c57e820d1aae1dfc5ef403d8186032406380e50ea600f41378275090a07cc16283c5069e112c56887b2878b2ae4105cdd3041500f606383c701ca0f140c6826b00a211640f681a1069e1d146228ac718722fc4015876b007911660f981ab058a112e16b818b1406002c07f835b06bd014606180c9018e039416d873b0896374c0d0817f09e607cc71a80510dbe0b121e2c0c3018e039413b848503e60b1407d83c515a2031c25f834f08b10f1613b8243128a02bc1e248df975231fc0ce8ace878b120422983c481f7030c064844b1ba6060451580fb1c691d4e72c82648897081c0468ac28327064c22542a385aa0b5c151444b846a2c4c0c88c0c832708d40ce819315810ede4cb88de85470a8c22583b7134d1b9e3d9874515510a8e1db82a308951b563a986d5073a1b9a47bc6eb075225f2047c08f11ed0f4e2eb8d0687030e041e94909971609da462c411081625c2416c82d11221a94462887e9003286c4ee4737926a2d7a1ddc8010775025604a8736823304640898148894322441d486a4817f128405f8d788def0aa44ae44598cf61ed437b87b708b21dda482c479069d237e50885d713b917363da87a50b9a1eba46cc51d17f523160a784ce9187231446148d18da60ea44a54229845208d456f819d19492026006893887032024484838119a10f4e5748bc70bae33521e4c3c907a51cde554820c879f35ec4fe436f86de0e0466743c987920f3c1ed8736879f0f241e78d18918b23141ea83d719b5231667883db19a51d0e70a8d7904ed0f4e1e987431a3a0f2c69f48c399d633d41ec8cd4899f133c27048af886a11043ad4887886a22ba324cd27024502fe32480be90d737042d3446788ce2c52324c9a50c9121a6044898090cf2adc5f681971719027e02d809e90032624572408981122fa41148ca2817702ec10e473787a2343a297ca09116912c6400852e8733045453940bd817a0e645368736817b12c426480bc8e6f1cdc05ec0bd073112c61cc84b102190ff63e183fd01991fbe43387ef04be094446c46c38d862472433c7ef11860954487480996a62d5c1b98b5a8733202426483988e93122461b439987321d22404c3990e6d1e9e3d380cd1106096443548078a6a35423f7c0cd1102096443447df806a0524230808f00211f1e01a8149009600423d3c8c504a2097c46f476b966e30f404e8ac6873311fc51e81a90ed61e9c1b083988f4f18a42648a5e87331dac0e4818f07322e6c6148ac517de27ac4d9479986c228323b5c1a9021918de31b876a8edb012c50c476b819a219c12c887e84b72e0c3f780cd04b61f623acc57f00dd1d260d7810c86470c8c3b18b810ed11b166248c470a92310a05ec4b1017919d608e88a28ce319d436286708e8b1d143ef4737835e02f206dc57501b51b86026835a87430e843d944b3809a0522191c3230f5a0a943c94195832a12cc1c08383198912ce5a7837f16990d5e4d2835686470acc1568782817b02f427641a38afe01c20caccbb19720e145a540bd883a128c0ca852d01ce054451e8abb021a02f43218187031213543c8847d094a169c6be899b03460984191875916de23fa0d1c1950a5a039c0a880bd0c86061c26a810d15761e4423f85a708fa11ec0e484b2817b043455d81950a5a039c0a880c3019211fc51e808514be1b8431781a3030e2c2c05e81fa8dc302140c48185161613543c885ee8967306c5cd84b3045a30da36bc6d70dc21034374462f89aa161a259c3990e6d0656251819483bb1f1c3d94195947a06541b08a5f0c51065661781dd08fa06520eecabb1aea28f425281dc832b) (ReplayFast.packedGroup 6 0x55c0428297010e12dc5b180a900d2032c4fb80b9016a022c2d8842b073611440354087810a0cac0ab8cf9112609d40d380ad07f211ec6b18087011602e42d883151a6a191c14e8df11bd215ac218429d962a0e6c529888e852f018c195815706920a5c594847b053a17446ce8d991b3e15c4332847f15ce16c422b80b9077a0f241f087fb0f7d0a7614b834902ae158c33283f9063202e43a14297895a018a07cc4110335018e03180f781520cac2f6406382ae0cb40ab808501ee02a4034832b060600f4056808b00c60d6451740f781ee0d3c245834d0656055c04280a91a1621e42b885630cca01a4543848715a20c6468083f9075a02e42b685750a2a35c407c89d708a20f84259878c81ef0cac0ab808519f2224c1388275015202b46858571010e20cc06580b908aa0c0c01e8c1901ee280c0d540f780ae07ac0f0874501ee0a5c5e5892d0e9e240c46788f11292053414e445588aa12341a646078c0e203224dca9d11750ef61de842a852f0334445887f0e5e0a5c43a898d16c906063d8849b03011cf657a88290fd11cde47e88cb04b224ba129c25d04a61faa155c2b1055517362e687628dd30c5c69a46df9656310235ec99b0641148e5848aad045a2b62155c2ab16d50cbe5238a44808b0114541432d90f2039a132c5230c41083e132820e8657055c06480c31cb202b2132c32b0dd20cb436f420f84ca083c35e8be2841f083c1168adb065e3262396c24303091ba65598b128dbf2f5c694822d19350cae1958343041e2b5c1168b008d7b08b46504409892e1022107c20f06860cac55546b9927a1d7c207897313b625aa1b9c37318a91abe5b3887716b9193e25a834e8c9305f445f463182a21922155c2ab0e590c2643883091159181e21f8822873301d400f83988ba72f844ab8aae8b9b1d9c3ba876502521dca282caa5032e2c92267c567181512ce3e18d38894310b4022445589162a4a21ccb590fa10116022876108721d6a07bc2890c0e03da106c20d18d508061008a9885331e043c982990f0510d625a8538884710d421f897886af172c1ab41d783ae1fca0c1c02f0305106e15d8e2087a70fbc2864381803e287a159c24f0ba5081e6b18bb083a30c3410341cd870207440e6429b81de048a0ebc2a505360acc47541cb83ae21ec0e5836716590f460aa84b306b50f16443889e87771a241d4881e872f169c6b180d711350e0639e81cc86bf05e40b18630868f06e4717432588f22c12180c02513ed04066138c370456306a022c4450201010e0388045008627c20f1c1e3111d080e101818685b71b5450e420d959e02745a14003841a000a0c1c20103050a1e4ef839684cb23a4587424182fe1f9a114c4830079000e5658ba518b231ac6118c5d167a319c00a802d000508366388c6b07a2319a104cc450a3a3122103c08f072d07fe36a83ba83db239c5e841e3916a0eac357419d87a62f6a0c0c92d093224ba01ec479183200f20afc11f1c1105765d78bff03222b52096c13b08e1040621d8978807b11e401e40fb8c5a35ac4ce40b3987a31c411a8ba480d70f84635403d807a174403540ab89fe04b2052c5bb00b6042a035c03d04ce09cc03582b9069e1812028c6e900a21aba036cbf518da065c565406b807a01ac0ae856f04ce116c03681ef03d238040c2834680db00f4035848504ce358c036409599aa0dac66f406d9b1a05742b581f31b16106c0258d1680d700f41a782670902223c24283251ac60eea028c6eb0d7204a435e403d890201ac0f881ed052200f425f824f00a20d3c0558afb00da029456885cc80db09ac03681aa80a301ac0f381f103da00f40ad84bf049e0d3c028809501662b440af40b3849e12fc0f18185030e0904121800b006604445aa89cd058a25141ad836b0f8902561a78051007a01ac0f381f103da056c0e484bf049e063413581ab091a078c0c58241000a002c0068033043a2d54088801b058a032c4a283c706b6175c62f8baf17562a9c6558ba080a30d3c01e806b03ce07b4148815b097e1cec5c38051041a2b4429682770302090c292846d058a251407d845480a300f403581ed035605fc13581e703e2056c07180511ac611b4292892b08a901ae04a834f039202cc0f7806b020206743a28753155231244cc87850a061ee20cec095016607a401e89ff1c01040604a80b300d607bc01e834f039209ac0d587451b5a3a4418040b38152025625f824f012a02cc08081ef03562b441a7815f8cf61e943da8777029e0ea42674101816602541278101069e12140f98ad1036607fa080c0b30cc5025e32189f7012e032a059c03d02b602cc0bc816301c6007c37381a28167025401e815b097e093c0598a870696078c242817902c6093c0f981b303fe08a42828243050e2b72059c03d012a05e40b1815b039209ac0d08e9106960c042f182650e89025625f80b30202057c0f781e915a2081c104813f0aee0a341a7809482bf121408081f30372193a080c2db007a0404059834f090a07cc0db85e30a0a2b1c6228b9d12aa06743c240b38cc60b6c01e80b30203056c071801f0caa068a059c17f034209d40c682db007a056c0e481f3040206dc0dc834f0bc638d431680e301662bf41af81490202057c21188c286bf222c4cc88fd054e1d2a04ac9130129057e39b8cda814b057c0528087030d))))) (q (q (q (ReplayFast.packedGroup 6 0x35c40228a25028a15f401c840502d201840e982f500d60d740b18179003e046c0a0806502ea03ec0ff41418916075a01cc0450906074c17a835d01723a146a885fd00723a0c24581d7039e28a4518854f0fd100e60b18179028a051c1db8039061e371a022c13b0ae635c4035857902820f9c1f680c7085a2a6c2c08147004617ec36a804483a715cc09d81d30832007c1818a25028a15e42c08573028215f416a83e707da101421680c70546160c35c8a5688330d742b9857d08fa14ca0ebc2d705aa075c400406b82c605e42c08573083213ac331841906ba01aa20cc5810ae611e42774369942e0da4518435d8912058c1ae8437091a27645168a0d13261064512851b0686127c31389e2891b10dc1ae82d905aa093c73f8360886f10dc2988e6e886f0d74246441985b2358c0b181790afa0b5448443f785aa10621aec47b07ed0bf65d48b4303b63202150c43710450a56066887104b222220eec2d7026a04fc0798300835b075c0d681dc8517000c16141dd91121fa414a887c835b16fc15082ad10e50676030852e81670bf43c24003818203140d680e31136374c0018aff016606b407182d7018a054406080f300061f1c6b4827504de226c6e98add011e0af418c828b072234142448481090e07ec1a581c9018e018408e8d0912422b440ee819c863309bc6b140b3835a038c44d8003018a03046e9847f15fe0af4059811d094608a40fd40b3835a038c44d80c50182374c0018aff057a0724298847f00c2023c68484a30daa11f469280b3099d0bde6b1828a800705440d6827504de0b5c07980c50182038c44d8dd315ba01840478273018e127415e811b023e05dc68482f70c5a00c46b48817077e281c2ba856b06ba270c58883190a62000a18ccad10edd0bde0d6826f093a047c68480c50182038c44d8dd304ea018413982bd02ee046c0a882d701e62b7404780c700160134272881d0e860bdc29883190007358c25184a91aae000a17bc17715a226842418b94835b06b40a880c51c5e325424e82bd021a12ac6de82f6835b054416b80f3018a38bc02581bd037628ac08684b30a72280c0d644b3821a11fc548449d81e6358c144446f845a23621d6c6af16d10bf6259831b0f1a11bc3c382fd0f261e1c21f849d08921e2c25e84870a1a0eb440e8d0e875b0ebc1d644bd897a2a5c68c44bd8f0e2e1c57a449d9c06143457a8d4088df12cc72b831b08de166425b849d18f112ce25980cd0822031c3c344b38c1a1e32246c2d905aa09dc16a82d90f3111ce19c830682e30054119819902e1119e03089748863046c07280e30eb110be24681b0885710ac15a82af0f0510ae37982a90de9108e19281fa879300ac0c8832a8787101c2018575085e0f0a1e0c3c707820f221fbc3f70355107e1648aeb0585102e404886287f306c408643e5995232c41b38ca6835b122423d81ac87c301e46bb892082f705ec0bc88be863f0b2c1558c2681571c5c030866b08461c4c05584cb0752130458340ab8e220c7c38b80ab01ca1c04061806108e601d42658de907de0f8427f871511f209d4139821d02ee0ac4165895487c30fbc1f683e481570c7c3808061021a2aec6dc871102b602ac515871708e61c0c03a871309960f8426083f90e2a13fc12a8ccd07de06521fcc43507de3422055c70702b602ac72a871481572aec6dc815b14561c0c18f87170e0202ac38680610cd6103c27f82551922330c38283ef02c10f86086831f0e02121c1f684350e2a1c440b0871705961fe438240ab885602ac2b683f881570c7c1f0870701b219343848e330e1e102c38a870101561c5a205c31f1c2a1c441f18d0887c30184335803b0dde0f8438a82750c2a1c421f0c31f00c219ac01d86ef0e0203641f087130ca61c140a7825f0e22056c51085990e2e0ac4387847109fe150c21982e487c30184335803b0dde125c388858d0e02018433586150e2e093c135827109fe1c0c382851109d226c218fc0610cd61c2c38883e108461c4c218870700761bbc18f87150822102c3868615049e09c420487048817108c389870b07c210c438380610cd600ec377831f0e2a125c38b84fd083e191430f84c109bd0c7e21887070e161c4413a8615152e1c3420587170e26132c18f44318e2e1c2c38884670c2a0434386827b0e0610c438884fd081a0bc4030866b0e0a096446444678e2e1c2c233827504e21c5415582cb19fa14346744467849e1c4c38886ef1b061c44030866b0b2a167438a870509fa12640a789b90a561c24206823f0e19102620489b088ab12240d84431970e1c521f0c711086201841f044518a2e14ea218c41d0e2510ae3898423883a1c42050c4e10bd616cc2ff8a7101410fe66c1871087c30ea4335427f886a043210ccb1104fe26ac10c43bd99ae11721d8c58b0aa90eb61d88e150f1101c60308070826f111c1dc813708e215d45764353883a0cb623388c516290cae00a8e9c838b35ac0e281c31ba6226a0cec321033a108c6994315914619d46f740f7898e03da14eca3706a50a5e15f81fa834f35846e081be82af085440d40f7898a246a056caa30ffd022e2a6854f1911021e640854b190501ae16c82d5097a39b43cc406195360182034c11109e50186031832b02ae031406080a900c239641c04063953638c407b806308fa055c19680630656) (ReplayFast.packedGroup 6 0x34aa1b3ca8700010d461a88b87108d0d461a8841d108d0d4642688490982018434a83a906a20d761928c6e86b30aa41724351909620fc1a8840f108a211c030869506b220e40a7841d1092125c1d58615049e26c41ff882f0bce15a4320852710990d662e8884686a3211c1a8841d10910d4641f8351107216f426c84b71636212a1a8c0610d2a20fc1d5884b0812097c4174341815605340a58686866b1aa445088810802225a00cc0190ed9069e00c81a680d30064034430180320c02198c01915210c5600c8b72861f00641e841a38032068a08cc0190231025e00c8096860700643e342fb80321f7a17ac01911b90b6e00c8adc85b3006453f4033803200ca01ac019006906fe00c81be85af006450142d5803227da163c01908c90a8e00c89f0829300640a4429f9c660ee45f5429b994e32bc5dd8ae113d232b214cc0190eda071a149cc150ed21d9c3b18765052635ca146c28d04de14e413784ab02190a3623d848904de0fe2145c99f05160b2a050c14f099a020405089b085132cdc1c18c3885030e6c0428920848300640a88a68845b09046e241cd8572116a0e5ca2b0311065e38c882a812713b436a406d81260332000cad1039a122c5f98001090a32141ba806c80030734568848b17e6065c2428bfd03962b440c68000839b2b442458ac9090a2b4c1ba8aca83970e0c2824001800205da0e1c1a1081506462698e3d1675058e0308332821300640e14101887a150c076814d0bd617942dd85e10c3a04241a883710761025614f81cd039602544a840938202024a01cc01503220d0c46040198032122c140401986ba28d44ec803915e60a2451689bb00320bd4505828102c608b427b8a250a3a11bc325831b07ae11a4514428988fa0a0601c8a1113760ddc50e427980c2173a132c51f033e123a04ecb47013a31ba000c061000108f6030867881bf065c06f423189321ee20f2c67b073e1eba04ac36f012904861fa8414809b0134047835880ef011c09081e500ed08a60308040844b00e4218422380720e62100c03913e500be017820083ff01844da41f1899208a20f7c2fb145d072e0b581ca80c7018c45141d1800a07420f6c0390eb107861d4839f124507762238d4e83af111c23541d38a860b920e1c76d0385073e0a8829a830309d429c417583f60aaa09acb450706314a07dc0fb09da12943ed865301f6166c2778b75026a021423f841d07c21e3209ac4a50269050601383e71bd504ee22b89d2826b1f6c32980fb0b3613bc5ba8d771c22056416a808508f611f423f81351a6a11844ff828102760e840f685230672294a09dc079163e0cc46a6413588fe11ec32980fb0b3635dc4cf808502761f6c32980fb0b3613bc5ba899f1c2228f40ac808500f2358c071841d0d9a0b544e4809d139a274415c860481f703ec4cf865309ce04d426984e7010a120c240890518321e1409dc67b0f6e1ebc3dc839f09fe31c209ac7db0ca62dd42428abd083a04b62698085064a248208ac42b0f5a1e4c15386fe81f711e42c240db86822b32045c19f04c9021e1128c2480e729341c440658eea0116362808b010d0106020804500ea0114244811b023a0454087847f1b6e122c01c801f073213e403981430092031c07183971456036429c80650782116c3fa87ef07c9024e60e8c49044e309a035c31b0dd101960ee8288808b05d4000c039003e019407180e500d60e0400086e70a6a376a000c065000209bc035848b08fe122402281e103d602fc6e38c19069e2bf463e8c8718ae31d41e58180800307ac03280e3003e00e4072857f03de0784022848908fe122c0358d63144600e41c0813f0afe0724006809300623a141a5846d06b20ccc1e183c1000101ae01c806501ca007c07180c703450196244804503c207bc0f5801f00ae0ba403580b70b4e11fc245821d00ca036c096828d0aee24442c38a05183203ea096c06b003e02dc0f581e10b4e087403280d7007204d40d140fb8e8a03ea06dc06b016e07ac0f085a7043a18a42ba8db90519019600f80651c7e1b9c06d406b88fe122429c806a820304041118231184903ee5638c27188a31240cf851f0fa61eac3418d590b2222ac200877b0e761ef2035c1e103d612242458c190b720ba406681010f2a09846be82450aba0d2a022c1ef08fe13b2021c039003e010a01cc039142201ac4ec804500c225d407d80610c02011207dc1ef06d1011602280fa80d704b40b580fb00720bd4035835d05ae15cc09d82d90afa01845128471023a01d418a85af007a177c0a08e5b019a1484506414780c201d2096c3f7027615cc07d8471007228440f88061028d03ee0308039025a03ec1638a11028f25d41b4414581722a7a0a0ca5d184a058c527823d0b5104b607d811d0bb503ee01c82f514220d7407d812d13b2007451a8a0b14520f6c74b85c506fe0d9c30d8a31142e18ec19a854d141d04b617a835d0b3e04b416b8a35141628a44fd8a0f0a9a09e447d412d83d60fda07dc18d05ea0d740b1857305b215f423b848513da289429b8a35141628a45188a0d047a152429088e2807300e42458476808b15cc096403980c215cc09d8039008a11c4030803907da14d4742403986ba0b5401c8a3505ae0b6408d8a0f1c4e0a641158a0a808b01ac2c088a31c320b6a01cc04500c2201c20c813b0ae6)) (q (ReplayFast.packedGroup 6 0xd7444540e1974a31c40588c6718d211f46268acb09a217d430d833f187a10cc1f980b70bfa169205cc2330a4239dc0b840b188f202c423e8252816311e40588c7107c602e45d28c6918de11f4626801d159613442fc85c90a7a30f42fe8900816312042438c4d011710940f74017959631346f180171846022c616816505e602c45fa85f30b4617d4308833b04ca147c6348c590242266a045c0b7189a070c5fa80e10476087200bcc4d1596005c616808b02ca313417985f30b460cec1158c3d090a31a428e80df17ea06846e1890081170bcc2fa861b091231c427b81a30a0d005e6268acb05e617c4301833b1bc6124c00b819f01622fd40da888b02be31c41f48c6918ce022c73d8c5907ea266a0dac22702cb1224638415f8a3e057a0b0c4fb189a31a42b3816502c1068e28e8c6882cb147435940e182ca0bca039c9df076501a60f884791bd203940718061064a13c407d807304ea09ac07081a3018e031457e850d00d231242f18e3f03fe3702034c0c1018a09ac0728485022201a40d580331ba6062a0d1c7450d9a04b4106876b127a0b14395897a825b007c0d140e188f202ba039c47900e602be2418c1880e712040f880fb08f237a4072832500e609dc3d98001048602bc148880b049a178c0f081e91b8102be0f880fb00e609dc23c83251bd21ecc0008243090a301c22c81b501ca038c0968287080e15841888743015e26dc39d852501c2109c3958b2e850f0cb44cd8287050107c60f884ca86ff016c02e80aa86e7137c2da809e86df205402e86d686d71b043a3421f8aea38fc10f43698372061a09bc447026d0d661be8b4486af0e9c1d286ec804710a44fe8022868b1f4421f87be810f08cc04340a388f2028a105c019041506e623f84a7021a11e426a808501f62aec6ba8dc90f2214b40dc80e702a2228c086852d01ce05442f74337888a12bc24a4335844622ea198c21107210cbe6e58aa11b1d0c5e05b8990833f31b40cf8aca86270b1446682ca861f00c403a42e395fa232c44588ed04263092112c6730dc61baa0eccc6f174a07240ec8a61044a30f20bfc17f0a490a86071810c8267038c2924099813204ca14fcb110236305214dc15100320712129c25318de0dcc640425384a631341bc8c5084a70dd44b14241818a0902110c4b104420a34129876904a21d9212bc10f01e6126a08bc11700d108863ee87630962095c14687d88403018434441e18bc621943a2407388f201ca0dec0610ce504de09b856d0ad60a7a0b0c33705fd057e17f8de10be611d431241438a920f5c31d40e1862e0e3416340558b4216aa025c47d0906122c02a80c1018a0714078804b05460fe202ac055091605443708bcd0292038c1fc405589160154001848700622c441e3844f01c2208a02ac1e1078e00c4227848b02a2050c09180c1018a121c16180550292374c0af80e71b2a09c458882d7000217320afc27304fd050e1e38031089e122c0a884870222075443582a110d21f8a09ec30f134103f60638dc68063057c01840e1887e2bd46a48d3106e22dfa041c22106d900c6189803080a7053c3fe40318caa014c211803080af374c0dc808280a70184018832502a2014c111815f00ae05846e081ad166e311c1c28c4280af031406080530232374c018806102be04f413d808f0626088c31580fd018e0c9402b835706c5015e25c8e1b11f203840d68057077e30fc620847d0412204209ec0c50182014c08c8dd300c2044c189822302be00c419281511bb22bfc6b1886500ae11f416b85d10c1a0d341a2827680af17440d683ac80a700c402b815f00a5015e23f8a8480a7038c086805308fa06c2029c06102a200c420e813d01ae038c0868db5066203f40628d6b01aa050c063832500a6358c4328bb1035a1cec0de8057023a230c17141bd81c636d406b815100620c9407e814301aa03146b5827f021a063409e833100a6358c43281ad01b218c431581d5135e298c14d40538402014c0de832e81fb031c07e432f835a0cba189c48b08fe0d3c01842e3914a220419a82ad0fc107860638a9683a705441db810f006900c60188e08810735ac0a44031889a11241b781e1170e0d64189803105ba1124226843300c22bf40e988b701ae098408c82e3018203146e9808f081a163c420891f0d9224cc4a9839f0105074e16e8afd0c6e0b8c206893b0d922234499814f0552074a171c0cd12821b444a682a9029e162c1718db30aa50d6601882dd0892113421980611262249c3638929029e150c1b4892f06d61cdc57e835911150dae49882dd116e098457e86f711150da6018844d00c21b1c0a78931000623e447688cb0a26222a189c1e100620b7422680c1018a047408f8a970626038c08c808f170e2bf42868d1916f633c41b585e306ae34b2189c03105ba113464a8b8715fa143431b8cc283c3054408982f5089a2a5c69a403180621744226815102262a5c0f08369192a0bd43068d3505f718dc61741e183c20bec18941e18182031403080e30232023c2268a9700621744306841d1a6a143447786bf03c234da018c5d100610c4e0a880e3018203140898119011e00d4189436f85f60dfa018c44900620dbc53d864686df11341b7403185f60c5c06a803102310bee06c81510182031408982fa86ff036440e840286df2e1c47f436982a2) (q (ReplayFast.packedGroup 6 0x30c2091c1110026054418a409580020e8a01fc013054200fa016c02d0062120c192880508f2306201bc11301e606b43038c42805b004c150817700c20cd2009c02d018a030400980e300c200c40a98119011e00dc049c32500730a0400b402d802601a4049803902a603040a88061005a01041af81aa805b048c0fc80f51bfa00b40fd40938072004c07180c502a201841118dc1039e024c0bf8aee8127054401c80610026038c111812301ea03c46e0827104ea031c01881a702c2120c1ad8485012a024a0b0c03902a2018400980e30446069c6e0827104ea031c0188519012706b402ac50d00f2181c67a403f8182031414d4039807e03040628013022e374c0888153007206aa01fc061018203140098117011e054c0188485006f024c00b402d89160db2009c01302a606c2009c0c7002600b42868153018205442458037023e044415d85a7116e34ac1e0834f05c60bd4190403785d2004e009802d82a6005622a8180802705cc0bc803702c2031c2868153031a00c40a8806102ca05d445b8d2b185e05a436b8013121623544ac814f14de2392009c06115ea32f45718ccb005a00540098bc100822d42016c02d0c4200fc206805482eb05d40b280c7006205444b28d2b12e610346174175806225fa0b2cc9500621e9a077c2950d86094412f88e280970304122821f0c5100de0a88d2b018e14340188061009605cc0b280d7185e05a401b80410236081a01bc165185e00c406380c50182054406b8061006e03bc16b88b3045a0dbc59a41658182031401b81651ba905ce0a981ae8097054c06380c502a222dc71787ef02e606bc06080c51baa3a441ca84d7045a01241aa804a82e705cc0a9834e82e705840638031065a22dc17d416f933603640b7416182a605440d881af091605820b7c0c1018a00dc6fa8165811e09020b0c31b1a561af20a9c4ad02a5057e047800882a7129c018814580c20ccc00b414399920acc617413384ea10d2097c4a7032102861ce80a0801b00340e8412b83920862090c35711a1025e112893d07561d72037c7cf0ba21f3c04b806e81c3130421f80dd8f762e4a037c03100dd025e20e87ce80df1f5c37e80610fa61eac4d486828073054445b82d6804b11f4117401d829a053c3374005800a009c04b84c9007900266ab8016800b009403781b108f60094037800900c2262c06e8087000a0bc400e4005803e009401c8121000900760f1801c800b00240628061004a01bc0d881a9131603740138005031635f4124847b010e1ba443f88950d4a22444d4872e8013009400f803900120d92037c01f004a00e40fb80dd000a03844e0818f030e080c0c4812b00de06e425b412b804a0384002818f003e00e40c38121818a086a070c01f00720374013812101c2354c5bb8d9504c1038601380e118310486070802718320014004801f004e009406e803901c204ac0fd8d53024201bc06283131ba104ae0fb83651832354c0908203048d04864cf8b3081c3009400f803901ba009c004836508f6021c692878481530da405e403988f2009c60c8025138206c406e801f007202a40f2867b0f660ea46c887b481bb0c9404b40879396021c53e8bae812f007c013890080df165c13488db13f20a0c2d3404780c2010404b8047003e01bc17580b70389025e023809701ba228a04bc01f05a6025c08782eb02a602dc0698149011e1b5400e40978c86275451c8a8f1bb9001e003809681bf0a440ba40c386660e4c49040b9819238d4061820a8163162c0978552811715142af894280f31cf440940778f0a1e943cb84210f3d00a623c8900802f00742458029003a159c00b847f18d900e6242801c8053122400ec01d090601e40458ba518da31a403b8c710a3a00a461189cf1ce218fc2e489c5159500a65658c6900f231b403b8c710a3a022c637801d00520fb463583e718ce13d410b86390b4618fc2e48ba501620d0c6d78a1501be30f44c7831717e900a65d2807900ee02c46348c6d18e2147400e802708b2275403081d915960d0c0958039065631645fa8029026629d2058cc6918da31c428e8c2d0a72271a03bc487003b01e422c808b174a313460c85d703920074418898f14c20bb461e401d803a01a40458ba5189a01e460c84590bae07241fc401d811631345d28079183211641ef85f90b9200746368077017230b40b780b081732e9403c8c6d08b23064626808b00ee02e45fa83070902118c4e740b9989a0074248816101631204638407780f23064626808b174a175c418898f14c230f400f8076811731a40588c4d0ace0f541e58c6b18ce022c05884810acd02c6634848718e20f5c1e68c6b18ce003c241814506c501e663480b118ce01e41e580e080f302c46338ba518d201e4616847b18e213d405c407988f611f46928c4d00f22b2c5d289cf0b5a2fd40d2840a80f32b2c5d28c6900f2063423980e188fa313203cc47d01c231ac0a18c3d023e02c4633812118e213d45658ba518d2313469284730c462f2403c81c9161a0b2c2e888a700c20c940ec4143974a0384635812118e202c463384f51596050c6bf847918dd050e5d2801518d218f431f85f70b9213440b98c4d090620c2090c3ef1b61038623d80e0817302e456540e1816211f421983f318e231345d28c691596349426885f50c36038461189cf0286) (ReplayFast.packedGroup 6 0x175440d80350fca0b2c12f8331046d00d605588270ffe162c0a687f700ce1f92019c2630932260c173856909d100be017803300620d12019c0c7005f10e42198de88057125409283fa8033018407280e303d9004e00180428023262c08640098826005a001c1510056006415f8e230006120c01e85dc80070064017802b052e018406080c50006023c09f803302a200ac00c82bf1c461b2c0178013018e00c408e8011006a1b540048abd14a212da004c50d07fa0d1469c4003806600ac00c82bf005e0304062803100c200dc0878009005600bc01b810f01e2006415f800302d900de00c802b057e0a8c17440338056006401786e7052d006600c8325007d00660a880c50182004c0018019008a00dc017802b006201840b78047007e00cc02081e700ae18bc07a81551c4e030c5dc8ab1016500ce01580c50182004c00c8ddb0065011e06080c5006201840af8047007f011401580190dce00bc00980c1018a05440fb81fb022200fc7174047818a01140158151008e0d1c00c802b00671b9c01781f30026054408880330395011e01580190dce00dc0178013018e054402081f3022228ac225404183ce0102022c02b00321b9c01780130182031402284831bb6045c0fd4045803200ac373803700d2274a00cc037008e0064241806901790066015802f00320112023c019005e00ac022806102a2004c062804700960444015802f018200c4241803d02be063c0a482d901aa01ac3d9404b803200bc01580450032011c025802f0056004c018848303e600040e983210f65012e0158019005e11e40224047803200bc0158325008b07d408d81f6803300bc01580c1018a00c40a880610032015c08781110013108c18e88bf0011006601b800300560544022811b03ce011c025847d00020a640e380e30026031c01881510032035c06c85390581012e01b8045023600ac0f38487008f000c041404580060be40a8802b006e010401781fa808307a40274037805e000c0158013018203140a88113023e00dc19284830082011402b829901aa038c06b80d9031e389c0358076808b00ac063811f01823a1401781f28083054400980c5022600ac063811f01823a1401780330c5a07cc01fc0570032035c16d4037805e00ac06080c71d0a0e3a017c0030056004c06080c7018a00c40a8806108fe01042428489006e177401f802f01ae14b406c853900020b0201fc0030026169c01b803f048a00ac2ee8489090a0184020847f0916065429c8360807f00dc0628013018205442968ddb029203c4717403782a20314060802b00060184020848501c600bc245836d179a0134151402f823e04640fc8dd30531000e01580130182031c062803102a203cc00182bd007e00dc071804504ee00bc23f8489062a012c00083fd12da31f2017c0c1018a03cc01b82a3011e00ac15e8031005e024c0fd402f81e603140a880c1006e038c04483030026000c022827700560af401780c7009603f403082a3011e072401881e900aa0c6c02386d5002d0156196832700a9022601b802b057a07cc0fa811d00d100be03080c1018a03cc01b82a3011e00ac15e86e7005e07ca023c50d00aa1294023816912da2aa455a819310ce152c4b283cd0ba5011e2868c0307fa011a02ac50d15fa0cb4023404b94020c0c05f404581e600dc01582bd02a20bbc022404797ce2c3c1e48c08808b099c17b403f80560af407980c1018a05446e98619145602ea01bc02b018a054401f8485006e00ac15e80c103e612741af804a807f00ac15e8061007e07e402081f4807f00ac0628151006f06ec717402d831e11fc000402b80260a84015802d1576226a016c02d00260a840bb80c1018a054401b81491ba606fc14f802b007e046c08f802d018e0114023850d00f220646664047807e267c1614045807e030406280130542054401b81491ba600ac1618123133e346c372825a807f004c15081510182031401b81491ba606fc015802d02ee0ba40d68c27053e088201bc02b02220ba408881130056004c0638031035a00dc1108607196100de088810f005a004c15081770182031414d81d4805700b400982a102ee03040628151006e044c08f81191ba600ac01f8003051a06fc0d68e2705b6261c149403f805603040628013054200dc08c8dd302ee031c742802d023e12e408981510a1a01e46248323062a0572015c0610182031400982a1006e04640478dd302ee031c742802d023e12e4089803102a209cc133855901f601e416d8009175e2b540ae8bff063600ac1954037805a004c15081770182031c062803102a200dc13982670ab200fc6e982a3022e27d412b804500aa389c30380890fd100fe0bb803f053e04f201fc1bf0576011c20d4037805a004c1508177018203140a9803f0182031400982a102a200c40638177006e05246e9802d0a1a11ec001828d062a0a6c2d3800105860a4a0a9c29b053d00fe01880c7005a00fc1618003027b01e43038c82807f011441140378222095c01b402d807e00b408f8069007e00b400980c1018a0a840a881110292374c030808f006204f423c831500020e8c00b413d807e00b400980c1018a0a840a881110292374c18a80c7007e00b400980c10542054420f800315d6046c08f81770062054c19783cf090604f20a9c50d128a021c12283c506c2)))) (q (q (ReplayFast.packedGroup 6 0x15c2e5803900b207dc04b82cb005100e6245847f069e00e205ec353071501660098058812b11f405e4059812e11f404b8095017a14b470b805882a3000c38d414985960aac563413986fa005a073c04900e103560e48064811b000c088408384522702011c51d09a2183c011407580ea01ac009808880eb11a46f4406b8c2a056c5c380e70d6e05042e88de901aa11a4035863709b9001e09b823f000d0026004864e800f03fc0ad8031058e001c0468091010601d207ec139110a03f40a1c3a9002d04e620e8882800f04e400340818296020209ec26d08a10066001801882030abc080412583920e1a088c111027a04920a0c479090a120402680778a7206c44e0807680db14e42dc806c8193032404c413b8d6e358a064c04d05e102661928057028901ce004834a801b28cc02b8d670b32032400184d3001a01cc09d8e1900e101ce001845700e6026209dc05713a501ce71a835500e50326001801f004e032409d413f82b209c4695413d829e06f2098c3a7074a02ea097c0fb14ed01863a08c7c803b018400e400780c2001a096c06114f101460308050824b01841b5412380c20d02090c0610775047e03088f6823b0184090411b80c225ba08cc0610ce1045e03086a68227018436e411180c21b02087c0610d51042e03086a0820f018435a40fd80c21a8a07ac0610d4903ce030869e81e3018435540ed80c219da072c0610d19037e030868481b7018433640d980c21a3a068c0610d39032e0308690818f018434b40c580c21b4a061c0610d250306030867c817f018436d40bb80c21ac205ac0610cfd02ce030869a8163018433740af80c21bb2056c0610d3102a603086ac814b136c1ac40a398522e7c0cc8ac88137097412f806e80fb13f4287840d0b8101ee04d807b00fa0b3a049c14500621d3c2e88093120500ae21e814d042a00ac15783711345026620e8452812f015c276409580ae21ba049c0610d9e016c44882a7066e252a045c061170e0cca044c04d1201020602d808080af11e402b806581160134051405f80060b2a011c3d9082d002623e80090045009603086d4804711f40128089090e025402f800304ea122c1398d0900c2341403280230125019602681fb01be12e45818064812b009413980030112121c23e8d0500be26b413a848b1a120184049c0170e7e025c46f40098112009413a80931ba23424030834d0f3a0022049c0270006275418c83f108fa14e2004c0010011022601280890126164c026847d09d5024e00b8469170e11f4012827504de01841a6879d012a0094234847d069a009c1f68003019602d402f8b8701ca0b541c68a8c811311f4526856f0006360c044408f94d6065a045c04d021902261f58456810b06c40374083800a2992040c39f1c1d01de2dc806e80eb06dc4a24029809a07ec0144069930e2662009c061002501660428b0b0151013e03b896900c20164017890d00d21b64001875502962284153825d009e0b7a034c003088a1d5202cc96100ea25a40018755088a25a403086d900d200d44c285eb0b76000c3aa82b700b2042a03ac5bd121901a6034890d0b7a2582034c069011201d2034c2dd00c21b64041895b0112259c28780810bce17644b0808b00fe01a41a8408b8112259c04085e70c8217642f5808312b6143c16680610db2000c3aa814b04f6235c0688e530d7602640bc821101d603b447a895f128a0e444b481df0356228424985268107020c044cb8712c1020e041815b12c1020e4b089691142000c3aa82af12ce02042f386410baa018436c814b02ce0c2c083850d0c8608e4108895f02d6020c496823f04f634ac46b812911ea03fc2a3828f054606dc54c408380061d5403086d90296041c4af8d2b04d6235c28881290a4e23d424980ff0a8e0a3c10781b7085d02062c780030eaa2df445040778ba2258203ac96704be2282034c0610db204c40408069129e235c3f7817a80d301fc04083510c92253a033c55b0aca138a02fc003028101360f883250099015e26484ec8073107401c4055867a036a026c479015e132420e80e500c2000c071812d01f6000c165874500c21dac366404580c20c3a017c04d00aa1f2402b806f0a1e00bc3e0840d00c21a040a5878f0a021f3402287a9054e097c2e040578f9a015c02287a911f21e6a02bcd090f1e01143d482a708660184340805b021616dc3ea85e50c25015601787c10f9a056c02287a90faa110c15780551c2a0ebc695824f0c261e3c2f385eb0a0618242dd855107ba0e0c08540558f9a01143d4806f0c6a018434087cd008a1ea43ea802f0f82110c1578613009f02942f5402f805e1f32026c0030df5012e285857a805f00c437d8045005e1f2c023c4471bd100be03086810f521f5415780ed005d01164cf806f008a00d43ea805f0f1d0116169859d00c21a040a5829105721f543c787a3133e01bc2358433011500be3d4858b005e171a021c00313a901062538a87025d00a623e8085000601d4014403f803e393201bc1430a7201ba01ac037101e207c5c38034806f00dc3ff881f104e00c405580610d1637a41bf844702ad00f622289be806f174440f4035806a1f9441282f104e21dc4133850100620f1c32181770a1a06240ae4035806a2e1c41240358ffe018434580310156052c41380ad0886125427e85e70162) (ReplayFast.packedGroup 6 0xce013801d002222b401f823f01422272015c03300ae00aa006c00d00ca00740a782dd0022133409380a11306045412c827b0e5100ae0328011015e04e4015804700ed00ce287851b00ca004401980af009e04e4206819b076a04845b7827b005d00ce032801d006626c42f3864100ba017c4d4873280bf143c206852880bb007401989b10bce1904305800d07ea163c0138011114a103422f897709261e4c13d805d061100ce28d801100be00cc01f405f96de0b74008878704f61fba019c51b0a1a2bd420681410982351a013c07500210076019810f002200746eb8031023203f401380bb001a03840834033803a00446eb80310162056c07e810703ba017a00ec011020e007401884450161007600885d101760034008810701fa007406f84c3055a009c06e401d81fa0334008810700ca02c408c801d00da043c57a803300de09ac12780f300fa0b940cd80f10a86151420880a90216001c07a406f819a03f400e8011020e2bd4019811904f609e430a807d01e100ce07e80bb020e16240068033047901b603280fd002202c4036824f0d6e09e2036c011020e184c080804701510196018801080af003400b401181320044004400d801a03345c38152801b0ea400680f102a6041c0a084c10ba203f40188de90162015c087844700bf00ac05440578a360f1c57a840d19f500360a983a9001a045c11f80f4808b174407e403f85ba2dbc077827b0f25009e018801c804300840fc401b806a00060e480030002019400d81c9097200fc60a4001839204b4000401b845200060e4808901aa0a2c004812500da017c0ac80270002150400d80451aca391c1ec8b11001202240e485211c92099c097831b14ce04ac17f85f50c36000c07182a30382042404880b90226013c261809f1c721d5a013c06d008a359472380091c9614740924001808a01b46b28b111c8e002404481c900be056423e8e4b00ae1474138826700de00040c181850006009c545405f8112072402f408980da050425c404580da011424084b8808b011403681c90282017c0018b1103920564178899f1b460b2428683d30ad60a141f484a105f901b623f806d09160222036c489018a033c6b1806c819f015c0e4810d035e05f435b8099137a1462062c1c9091216e429c80cd00062aec0628041060103160e4800302b20b2a04fc1db0c762cca03dc00f1201019e033806b128d019e0498167120e16444a380310ea219a40628667049e26c42f385eb0bb216cc0b6894d023a019c0b4849911a6144444a80cf00a7016c04f807b00a5019e08e804d0012059c48380c50126093c4d885e90c3e251c018875113721174033892510861cec0a281b3036e09f4479416d970e251a0b4c09304de09ac118894c82cf024c0b687b902d209cc4a68499025e251c0188751018a016c0b3416d8b7a251a0b4c2f1128d059e0098b4482cb05945c387d082cb00bc0b1c32502631304004400d801a04c2039c00d00e5024e006809281170034045404f801a013a017c00d005d05860068386806b003401a415f801a170a092c00d0249055e006829c82ab00340b14153801a067208ec00d023900960068024822f003408b4145801a284a09cc00d0e710486006886c823f003441d40fb801a226207bc00d109d02ee00680ba81cf003445440c1801a245205fc00d10b902b600680ac817b003441b40af801a22f2052c00d10ad02760068722812f003441a4095801a25f2042c00d10bd01de00688b080b30034429405580260116243847b009a002400b834f008a2d141bb8c52808b003426d80550125003e01b800d097e011423e8059090e01dc09c8b49002e0d8c052800f167e0f341f6804e80ef04e423e805916810176182834c808b11f40228059890e0162022c13900890166009805780ae05ac03b405780ae122c5cd8baf0a3e14e44e0808480af122c5d5404596860de400b4039897207ec0018a27007202ac15a805b01c90106006814100ae0164004809501ee0a9402083871cae051c16584b909160eb2020c0450082003402c81410012025407b82a50026017425c8c4108fe082202ec09500bd011602c8141012e00340a080590012025402b84c5015e0174018804500d60b2c01c4097898e002202cc00d00ae0504004809500b2025c04e838704be00c418f409d812e015c13f806a812f025402b800d0282002401a84c101ca00c402282cb06fe00e204ac5d100ad01660068a4880af00340a08009002e047c2638120808316e4256810c80732d2459b822b046a2ccc58b8d6304d605da01bc141001100a60068144804308a40fa4011801a22e426088b480132b4c00480110916002601c8abf0042121c0048013036200da004cb470052008401c8abf001a121c6448039190a31ec28e83ed08d20d8c04e800f18e60f340608009017d00e623e80208053005c1bd8c80804331ec0108a2f08ce094a010c0291912315419c8011175a2c644e9802107be17d430883d30a36105a014cc5500222eb426885f90b9205c461a8013120100861ec83cb19121094639401198aa24040f780210006039a006c00d00b2015c1b1400d812e003400881b90082003404a8096801b025c00888c708fa015c1298011001a016402b89e115120a8c4ef838d0c8e02f2008c5cb007200a402c805703ee0042014c00301f6)) (q (ReplayFast.packedGroup 6 0x4c0a440418026010201ac01300690126009837e808f004c03c404580260432021c013014d00fe00982b08077004c165403980262962019c01302ed00be00980e4805b004c411402780261fb2012c0131041005e02b802880270124013847f0026000c19280248027009c0098057002d004e013800f064a002623f8009000a0e0c009800a804f003c1a7401183fa0042002c005173d00860028ba6803f00145ce401d800a2a9a00dc005173500660028bae8017001458b400782fa001a002c14100320034005800502d611ec04340198032121c60c834f003500660b5800b001a0014043400b801a004c0078055000a05ac00489cd07062d52002c00f003a015400e804d001a002c002816b003e0064017401f809a00840db85a6801700140b5801d009a003400583c708c6009c23d802d003e010a013c00d003a01340b580050016118c1e380550086306400fc01f0072000456383c917e1002e013800d003a0014005847b0e5a00b4000816b006608d462b815d0bad00ce000816b00d100b636f823500c1002e006801d0002001405b80551832218c00582350326175c016400b82d62b1c55485d7001500be0048039051100b657b83c91809009e521801d803a034c70b401d800a05ac01385a7021a050400e88cc804f05ac0d8847b02d60014513800c804b108c00ec5af00c5002e1e48c00800b358c0018d95000a05040b580130625001600e800d016e043400280430006002c6ca86b70b0e00fc02584d701360094616400b803a04340028043078e0004006814102d6365401f802701362b146178c2913ca00b40c3800b00e20c4a013c01d021a365435b808d007e035c0038141052205ac1258a87062634d4013849300ae01941de8092804f020c03987b2803b000c135801d1b2a0b2c0b581b1002f017c00b401d82d612ac0d8401b8126017400440118006004400e800d0002048c055802f00360c6c40180e50cae1964013827b0fe20944023402f864a013a00ec01d003600742e880270002000c0558201147e001a013c001104500762e88007000600744cf81cd027e00346ca805100fe00bc3b0897311c225fc47d814b004d00be4cf81cd1b2a0264004800d0982057c04a402781d6084c12a82d0803b174400380b5005e1f440018a3f0df1001e01d806d00ee16f400380cb02a2047c013883c800f000c00e814d000d00760a08032800f000c16e8045011e003400e80530cbe198406880070b22097c17085e70c8217ac01d83a9137e011c21d8441040a21541a8813710a1014e0038003001a142400ec01d000e02cc39289a910c1011600e8859001a000c022825f05ba0444003803b018e197432d8721008f26c42f585b30b220ea402980e9136217ac2dd82a700b60412022c31b00510076022803b00da0074063827500d50076022802900b20d44023801d0b2a001c4d4814f09820b740eb871f011e390a02cc047003a001c1d4814f05ba023c070401d800e0ea40a78e5706a200740704047808a01d442d40458006001c0228b8710b626a43904045818e00ec0368047007601b409e80d9001a094406880450976001a023c4fb026500ce00381310e4d001e042803b00da001c04b826b0d6e0292003c03b00da08ec0338047017e09640528031013a184c2f2861d0bce19042ec8511007601b4033823b0036003427f80330a4e24dc24980590a8e03fc00380f71ca61aec0bc8211051e185c1c84067815a053c049806f017e029412c851100ce00c41a8809d0c26179430e800d09fe155c49b840f00b204dc07b406f970e0292033c0f9013a00c40524047896a09d40398e91035d0046008801a808b000c06d403b831a01bc023803b017e02cc42c80310e4a009e0228026808f063401d8067133e218201dc081031a019c01d80d109820324004403b808e00ec03e807b010200c439381630e3901f60c680670ba20204006810310b601f40134081831a019c2e880a4808f020405280810932000c0638721008e216a040c18d0ba2019a03ec85b056a1c8203dc0030e4101be4cf806780ce0c6c03a807680cf019c0a1806e80cf01dc01f806f000201b40498035010a0c940188009001e027424a82af00b611142f5853f06ea01ec61c801300cd01de05280990012130442d406f815a01bc061832500121304068406f801e02b403680d10982002423c8367064101b63bc806d00621bc2036c06f007e0324036406f81da00bc4d4877c80db002401784c10ef9015e00684b5064a003c001899f02ca00fc12e8057023624fa033c00900f60dd40f580a280cb022c02fc47f00be11ec00680870276055202fc47f08f6017c012800f069212b423f847b00be0c3403282b91b2a06240c7832880cb0504006803f0136003c26e405f801a3764069808680bb13040334057801e354a027c1570011009e2c483a90982111401340478752011a01fc03f1232004401f80c0809300a401fc03f00e9011e2608372808b0ad4006403f80620c9403d832500c601240078a2e807b058424c8156806702fc04280bd0252025a015c003028d009e01e86330ca2381200ec2a9001900462608036801b00440228011001a2e1c066400d80ca009c00e80110056003405780e7027208fc24a80fb0bd616cc040400d8056146c0198065004e007400884c11352003439a823f0e61) (q (ReplayFast.packedGroup 3 0x34003803d006d002601b84c1000d001600485bd000900365c38009800a000400880090066015400c899f001a01040234011808a0026002800104e2267c006802d004a13fc004802704aa1d2400d40099b2a0012003c001006900160028033002100160028031000e11fc0068005006200ec01f8007091630e40258c4513ce310401184891891001604c80050026003c00440138022122c1a780288023000c003c00d007600fc00f4005800200340c68013002a003c23f801b004206a400e800500720ce40038011008500560098001036212242dc80248027005c00a40118026004201ec013007900ae009802a8097) (ReplayFast.packedGroup 1 0x611fc000802b0015000e0078037000a00ac09a40018002000c0244001801200040174005800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19936 : (runProg 6 (evenMask 217) (s19936,get4 s19936 0) p19936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h48 h68 h74 h76 h88 h90 h102 h104 h108 h114 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19936 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5371,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1167,Z6318,Z1167,Z1167⟩,⟨(R Z2236 u108 108),Z7343,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3690⟩,⟨⟨(R u15 Z309 15),(R Z5535 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1479,Z6623,Z1479,Z1479⟩,⟨(R u114 (R u113 Z2572 113) 114),(R (R Z7562 u24 24) u88 88),(R u114 (R u113 Z2572 113) 114),(R u114 (R u113 Z2572 113) 114)⟩,Z4781⟩,⟨⟨Z669,(R Z5713 u48 48),Z669,Z669⟩,⟨(R u114 Z1752 114),(R Z6855 u68 68),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2981,(R Z7741 u104 104),Z2981,Z2981⟩,(R Z5074 u90 90)⟩,⟨⟨Z960,(R Z5872 u126 126),Z960,Z960⟩,⟨(R u38 Z1942 38),Z7036,(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u127 Z3261 127),(R Z5223 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5413 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1287 u81 81) u121 121),(R (R (R Z6376 u24 24) u88 88) u104 104),(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,⟨Z2329,(R (R Z7493 u24 24) u88 88),Z2329,Z2329⟩,Z3774⟩,⟨⟨(R Z377 u24 24),(R Z5569 u90 90),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1509,Z6706,Z1509,Z1509⟩,⟨(R Z2673 u50 50),(R Z7624 u108 108),(R Z2673 u50 50),(R Z2673 u50 50)⟩,(R Z4814 u90 90)⟩,⟨⟨Z717,(R Z5764 u48 48),Z717,Z717⟩,⟨Z1821,Z6913,Z1821,Z1821⟩,⟨Z3087,(R Z7779 u104 104),Z3087,Z3087⟩,(R Z5098 u48 48)⟩,⟨⟨Z998,(R Z5998 u68 68),Z998,Z998⟩,⟨Z2037,(R (R Z7206 u24 24) u88 88),Z2037,Z2037⟩,Z3318,(R Z5254 u48 48)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5467,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1366,Z6426,Z1366,Z1366⟩,⟨(R u38 Z2366 38),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3860⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z5598,(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨(R Z1547 u90 90),(R Z6778 u68 68),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u38 Z2767 38),(R Z7671 u104 104),(R u38 Z2767 38),(R u38 Z2767 38)⟩,(R Z4855 u48 48)⟩,⟨⟨(R u79 Z749 79),Z5781,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1837,(R (R (R Z6954 u24 24) u88 88) u108 108),Z1837,Z1837⟩,⟨(R u63 Z3126 63),(R Z7845 u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z5134 u48 48)⟩,⟨⟨(R (R Z1071 u81 81) u117 117),Z6062,(R (R Z1071 u81 81) u117 117),(R (R Z1071 u81 81) u117 117)⟩,⟨(R (R Z2133 u97 97) u121 121),Z7237,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3488,Z5295⟩⟩,⟨⟨⟨Z275,(R Z5508 u126 126),Z275,Z275⟩,⟨Z1409,Z6539,Z1409,Z1409⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7542 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R Z4367 u126 126)⟩,⟨⟨(R u79 Z557 79),(R (R Z5649 u48 48) u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1628 u24 24),(R Z6818 u68 68),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2883 u24 24),Z7710,(R Z2883 u24 24),(R Z2883 u24 24)⟩,(R Z4890 u48 48)⟩,⟨⟨(R u79 Z794 79),(R Z5847 u48 48),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1926 38),Z6993,(R u38 Z1926 38),(R u38 Z1926 38)⟩,(R u63 Z3235 63),(R (R Z5189 u48 48) u126 126)⟩,⟨⟨Z1108,Z6198,Z1108,Z1108⟩,⟨Z2168,Z7280,Z2168,Z2168⟩,Z3613,(R Z5333 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1177 u88 88),Z6346,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2241,(R Z7391 u108 108),Z2241,Z2241⟩,Z3710⟩,⟨⟨(R u79 Z334 79),(R (R Z5541 u90 90) u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1494,Z6663,Z1494,Z1494⟩,⟨(R u114 (R u113 Z2576 113) 114),(R (R Z7566 u24 24) u88 88),(R u114 (R u113 Z2576 113) 114),(R u114 (R u113 Z2576 113) 114)⟩,(R Z4795 u48 48)⟩,⟨⟨Z695,Z5732,Z695,Z695⟩,⟨Z1789,(R (R Z6868 u68 68) u104 104),Z1789,Z1789⟩,⟨(R Z2990 u50 50),(R Z7751 u104 104),(R Z2990 u50 50),(R Z2990 u50 50)⟩,Z5080⟩,⟨⟨(R (R Z967 u81 81) u115 115),(R Z5954 u68 68),(R (R Z967 u81 81) u115 115),(R (R Z967 u81 81) u115 115)⟩,⟨Z2001,Z7182,Z2001,Z2001⟩,(R u63 Z3266 63),(R Z5229 u90 90)⟩⟩,⟨⟨⟨Z88,(R Z5417 u126 126),Z88,Z88⟩,⟨Z1293,(R (R Z6386 u24 24) u88 88),Z1293,Z1293⟩,⟨Z2342,(R (R Z7502 u24 24) u88 88),Z2342,Z2342⟩,Z3823⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R Z5574 u90 90),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1513,(R Z6753 u68 68),Z1513,Z1513⟩,⟨(R u114 Z2687 114),Z7635,(R u114 Z2687 114),(R u114 Z2687 114)⟩,(R Z4819 u90 90)⟩,⟨⟨(R u15 Z730 15),Z5769,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1825,Z6935,Z1825,Z1825⟩,⟨Z3094,Z7795,Z3094,Z3094⟩,(R Z5102 u90 90)⟩,⟨⟨(R (R Z1017 u68 68) u88 88),(R Z6014 u68 68),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R u38 Z2046 38),(R (R Z7211 u24 24) u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z3328,Z5265⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5491,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1390,Z6446,Z1390,Z1390⟩,⟨Z2378,(R (R Z7521 u24 24) u88 88),Z2378,Z2378⟩,Z3866⟩,⟨⟨(R u76 (R u74 Z500 74) 76),(R Z5607 u126 126),(R u76 (R u74 Z500 74) 76),(R u76 (R u74 Z500 74) 76)⟩,⟨(R (R Z1551 u90 90) u126 126),(R (R (R Z6796 u24 24) u68 68) u88 88),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u114 Z2792 114),Z7685,(R u114 Z2792 114),(R u114 Z2792 114)⟩,Z4862⟩,⟨⟨(R u79 Z757 79),Z5786,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R Z6958 u24 24) u88 88),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z3194,Z7851,Z3194,Z3194⟩,(R Z5147 u126 126)⟩,⟨⟨Z1076,Z6079,Z1076,Z1076⟩,⟨Z2137,Z7245,Z2137,Z2137⟩,Z3496,Z5300⟩⟩,⟨⟨⟨Z285,(R Z5514 u90 90),Z285,Z285⟩,⟨Z1427,Z6559,Z1427,Z1427⟩,⟨Z2496,(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),Z2496,Z2496⟩,(R Z4587 u126 126)⟩,⟨⟨(R u15 Z619 15),(R Z5659 u48 48),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1653 u88 88),(R Z6835 u68 68),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2906 u104 104),(R Z7717 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩,(R Z4899 u48 48)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5851 u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1930 38),Z6999,(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u63 Z3241 63),Z5197⟩,⟨⟨Z1112,Z6211,Z1112,Z1112⟩,⟨(R u74 Z2172 74),Z7289,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3617,(R (R Z5339 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5401,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1235,(R (R Z6362 u24 24) u88 88),Z1235,Z1235⟩,⟨Z2256,(R (R Z7400 u24 24) u88 88),Z2256,Z2256⟩,Z3729⟩,⟨⟨(R u79 Z343 79),(R Z5548 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1500,(R Z6678 u108 108),Z1500,Z1500⟩,⟨(R u49 Z2598 49),(R Z7581 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z4802⟩,⟨⟨(R u74 Z703 74),(R Z5739 u48 48),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1809,(R Z6881 u68 68),Z1809,Z1809⟩,⟨(R u63 Z3025 63),Z7755,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z5084 u48 48)⟩,⟨⟨Z973,(R Z5970 u68 68),Z973,Z973⟩,⟨Z2022,Z7191,Z2022,Z2022⟩,(R u63 Z3273 63),(R Z5233 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5429 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1301,(R (R Z6394 u24 24) u88 88),Z1301,Z1301⟩,⟨Z2347,(R (R Z7508 u24 24) u88 88),Z2347,Z2347⟩,Z3830⟩,⟨⟨(R u1 Z426 1),(R Z5578 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1517,(R (R Z6759 u68 68) u108 108),Z1517,Z1517⟩,⟨Z2691,Z7639,Z2691,Z2691⟩,(R Z4823 u90 90)⟩,⟨⟨(R u15 Z735 15),(R Z5773 u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1829,Z6944,Z1829,Z1829⟩,⟨Z3112,Z7814,Z3112,Z3112⟩,(R Z5107 u90 90)⟩,⟨⟨(R (R Z1022 u68 68) u88 88),(R Z6023 u68 68),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2084,Z7215,Z2084,Z2084⟩,Z3359,Z5270⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5498 u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1395,Z6494,Z1395,Z1395⟩,⟨(R Z2396 u102 102),(R (R Z7527 u24 24) u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3878⟩,⟨⟨(R u15 Z531 15),Z5615,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2826 63),(R Z7690 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4866⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5823,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1871,Z6981,Z1871,Z1871⟩,Z3198,(R Z5156 u126 126)⟩,⟨⟨Z1084,Z6094,Z1084,Z1084⟩,⟨Z2142,(R Z7250 u104 104),Z2142,Z2142⟩,Z3553,(R (R Z5309 u48 48) u126 126)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R (R Z5520 u90 90) u126 126),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u76 Z1437 76),Z6578,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R Z2504 u104 104),(R (R (R Z7551 u24 24) u88 88) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z4757⟩,⟨⟨(R u79 Z646 79),Z5669,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1657 u88 88),(R (R Z6843 u68 68) u108 108),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7726 u108 108),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z5058⟩,⟨⟨(R Z888 u50 50),(R Z5858 u48 48),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u38 Z1934 38),Z7014,(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u127 Z3251 127),Z5205⟩,⟨⟨Z1122,Z6222,Z1122,Z1122⟩,⟨(R u74 Z2182 74),(R (R Z7309 u24 24) u88 88),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3632,(R Z5351 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5408 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z6371 u24 24) u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2300,Z7442,Z2300,Z2300⟩,Z3763⟩,⟨⟨Z353,(R Z5563 u90 90),Z353,Z353⟩,⟨Z1504,Z6691,Z1504,Z1504⟩,⟨Z2665,(R Z7600 u108 108),Z2665,Z2665⟩,Z4810⟩,⟨⟨(R u74 Z710 74),(R (R Z5749 u48 48) u126 126),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R (R Z1817 u97 97) u115 115),Z6906,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u127 Z3063 127),(R Z7762 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z5088 u90 90)⟩,⟨⟨Z984,(R Z5987 u68 68),Z984,Z984⟩,⟨Z2029,(R (R Z7202 u24 24) u88 88),Z2029,Z2029⟩,(R u127 Z3298 127),(R Z5243 u48 48)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z5457,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1314 u10 10),Z6406,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R u38 Z2356 38),(R (R Z7512 u24 24) u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3843⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R (R Z5583 u48 48) u90 90) u126 126),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1528,(R (R (R Z6765 u24 24) u68 68) u88 88),Z1528,Z1528⟩,⟨(R u49 Z2706 49),Z7648,(R u49 Z2706 49),(R u49 Z2706 49)⟩,(R Z4834 u48 48)⟩,⟨⟨(R u79 Z744 79),Z5777,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1833,(R (R Z6949 u24 24) u88 88),Z1833,Z1833⟩,⟨(R Z3121 u108 108),(R Z7829 u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R Z5112 u90 90)⟩,⟨⟨Z1052,Z6042,Z1052,Z1052⟩,⟨Z2110,Z7226,Z2110,Z2110⟩,Z3454,(R Z5276 u126 126)⟩⟩,⟨⟨⟨Z261,(R Z5504 u48 48),Z261,Z261⟩,⟨Z1401,Z6526,Z1401,Z1401⟩,⟨Z2401,(R (R (R Z7532 u24 24) u88 88) u104 104),Z2401,Z2401⟩,(R Z4311 u126 126)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5636,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6811 u68 68) u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2859,Z7695,Z2859,Z2859⟩,Z4886⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5839 u48 48),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u117 117),(R Z6987 u108 108),(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R (R Z1920 u97 97) u102 102) u117 117)⟩,Z3203,(R Z5179 u48 48)⟩,⟨⟨Z1094,(R (R Z6178 u24 24) u88 88),Z1094,Z1094⟩,⟨Z2150,Z7268,Z2150,Z2150⟩,Z3575,(R Z5327 u90 90)⟩⟩,⟨⟨⟨(R Z299 u102 102),(R (R Z5528 u48 48) u90 90),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1452,Z6598,Z1452,Z1452⟩,⟨(R u114 (R u113 Z2568 113) 114),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u114 (R u113 Z2568 113) 114),(R u114 (R u113 Z2568 113) 114)⟩,(R Z4770 u90 90)⟩,⟨⟨(R u79 Z657 79),(R Z5702 u48 48),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6849 u68 68) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2932 49),(R Z7734 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z5069 u48 48)⟩,⟨⟨Z917,(R (R Z5865 u48 48) u126 126),Z917,Z917⟩,⟨(R u38 Z1938 38),(R Z7029 u108 108),(R u38 Z1938 38),(R u38 Z1938 38)⟩,(R u127 Z3256 127),(R Z5218 u48 48)⟩,⟨⟨(R Z1126 u88 88),(R (R Z6238 u24 24) u88 88),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2214,(R (R Z7316 u24 24) u88 88),Z2214,Z2214⟩,Z3641,(R Z5362 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5372 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1168,(R Z6330 u108 108),Z1168,Z1168⟩,⟨(R Z2237 u108 108),Z7350,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3697⟩,⟨⟨(R u15 Z320 15),(R (R Z5538 u48 48) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1480,(R Z6638 u104 104),Z1480,Z1480⟩,⟨(R u114 (R u113 Z2573 113) 114),(R (R Z7563 u24 24) u88 88),(R u114 (R u113 Z2573 113) 114),(R u114 (R u113 Z2573 113) 114)⟩,Z4782⟩,⟨⟨Z671,Z5714,Z671,Z671⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R (R Z6864 u68 68) u104 104) u108 108),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨Z2984,Z7744,Z2984,Z2984⟩,Z5075⟩,⟨⟨(R Z964 u81 81),Z5911,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u38 Z1943 38),(R (R Z7174 u24 24) u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u127 Z3263 127),(R Z5224 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5414 u48 48) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1289,(R (R Z6379 u24 24) u88 88),Z1289,Z1289⟩,⟨Z2330,(R (R (R Z7494 u24 24) u88 88) u104 104),Z2330,Z2330⟩,Z3793⟩,⟨⟨(R Z379 u24 24),(R Z5570 u90 90),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1510,Z6710,Z1510,Z1510⟩,⟨(R u114 Z2684 114),Z7629,(R u114 Z2684 114),(R u114 Z2684 114)⟩,(R Z4815 u90 90)⟩,⟨⟨Z721,Z5765,Z721,Z721⟩,⟨Z1822,Z6915,Z1822,Z1822⟩,⟨Z3091,(R Z7788 u108 108),Z3091,Z3091⟩,Z5099⟩,⟨⟨Z1000,(R Z6006 u68 68),Z1000,Z1000⟩,⟨Z2040,(R (R Z7207 u24 24) u88 88),Z2040,Z2040⟩,Z3320,Z5255⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5472 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1369,(R Z6430 u108 108),Z1369,Z1369⟩,⟨Z2367,(R (R Z7518 u24 24) u88 88),Z2367,Z2367⟩,Z3861⟩,⟨⟨(R u76 (R u74 Z489 74) 76),Z5601,(R u76 (R u74 Z489 74) 76),(R u76 (R u74 Z489 74) 76)⟩,⟨(R (R Z1548 u90 90) u126 126),(R (R (R Z6793 u24 24) u68 68) u88 88),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨Z2768,(R Z7681 u108 108),Z2768,Z2768⟩,Z4857⟩,⟨⟨(R u79 Z751 79),(R Z5783 u48 48),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1838,(R (R Z6955 u24 24) u88 88),Z1838,Z1838⟩,⟨(R u63 Z3127 63),(R Z7846 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z5137 u126 126)⟩,⟨⟨(R (R Z1072 u81 81) u117 117),Z6063,(R (R Z1072 u81 81) u117 117),(R (R Z1072 u81 81) u117 117)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7241 u104 104),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3489,Z5296⟩⟩,⟨⟨⟨Z276,(R Z5509 u90 90),Z276,Z276⟩,⟨Z1412,(R Z6551 u108 108),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7544 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R Z4413 u90 90)⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R Z5652 u126 126),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1629,(R Z6828 u68 68),Z1629,Z1629⟩,⟨(R Z2884 u24 24),Z7711,(R Z2884 u24 24),(R Z2884 u24 24)⟩,(R Z4894 u48 48)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5848 u48 48),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1927 38),(R Z6994 u104 104),(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u63 Z3237 63),(R Z5194 u90 90)⟩,⟨⟨Z1109,Z6202,Z1109,Z1109⟩,⟨(R u74 Z2169 74),(R Z7284 u108 108),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3614,(R (R Z5336 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5381 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1179 u88 88),(R (R Z6350 u24 24) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2244,Z7395,Z2244,Z2244⟩,Z3719⟩,⟨⟨(R u79 Z335 79),(R Z5544 u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1496,Z6667,Z1496,Z1496⟩,⟨(R u114 (R u113 Z2577 113) 114),Z7567,(R u114 (R u113 Z2577 113) 114),(R u114 (R u113 Z2577 113) 114)⟩,Z4796⟩,⟨⟨(R Z696 u10 10),(R Z5734 u48 48),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1796,(R (R Z6875 u68 68) u108 108),Z1796,Z1796⟩,⟨(R u114 Z3005 114),(R Z7752 u104 104),(R u114 Z3005 114),(R u114 Z3005 114)⟩,Z5081⟩,⟨⟨(R (R Z969 u81 81) u115 115),(R Z5955 u68 68),(R (R Z969 u81 81) u115 115),(R (R Z969 u81 81) u115 115)⟩,⟨Z2015,Z7186,Z2015,Z2015⟩,(R u63 Z3268 63),(R Z5230 u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5420 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1295,(R (R Z6388 u24 24) u88 88),Z1295,Z1295⟩,⟨Z2343,(R (R Z7504 u24 24) u88 88),Z2343,Z2343⟩,Z3826⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5575 u90 90),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1514,(R Z6755 u68 68),Z1514,Z1514⟩,⟨(R u114 Z2688 114),(R Z7636 u104 104),(R u114 Z2688 114),(R u114 Z2688 114)⟩,(R Z4820 u90 90)⟩,⟨⟨(R u15 Z731 15),(R Z5770 u48 48),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1826,Z6936,Z1826,Z1826⟩,⟨Z3095,(R Z7801 u104 104),Z3095,Z3095⟩,(R Z5103 u90 90)⟩,⟨⟨(R (R Z1019 u68 68) u88 88),(R Z6018 u68 68),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2049,(R (R Z7212 u24 24) u88 88),Z2049,Z2049⟩,Z3351,Z5266⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5492,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1392,(R Z6474 u108 108),Z1392,Z1392⟩,⟨Z2381,(R (R Z7523 u24 24) u88 88),Z2381,Z2381⟩,Z3868⟩,⟨⟨(R (R u74 Z510 74) u90 90),Z5610,(R (R u74 Z510 74) u90 90),(R (R u74 Z510 74) u90 90)⟩,⟨(R (R Z1552 u90 90) u126 126),(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R (R (R Z2803 u102 102) u117 117) u126 126),Z7686,(R (R (R Z2803 u102 102) u117 117) u126 126),(R (R (R Z2803 u102 102) u117 117) u126 126)⟩,Z4863⟩,⟨⟨(R u15 Z760 15),(R Z5787 u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1868 u68 68) u108 108),Z6972,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z3195,Z7852,Z3195,Z3195⟩,Z5150⟩,⟨⟨Z1081,(R Z6083 u108 108),Z1081,Z1081⟩,⟨Z2138,Z7246,Z2138,Z2138⟩,Z3506,Z5304⟩⟩,⟨⟨⟨Z287,(R (R Z5517 u48 48) u90 90),Z287,Z287⟩,⟨(R u76 Z1428 76),Z6562,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R (R Z7548 u24 24) u88 88) u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z4752⟩,⟨⟨(R u15 Z621 15),(R Z5662 u126 126),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1654 u88 88),(R Z6836 u68 68),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2907 u88 88),(R Z7723 u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩,(R (R Z4900 u48 48) u126 126)⟩,⟨⟨Z864,(R Z5853 u48 48),Z864,Z864⟩,⟨(R u38 Z1931 38),Z7000,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u127 Z3248 127),Z5198⟩,⟨⟨Z1119,(R Z6214 u108 108),Z1119,Z1119⟩,⟨Z2179,Z7290,Z2179,Z2179⟩,Z3618,Z5341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5402 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1236,(R (R Z6363 u24 24) u88 88),Z1236,Z1236⟩,⟨(R Z2263 u48 48),(R (R (R Z7404 u24 24) u88 88) u104 104),(R Z2263 u48 48),(R Z2263 u48 48)⟩,Z3735⟩,⟨⟨(R u79 Z344 79),(R Z5549 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1501,(R Z6679 u108 108),Z1501,Z1501⟩,⟨Z2647,Z7584,Z2647,Z2647⟩,Z4803⟩,⟨⟨(R u74 Z704 74),Z5741,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R Z1813 u97 97),(R Z6882 u68 68),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u63 Z3037 63),Z7758,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z5085⟩,⟨⟨Z974,(R (R (R Z5974 u24 24) u68 68) u88 88),Z974,Z974⟩,⟨(R Z2024 u104 104),Z7192,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3295 127),(R (R Z5234 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5430 u90 90) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1303,(R (R Z6395 u24 24) u88 88),Z1303,Z1303⟩,⟨Z2348,(R (R Z7509 u24 24) u88 88),Z2348,Z2348⟩,Z3831⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5579 u90 90),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1518,(R Z6761 u68 68),Z1518,Z1518⟩,⟨Z2692,Z7640,Z2692,Z2692⟩,(R Z4824 u90 90)⟩,⟨⟨(R u15 Z741 15),Z5774,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1830,(R (R Z6946 u24 24) u88 88),Z1830,Z1830⟩,⟨(R Z3118 u108 108),(R (R Z7823 u104 104) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R Z5108 u90 90)⟩,⟨⟨Z1023,(R Z6026 u68 68),Z1023,Z1023⟩,⟨Z2104,Z7216,Z2104,Z2104⟩,Z3397,(R Z5273 u48 48)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5500,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1396,Z6503,Z1396,Z1396⟩,⟨(R (R Z2398 u102 102) u126 126),(R (R Z7528 u24 24) u88 88),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,Z3879⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5616 u126 126),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2840 127),(R Z7692 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4867 u126 126)⟩,⟨⟨(R u79 Z787 79),(R Z5824 u48 48),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1873 38),Z6982,(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z3200,(R Z5174 u48 48)⟩,⟨⟨Z1085,Z6095,Z1085,Z1085⟩,⟨Z2144,Z7253,Z2144,Z2144⟩,Z3563,Z5310⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z5521 u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u76 Z1439 76),(R Z6582 u108 108),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z7555 u24 24) u88 88),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,(R Z4764 u48 48)⟩,⟨⟨(R u79 Z647 79),(R Z5671 u126 126),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6845 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2911 u88 88) u104 104),Z7727,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,(R Z5059 u90 90)⟩,⟨⟨(R Z889 u50 50),(R (R Z5859 u48 48) u126 126),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨(R u38 Z1935 38),(R (R Z7017 u104 104) u108 108),(R u38 Z1935 38),(R u38 Z1935 38)⟩,(R u127 Z3252 127),Z5206⟩,⟨⟨(R Z1123 u88 88),Z6226,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2183 u108 108),(R (R Z7310 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3633,Z5352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5409,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R Z6372 u24 24) u88 88),(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,⟨Z2316,(R (R Z7489 u24 24) u88 88),Z2316,Z2316⟩,Z3765⟩,⟨⟨Z360,(R Z5564 u90 90),Z360,Z360⟩,⟨Z1505,Z6695,Z1505,Z1505⟩,⟨Z2666,Z7602,Z2666,Z2666⟩,Z4811⟩,⟨⟨(R u74 Z714 74),(R Z5751 u126 126),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1818,Z6907,Z1818,Z1818⟩,⟨Z3071,Z7764,Z3071,Z3071⟩,Z5091⟩,⟨⟨Z985,(R Z5990 u68 68),Z985,Z985⟩,⟨(R u38 Z2031 38),(R (R Z7203 u24 24) u88 88),(R u38 Z2031 38),(R u38 Z2031 38)⟩,(R u127 Z3299 127),Z5244⟩⟩,⟨⟨⟨Z160,Z5461,Z160,Z160⟩,⟨Z1341,Z6407,Z1341,Z1341⟩,⟨(R u38 Z2357 38),(R (R Z7513 u24 24) u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3847⟩,⟨⟨(R u65 Z446 65),(R Z5584 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1529,(R Z6768 u68 68),Z1529,Z1529⟩,⟨(R u49 Z2707 49),Z7650,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z4836⟩,⟨⟨(R u79 Z745 79),(R Z5778 u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1834,(R (R Z6951 u24 24) u88 88),Z1834,Z1834⟩,⟨(R Z3122 u108 108),(R Z7833 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R Z5113 u90 90)⟩,⟨⟨Z1057,(R (R Z6046 u24 24) u88 88),Z1057,Z1057⟩,⟨Z2116,Z7227,Z2116,Z2116⟩,Z3456,(R Z5288 u48 48)⟩⟩,⟨⟨⟨(R u38 Z262 38),(R (R Z5505 u48 48) u126 126),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1403,Z6527,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7538 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R Z4353 u48 48)⟩,⟨⟨(R u79 Z550 79),(R Z5639 u48 48),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6813 u68 68) u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2871,Z7696,Z2871,Z2871⟩,Z4887⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5840,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R (R Z1922 u97 97) u102 102) u117 117),Z6988,(R (R (R Z1922 u97 97) u102 102) u117 117),(R (R (R Z1922 u97 97) u102 102) u117 117)⟩,(R u63 Z3232 63),(R Z5183 u48 48)⟩,⟨⟨Z1095,Z6182,Z1095,Z1095⟩,⟨Z2153,(R (R Z7273 u104 104) u108 108),Z2153,Z2153⟩,Z3578,(R Z5328 u90 90)⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z5530 u90 90),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1470,(R Z6611 u108 108),Z1470,Z1470⟩,⟨(R u114 (R u113 Z2569 113) 114),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u114 (R u113 Z2569 113) 114),(R u114 (R u113 Z2569 113) 114)⟩,Z4774⟩,⟨⟨(R u79 Z658 79),(R (R Z5704 u48 48) u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1712,(R (R Z6851 u68 68) u108 108),Z1712,Z1712⟩,⟨Z2965,(R Z7736 u108 108),Z2965,Z2965⟩,Z5070⟩,⟨⟨Z941,(R Z5869 u48 48),Z941,Z941⟩,⟨(R u38 Z1939 38),(R Z7030 u108 108),(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u127 Z3257 127),Z5220⟩,⟨⟨(R Z1128 u88 88),(R (R Z6294 u24 24) u88 88),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2215,(R (R Z7317 u24 24) u88 88),Z2215,Z2215⟩,Z3642,Z5363⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5378 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1171,Z6338,Z1171,Z1171⟩,⟨(R Z2238 u108 108),Z7361,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3703⟩,⟨⟨(R u79 Z328 79),(R Z5539 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1481,(R Z6655 u108 108),Z1481,Z1481⟩,⟨(R u114 (R u113 Z2574 113) 114),(R (R Z7564 u24 24) u88 88),(R u114 (R u113 Z2574 113) 114),(R u114 (R u113 Z2574 113) 114)⟩,(R Z4785 u90 90)⟩,⟨⟨(R Z692 u10 10),Z5715,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1765,(R (R Z6866 u68 68) u104 104),Z1765,Z1765⟩,⟨(R Z2986 u50 50),Z7746,(R Z2986 u50 50),(R Z2986 u50 50)⟩,Z5077⟩,⟨⟨(R (R Z965 u81 81) u115 115),Z5915,(R (R Z965 u81 81) u115 115),(R (R Z965 u81 81) u115 115)⟩,⟨(R u38 Z1944 38),Z7177,(R u38 Z1944 38),(R u38 Z1944 38)⟩,Z3264,(R Z5225 u90 90)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5415,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1290,(R (R (R Z6382 u24 24) u88 88) u108 108),Z1290,Z1290⟩,⟨Z2338,(R (R Z7500 u24 24) u88 88),Z2338,Z2338⟩,Z3794⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z5571 u90 90) u126 126),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1511,(R (R (R Z6717 u24 24) u68 68) u88 88),Z1511,Z1511⟩,⟨(R u114 Z2685 114),Z7631,(R u114 Z2685 114),(R u114 Z2685 114)⟩,(R Z4816 u90 90)⟩,⟨⟨(R u15 Z726 15),(R Z5767 u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1823,(R (R Z6918 u24 24) u88 88),Z1823,Z1823⟩,⟨Z3092,(R Z7789 u108 108),Z3092,Z3092⟩,Z5100⟩,⟨⟨Z1005,(R (R Z6010 u68 68) u108 108),Z1005,Z1005⟩,⟨(R u38 Z2042 38),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u38 Z2042 38),(R u38 Z2042 38)⟩,Z3323,Z5258⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5488,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1388,Z6438,Z1388,Z1388⟩,⟨(R u38 Z2368 38),(R (R Z7519 u24 24) u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3862⟩,⟨⟨(R u76 (R u74 Z496 74) 76),(R Z5604 u48 48),(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨(R (R Z1549 u90 90) u126 126),(R (R (R Z6794 u24 24) u68 68) u88 88),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u38 Z2769 38),Z7683,(R u38 Z2769 38),(R u38 Z2769 38)⟩,(R Z4858 u126 126)⟩,⟨⟨(R u79 Z752 79),(R Z5784 u48 48),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1847,(R (R Z6956 u24 24) u88 88),Z1847,Z1847⟩,⟨(R u63 Z3128 63),(R Z7847 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z5138⟩,⟨⟨(R (R Z1074 u81 81) u117 117),Z6070,(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7243 u108 108),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3493,(R Z5297 u126 126)⟩⟩,⟨⟨⟨Z281,(R Z5510 u90 90),Z281,Z281⟩,⟨Z1425,Z6555,Z1425,Z1425⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7545 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R Z4415 u90 90)⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z5653,(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨(R Z1630 u24 24),(R Z6829 u68 68),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2885 u24 24),(R Z7714 u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z4895⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5849 u48 48) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1928 38),(R Z6996 u108 108),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u63 Z3238 63),Z5195⟩,⟨⟨Z1110,Z6203,Z1110,Z1110⟩,⟨Z2170,(R Z7285 u108 108),Z2170,Z2170⟩,Z3615,(R Z5337 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5399 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1180 u88 88),(R (R Z6354 u24 24) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2245,Z7396,Z2245,Z2245⟩,Z3725⟩,⟨⟨(R u79 Z340 79),(R Z5545 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1497,Z6670,Z1497,Z1497⟩,⟨(R u114 Z2593 114),(R Z7571 u104 104),(R u114 Z2593 114),(R u114 Z2593 114)⟩,(R Z4798 u126 126)⟩,⟨⟨(R Z697 u10 10),Z5735,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1798,(R (R Z6876 u68 68) u108 108),Z1798,Z1798⟩,⟨(R (R (R Z3014 u90 90) u121 121) u126 126),(R Z7753 u104 104),(R (R (R Z3014 u90 90) u121 121) u126 126),(R (R (R Z3014 u90 90) u121 121) u126 126)⟩,Z5082⟩,⟨⟨Z970,(R Z5962 u68 68),Z970,Z970⟩,⟨Z2016,Z7187,Z2016,Z2016⟩,(R u63 Z3269 63),(R (R Z5231 u48 48) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5421 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1297,(R (R Z6390 u24 24) u88 88),Z1297,Z1297⟩,⟨Z2344,(R (R (R Z7505 u24 24) u88 88) u104 104),Z2344,Z2344⟩,Z3827⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R (R Z5576 u90 90) u126 126),(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1515,(R (R Z6757 u68 68) u104 104),Z1515,Z1515⟩,⟨(R u114 Z2689 114),Z7637,(R u114 Z2689 114),(R u114 Z2689 114)⟩,(R Z4821 u90 90)⟩,⟨⟨(R u15 Z732 15),Z5771,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1827,Z6938,Z1827,Z1827⟩,⟨Z3096,(R Z7811 u108 108),Z3096,Z3096⟩,(R Z5104 u90 90)⟩,⟨⟨(R Z1020 u68 68),(R Z6019 u68 68),(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨(R Z2055 u48 48),(R (R Z7213 u24 24) u88 88),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3352,(R Z5267 u126 126)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5493 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1393,Z6482,Z1393,Z1393⟩,⟨Z2387,(R (R (R Z7524 u24 24) u88 88) u104 104),Z2387,Z2387⟩,Z3874⟩,⟨⟨Z512,(R Z5613 u48 48),Z512,Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2814 63),Z7687,(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4864 u48 48)⟩,⟨⟨(R u15 Z761 15),(R Z5788 u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z6978,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,Z3196,(R Z5153 u48 48)⟩,⟨⟨Z1082,Z6087,Z1082,Z1082⟩,⟨Z2139,Z7247,Z2139,Z2139⟩,Z3517,(R Z5307 u48 48)⟩⟩,⟨⟨⟨Z290,(R Z5518 u90 90),Z290,Z290⟩,⟨Z1429,Z6563,Z1429,Z1429⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R (R Z7549 u24 24) u88 88) u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z4753⟩,⟨⟨(R u15 Z622 15),Z5665,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1655,(R Z6839 u68 68),Z1655,Z1655⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7724 u108 108),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,(R Z4902 u126 126)⟩,⟨⟨(R Z886 u50 50),Z5854,(R Z886 u50 50),(R Z886 u50 50)⟩,⟨(R u38 Z1932 38),(R Z7009 u104 104),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u127 Z3249 127),Z5202⟩,⟨⟨Z1120,Z6218,Z1120,Z1120⟩,⟨(R u74 Z2180 74),Z7291,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3619,(R Z5348 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5404 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1238,(R (R Z6366 u24 24) u88 88),Z1238,Z1238⟩,⟨(R Z2266 u12 12),(R (R Z7409 u24 24) u88 88),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3739⟩,⟨⟨(R u79 Z346 79),(R (R Z5550 u90 90) u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1502,(R Z6683 u108 108),Z1502,Z1502⟩,⟨Z2654,Z7587,Z2654,Z2654⟩,Z4806⟩,⟨⟨(R u74 Z708 74),(R Z5747 u48 48),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R (R Z1814 u97 97) u115 115),Z6902,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u127 Z3050 127),(R Z7759 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z5086⟩,⟨⟨Z978,(R Z5978 u68 68),Z978,Z978⟩,⟨(R Z2027 u104 104),Z7198,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3296 127),Z5236⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5440,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1306,(R (R Z6398 u24 24) u88 88),Z1306,Z1306⟩,⟨(R u38 Z2353 38),(R (R Z7510 u24 24) u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3832⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z5581 u48 48) u90 90),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1519,(R Z6762 u68 68),Z1519,Z1519⟩,⟨Z2693,Z7642,Z2693,Z2693⟩,(R (R Z4825 u90 90) u126 126)⟩,⟨⟨(R u79 Z742 79),(R Z5775 u48 48),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1831,(R (R Z6947 u24 24) u88 88),Z1831,Z1831⟩,⟨Z3119,(R (R Z7824 u104 104) u108 108),Z3119,Z3119⟩,(R Z5109 u90 90)⟩,⟨⟨Z1048,Z6034,Z1048,Z1048⟩,⟨Z2107,(R Z7220 u104 104),Z2107,Z2107⟩,Z3399,Z5274⟩⟩,⟨⟨⟨Z244,(R Z5502 u126 126),Z244,Z244⟩,⟨Z1398,Z6511,Z1398,Z1398⟩,⟨(R (R Z2399 u102 102) u126 126),(R (R Z7529 u24 24) u88 88),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,Z3881⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5634 u48 48),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2841 127),Z7693,(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4879 u48 48)⟩,⟨⟨(R u79 Z788 79),(R Z5832 u48 48),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1912,Z6984,Z1912,Z1912⟩,Z3201,Z5175⟩,⟨⟨Z1086,Z6098,Z1086,Z1086⟩,⟨Z2147,(R Z7260 u108 108),Z2147,Z2147⟩,Z3566,(R Z5311 u126 126)⟩⟩,⟨⟨⟨(R Z297 u102 102),(R Z5522 u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u76 Z1440 76),(R Z6583 u108 108),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u49 Z2515 49),(R (R Z7556 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R Z4767 u126 126)⟩,⟨⟨(R u79 Z648 79),Z5690,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6846 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2920 49),Z7729,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z5062⟩,⟨⟨(R u114 Z903 114),Z5860,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u38 Z1936 38),(R Z7020 u104 104),(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u127 Z3253 127),(R Z5207 u126 126)⟩,⟨⟨(R Z1124 u88 88),Z6227,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2189,(R (R (R Z7313 u24 24) u88 88) u104 104),Z2189,Z2189⟩,Z3637,Z5356⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5410,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z6374 u24 24) u88 88) u104 104),(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z1285 u81 81) u90 90) u121 121)⟩,⟨Z2319,(R (R Z7490 u24 24) u88 88),Z2319,Z2319⟩,Z3767⟩,⟨⟨Z366,(R (R Z5565 u90 90) u126 126),Z366,Z366⟩,⟨Z1506,Z6698,Z1506,Z1506⟩,⟨Z2667,(R (R Z7613 u104 104) u108 108),Z2667,Z2667⟩,(R Z4812 u126 126)⟩,⟨⟨(R u74 Z715 74),(R Z5752 u126 126),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1819,Z6909,Z1819,Z1819⟩,⟨Z3085,Z7765,Z3085,Z3085⟩,Z5092⟩,⟨⟨Z986,(R Z5991 u68 68),Z986,Z986⟩,⟨(R u38 Z2033 38),(R (R Z7204 u24 24) u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u127 Z3300 127),Z5245⟩⟩,⟨⟨⟨Z164,(R Z5463 u126 126),Z164,Z164⟩,⟨Z1343,Z6410,Z1343,Z1343⟩,⟨Z2358,(R (R (R Z7515 u24 24) u88 88) u104 104),Z2358,Z2358⟩,Z3848⟩,⟨⟨(R u65 Z449 65),(R (R Z5585 u90 90) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1534,(R (R Z6772 u68 68) u104 104),Z1534,Z1534⟩,⟨(R u49 Z2719 49),Z7659,(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R Z4845 u48 48)⟩,⟨⟨(R u79 Z747 79),(R Z5779 u48 48),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1835,(R (R (R Z6952 u24 24) u88 88) u104 104),Z1835,Z1835⟩,⟨(R Z3123 u108 108),(R Z7836 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R (R Z5114 u90 90) u126 126)⟩,⟨⟨Z1063,Z6051,Z1063,Z1063⟩,⟨Z2122,(R Z7231 u104 104),Z2122,Z2122⟩,Z3458,Z5290⟩⟩,⟨⟨⟨(R u38 Z263 38),Z5506,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1405,Z6530,Z1405,Z1405⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R Z4355 u48 48)⟩,⟨⟨(R u79 Z551 79),(R Z5647 u48 48),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1606,(R Z6815 u68 68),Z1606,Z1606⟩,⟨(R Z2881 u24 24),(R Z7705 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,(R Z4888 u126 126)⟩,⟨⟨(R u79 Z792 79),(R Z5843 u48 48),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1923 u97 97) u117 117),Z6990,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R u63 Z3233 63),(R Z5187 u48 48)⟩,⟨⟨Z1096,Z6190,Z1096,Z1096⟩,⟨(R Z2161 u10 10),(R Z7275 u104 104),(R Z2161 u10 10),(R Z2161 u10 10)⟩,Z3589,(R Z5329 u90 90)⟩⟩,⟨⟨⟨(R u15 Z305 15),(R (R Z5531 u90 90) u126 126),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1471,Z6619,Z1471,Z1471⟩,⟨(R u114 (R u113 Z2570 113) 114),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u114 (R u113 Z2570 113) 114),(R u114 (R u113 Z2570 113) 114)⟩,Z4777⟩,⟨⟨(R u79 Z659 79),Z5710,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1723 38),(R Z6853 u68 68),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2977,Z7738,Z2977,Z2977⟩,Z5071⟩,⟨⟨Z948,(R (R Z5870 u48 48) u126 126),Z948,Z948⟩,⟨(R u38 Z1940 38),Z7032,(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u127 Z3259 127),(R Z5221 u126 126)⟩,⟨⟨Z1129,Z6298,Z1129,Z1129⟩,⟨Z2229,(R (R Z7318 u24 24) u88 88),Z2229,Z2229⟩,Z3651,Z5366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5379,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1176 u88 88),Z6342,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2240 u108 108),(R Z7380 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3704⟩,⟨⟨(R u79 Z331 79),(R Z5540 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1490,Z6662,Z1490,Z1490⟩,⟨(R u114 (R u113 Z2575 113) 114),(R (R Z7565 u24 24) u88 88),(R u114 (R u113 Z2575 113) 114),(R u114 (R u113 Z2575 113) 114)⟩,Z4788⟩,⟨⟨(R Z694 u10 10),(R Z5716 u126 126),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1788,(R (R Z6867 u68 68) u104 104),Z1788,Z1788⟩,⟨(R Z2989 u50 50),(R (R Z7749 u104 104) u108 108),(R Z2989 u50 50),(R Z2989 u50 50)⟩,Z5078⟩,⟨⟨(R (R Z966 u81 81) u115 115),Z5947,(R (R Z966 u81 81) u115 115),(R (R Z966 u81 81) u115 115)⟩,⟨Z1977,(R Z7181 u104 104),Z1977,Z1977⟩,(R u63 Z3265 63),(R Z5228 u90 90)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5416 u126 126),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1292,(R (R (R Z6383 u24 24) u88 88) u108 108),Z1292,Z1292⟩,⟨Z2339,(R (R Z7501 u24 24) u88 88),Z2339,Z2339⟩,Z3799⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z5573 u48 48) u90 90),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1512,(R (R (R Z6750 u24 24) u68 68) u88 88),Z1512,Z1512⟩,⟨(R u114 Z2686 114),Z7633,(R u114 Z2686 114),(R u114 Z2686 114)⟩,(R Z4818 u90 90)⟩,⟨⟨(R u15 Z728 15),Z5768,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1824,(R (R Z6932 u24 24) u88 88),Z1824,Z1824⟩,⟨Z3093,(R Z7790 u108 108),Z3093,Z3093⟩,(R Z5101 u126 126)⟩,⟨⟨Z1011,(R (R Z6011 u68 68) u108 108),Z1011,Z1011⟩,⟨(R u38 Z2043 38),(R (R (R Z7210 u24 24) u88 88) u108 108),(R u38 Z2043 38),(R u38 Z2043 38)⟩,Z3324,(R Z5264 u48 48)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5490 u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1389,Z6442,Z1389,Z1389⟩,⟨Z2375,(R (R Z7520 u24 24) u88 88),Z2375,Z2375⟩,Z3864⟩,⟨⟨(R u76 (R u74 Z498 74) 76),Z5606,(R u76 (R u74 Z498 74) 76),(R u76 (R u74 Z498 74) 76)⟩,⟨(R Z1550 u126 126),(R (R (R Z6795 u24 24) u68 68) u88 88),(R Z1550 u126 126),(R Z1550 u126 126)⟩,⟨(R u38 Z2773 38),Z7684,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z4861⟩,⟨⟨(R u79 Z754 79),(R (R Z5785 u48 48) u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6957 u24 24) u88 88),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u127 Z3166 127),(R Z7848 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z5144 u48 48)⟩,⟨⟨(R (R Z1075 u81 81) u117 117),Z6071,(R (R Z1075 u81 81) u117 117),(R (R Z1075 u81 81) u117 117)⟩,⟨Z2136,Z7244,Z2136,Z2136⟩,Z3495,(R Z5299 u48 48)⟩⟩,⟨⟨⟨Z284,(R Z5511 u90 90),Z284,Z284⟩,⟨(R u76 Z1426 76),Z6558,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R Z4585 u126 126)⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z5656,(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R Z1631 u24 24),(R (R Z6834 u68 68) u108 108),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2886,(R Z7716 u104 104),Z2886,Z2886⟩,(R Z4898 u48 48)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5850,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1929 38),Z6997,(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R u63 Z3239 63),Z5196⟩,⟨⟨Z1111,Z6210,Z1111,Z1111⟩,⟨(R u74 Z2171 74),(R Z7286 u108 108),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3616,(R Z5338 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5400,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1181,(R (R Z6358 u24 24) u88 88),Z1181,Z1181⟩,⟨Z2250,(R (R Z7399 u24 24) u88 88),Z2250,Z2250⟩,Z3726⟩,⟨⟨(R u79 Z341 79),(R (R Z5547 u48 48) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1499,(R Z6675 u108 108),Z1499,Z1499⟩,⟨(R u49 Z2597 49),Z7577,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z4800⟩,⟨⟨(R u74 Z702 74),Z5736,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1800,(R (R Z6877 u68 68) u108 108),Z1800,Z1800⟩,⟨(R u63 Z3024 63),(R Z7754 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z5083⟩,⟨⟨Z972,(R Z5963 u68 68),Z972,Z972⟩,⟨Z2019,(R (R Z7188 u24 24) u88 88),Z2019,Z2019⟩,(R u63 Z3271 63),(R Z5232 u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5424 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1299,(R (R Z6391 u24 24) u88 88),Z1299,Z1299⟩,⟨Z2345,(R (R (R Z7507 u24 24) u88 88) u108 108),Z2345,Z2345⟩,Z3829⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R (R Z5577 u48 48) u90 90),(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1516,(R Z6758 u68 68),Z1516,Z1516⟩,⟨Z2690,(R Z7638 u108 108),Z2690,Z2690⟩,(R (R Z4822 u48 48) u90 90)⟩,⟨⟨(R u15 Z734 15),Z5772,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1828,Z6942,Z1828,Z1828⟩,⟨Z3097,Z7813,Z3097,Z3097⟩,(R Z5105 u90 90)⟩,⟨⟨(R (R Z1021 u68 68) u88 88),(R Z6022 u68 68),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2083,(R (R Z7214 u24 24) u88 88),Z2083,Z2083⟩,Z3357,Z5269⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5496,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1394,Z6490,Z1394,Z1394⟩,⟨(R (R Z2395 u102 102) u126 126),(R (R (R Z7526 u24 24) u88 88) u108 108),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,Z3875⟩,⟨⟨(R u15 Z524 15),Z5614,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2815 63),Z7689,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4865⟩,⟨⟨(R u15 Z766 15),Z5820,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),Z6980,(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,Z3197,Z5154⟩,⟨⟨Z1083,Z6091,Z1083,Z1083⟩,⟨Z2141,Z7249,Z2141,Z2141⟩,Z3536,(R Z5308 u48 48)⟩⟩,⟨⟨⟨Z294,(R Z5519 u90 90),Z294,Z294⟩,⟨(R u76 Z1430 76),Z6566,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2503 u108 108),(R (R (R Z7550 u24 24) u88 88) u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R Z4754 u90 90)⟩,⟨⟨(R u79 Z645 79),(R Z5668 u48 48),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1656 u88 88),(R (R Z6841 u68 68) u104 104),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7725 u108 108),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z5057⟩,⟨⟨(R Z887 u50 50),(R Z5857 u48 48),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u38 Z1933 38),Z7012,(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u127 Z3250 127),(R Z5204 u48 48)⟩,⟨⟨Z1121,Z6219,Z1121,Z1121⟩,⟨(R u74 Z2181 74),(R (R Z7308 u24 24) u88 88),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3620,Z5350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5406,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1260,(R (R Z6370 u24 24) u88 88),Z1260,Z1260⟩,⟨(R (R Z2268 u12 12) u48 48),Z7440,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,Z3756⟩,⟨⟨Z349,(R Z5559 u90 90),Z349,Z349⟩,⟨Z1503,(R Z6686 u108 108),Z1503,Z1503⟩,⟨Z2664,(R Z7590 u104 104),Z2664,Z2664⟩,(R Z4809 u48 48)⟩,⟨⟨(R u74 Z709 74),(R Z5748 u48 48),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R Z6903 u24 24) u88 88),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u127 Z3051 127),(R Z7761 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z5087 u126 126)⟩,⟨⟨Z980,(R Z5986 u68 68),Z980,Z980⟩,⟨(R Z2028 u104 104),Z7200,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3297 127),Z5237⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5451,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1311 u10 10),(R (R Z6399 u24 24) u88 88),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2354,(R (R Z7511 u24 24) u88 88),Z2354,Z2354⟩,Z3842⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z5582 u48 48) u90 90),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1520,(R Z6763 u68 68),Z1520,Z1520⟩,⟨(R Z2698 u115 115),(R Z7645 u104 104),(R Z2698 u115 115),(R Z2698 u115 115)⟩,Z4827⟩,⟨⟨(R u79 Z743 79),Z5776,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1832,(R (R Z6948 u24 24) u88 88),Z1832,Z1832⟩,⟨(R Z3120 u108 108),(R (R Z7826 u104 104) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R Z5111 u48 48) u90 90)⟩,⟨⟨Z1051,Z6035,Z1051,Z1051⟩,⟨Z2108,Z7223,Z2108,Z2108⟩,Z3452,Z5275⟩⟩,⟨⟨⟨Z247,(R Z5503 u48 48),Z247,Z247⟩,⟨Z1399,Z6518,Z1399,Z1399⟩,⟨(R (R Z2400 u102 102) u126 126),(R (R Z7530 u24 24) u88 88),(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,(R Z4309 u126 126)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5635,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6809 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2852 127),Z7694,(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4885 u48 48)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5835,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R (R Z1918 u97 97) u102 102) u117 117),(R Z6985 u104 104),(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R (R Z1918 u97 97) u102 102) u117 117)⟩,Z3202,(R Z5177 u126 126)⟩,⟨⟨Z1093,Z6174,Z1093,Z1093⟩,⟨Z2148,Z7262,Z2148,Z2148⟩,Z3572,(R Z5312 u126 126)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R Z5525 u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1442 u90 90),Z6590,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R (R u49 Z2524 49) u50 50),(R (R (R Z7557 u24 24) u88 88) u108 108),(R (R u49 Z2524 49) u50 50),(R (R u49 Z2524 49) u50 50)⟩,Z4769⟩,⟨⟨(R u79 Z656 79),(R Z5694 u48 48),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6847 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2921 49),Z7731,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z5063⟩,⟨⟨(R (R Z911 u81 81) u90 90),(R Z5863 u48 48),(R (R Z911 u81 81) u90 90),(R (R Z911 u81 81) u90 90)⟩,⟨(R u38 Z1937 38),(R Z7021 u104 104),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u127 Z3254 127),Z5212⟩,⟨⟨(R Z1125 u88 88),Z6230,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2191,(R (R (R Z7315 u24 24) u88 88) u108 108),Z2191,Z2191⟩,Z3639,Z5360⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z5412 u48 48),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R (R Z6375 u24 24) u88 88) u104 104),(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R (R Z1286 u81 81) u90 90) u121 121)⟩,⟨Z2326,(R (R Z7491 u24 24) u88 88),Z2326,Z2326⟩,Z3773⟩,⟨⟨(R Z376 u24 24),(R (R Z5568 u48 48) u90 90),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1507,Z6702,Z1507,Z1507⟩,⟨(R Z2671 u50 50),(R Z7617 u104 104),(R Z2671 u50 50),(R Z2671 u50 50)⟩,(R Z4813 u90 90)⟩,⟨⟨(R u74 Z716 74),Z5762,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1820,(R Z6912 u108 108),Z1820,Z1820⟩,⟨Z3086,(R (R Z7777 u104 104) u108 108),Z3086,Z3086⟩,Z5097⟩,⟨⟨Z990,(R Z5994 u68 68),Z990,Z990⟩,⟨(R u38 Z2034 38),(R (R Z7205 u24 24) u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,Z3317,Z5248⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5466,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1364,Z6414,Z1364,Z1364⟩,⟨(R u38 Z2365 38),(R (R Z7516 u24 24) u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3849⟩,⟨⟨(R u65 Z452 65),(R (R Z5586 u90 90) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1540,(R Z6777 u68 68),Z1540,Z1540⟩,⟨Z2753,(R Z7669 u104 104),Z2753,Z2753⟩,Z4849⟩,⟨⟨(R u79 Z748 79),Z5780,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1836,(R (R Z6953 u24 24) u88 88),Z1836,Z1836⟩,⟨(R u63 Z3125 63),Z7839,(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z5127⟩,⟨⟨(R Z1070 u81 81),Z6059,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2131 u97 97),(R Z7233 u108 108),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3465,(R Z5294 u48 48)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z5507 u126 126),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1407,Z6535,Z1407,Z1407⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7541 u24 24) u88 88) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R Z4365 u126 126)⟩,⟨⟨(R u79 Z555 79),(R Z5648 u48 48),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1627 u24 24),(R Z6817 u68 68),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2882 u24 24),Z7708,(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z4889⟩,⟨⟨(R u79 Z793 79),Z5844,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1925 38),Z6991,(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u63 Z3234 63),(R Z5188 u48 48)⟩,⟨⟨Z1107,Z6194,Z1107,Z1107⟩,⟨Z2167,(R Z7277 u104 104),Z2167,Z2167⟩,Z3591,(R Z5330 u90 90)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5532 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1478,Z6622,Z1478,Z1478⟩,⟨(R u114 (R u113 Z2571 113) 114),(R (R Z7561 u24 24) u88 88),(R u114 (R u113 Z2571 113) 114),(R u114 (R u113 Z2571 113) 114)⟩,(R Z4780 u48 48)⟩,⟨⟨(R u79 Z660 79),Z5711,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1736 u50 50),(R Z6854 u68 68),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2978,Z7739,Z2978,Z2978⟩,(R Z5072 u126 126)⟩,⟨⟨Z949,(R (R Z5871 u48 48) u126 126),Z949,Z949⟩,⟨(R u38 Z1941 38),Z7033,(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u127 Z3260 127),(R Z5222 u90 90)⟩,⟨⟨(R Z1153 u24 24),Z6306,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2235,(R (R Z7319 u24 24) u88 88),Z2235,Z2235⟩,Z3686,Z5370⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19936 ok19936)
