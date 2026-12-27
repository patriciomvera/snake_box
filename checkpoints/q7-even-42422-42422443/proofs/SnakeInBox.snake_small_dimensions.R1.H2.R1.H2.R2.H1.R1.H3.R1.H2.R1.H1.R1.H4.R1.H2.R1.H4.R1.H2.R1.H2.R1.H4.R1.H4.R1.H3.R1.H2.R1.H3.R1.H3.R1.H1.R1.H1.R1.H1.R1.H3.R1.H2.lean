import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s37474 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244315) (lf 7969939304621831503942) (lf 57349)) (node (lf 270363) (lf 918841538850160698) (lf 270363) (lf 270363)) (node (lf 7896134315035445444742) (lf 900805693018800156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892547) (lf 8707709956493916209164) (lf 1892547) (lf 1892547))) (node (node (lf 9740205143287027277828) (lf 3244363) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1053944578863022218) (lf 981902379597906006) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827939107644646129676) (lf 8043681235024925491252) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846266603) (lf 8707745989688981749780) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892706439) (lf 3506557) (lf 13892706439) (lf 13892706439)) (node (lf 64325524299797) (lf 837748703581650960) (lf 64325524299797) (lf 64325524299797)) (node (lf 51132995510293) (lf 8855355999663247949896) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255332435) (lf 111062083518506) (lf 8255332435) (lf 8255332435))) (node (node (lf 12282159251) (lf 107212853379100) (lf 12282159251) (lf 12282159251)) (node (lf 4094074909) (lf 918844280247222296) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 9002677715489687502856) (lf 138003407855819) (lf 138003407855819)) (node (lf 7852499005) (lf 134156257230956) (lf 7852499005) (lf 7852499005)))) (node (node (node (lf 1335435) (lf 3162407) (lf 9003002010946742485066) (lf 1335435)) (node (lf 2214830097) (lf 107215269298240) (lf 2214830097) (lf 2214830097)) (node (lf 119310502125765) (lf 1080949679992766492) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852564549) (lf 120955675049996) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403029131) (lf 3391835) (lf 10403029131) (lf 10403029131)) (node (lf 1360147563759845390) (lf 783705503086870544) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 8707854107422429315212) (lf 1008905279020630068) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893005) (lf 8560235087493820203028) (lf 893005) (lf 893005))) (node (node (lf 10805715081) (lf 878307490117713936) (lf 10805715081) (lf 10805715081)) (node (lf 65424633159703) (lf 79172890951696) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 8855446071655795523656) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131109) (lf 8117414167024857743410) (lf 8121131109) (lf 8121131109))) (node (node (lf 6107127827) (lf 900827139535339566) (lf 6107127827) (lf 6107127827)) (node (lf 1441222253865304096) (lf 1008919572671741976) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 6241869901) (lf 9002893888271801679880) (lf 6241869901) (lf 6241869901)) (node (lf 2105583) (lf 120958896275516) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 134155988795496) (lf 9463472261)) (node (lf 1368227) (lf 1008916278633300040) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 864786791604420654) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 7748380189865518874644) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143965709) (lf 3342691) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174669969) (lf 6715317483540607893520) (lf 16174669969) (lf 16174669969)) (node (lf 130855776895118) (lf 8265006138411358617658) (lf 130855776895118) (lf 130855776895118)) (node (lf 7449927759) (lf 8117414160427787976742) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161240211) (lf 100066497314840) (lf 14161240211) (lf 14161240211)) (node (lf 11585104750433446281258) (lf 918829986595848216) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 66526426882073) (lf 981897974504915022) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147447) (lf 127555966140476) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537050976269) (lf 95668451344430) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 7379481341585722294300) (lf 1613893) (lf 1613893)) (node (lf 123709890863261) (lf 81373255860236) (lf 123709890863261) (lf 123709890863261)) (node (lf 17248952545) (lf 7748524331441874059332) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 9003074078436385194076) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 981897979403911246) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043708269824413548682) (lf 1008901982096457774) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13282196222757368004680) (lf 129752305074196) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 918820095354028164) (lf 3309941) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 133603213615283) (lf 7527082309176361648144) (lf 133603213615283) (lf 133603213615283)) (node (lf 48933972369477) (lf 8043699256020504772672) (lf 48933972369477) (lf 48933972369477)) (node (lf 1657386792662171752) (lf 103365502009386) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 83418980840616371454885892) (lf 13087211544) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1548349) (lf 864791188308672536) (lf 1548349) (lf 1548349)) (node (lf 15034163400) (lf 1080987063925211232) (lf 15034163400) (lf 15034163400)) (node (lf 1007731) (lf 1720402) (lf 1007731) (lf 1007731))) (node (node (lf 88521223348365) (lf 900827140072210486) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026932878448541828) (lf 8855247889082935050268) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 140752589652184) (lf 97865930522636) (lf 140752589652184) (lf 140752589652184)) (node (lf 3293449) (lf 9002956971651933814852) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3490077) (lf 9003002008747719229510) (lf 155659)) (node (lf 221199) (lf 107214866645050) (lf 221199) (lf 221199)) (node (lf 1646665) (lf 900805695434719260) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 7748515293456293724172) (lf 1925283) (lf 1925283))) (node (node (lf 13490004101) (lf 3490127) (lf 13490004101) (lf 13490004101)) (node (lf 892971) (lf 117660831383638) (lf 892971) (lf 892971)) (node (lf 112713566560397) (lf 918833285667848244) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 8560181044298291658772) (lf 16040943787) (lf 16040943787))) (node (node (lf 9346855575561) (lf 3408255) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859460787) (lf 7527172381168909221904) (lf 134702859460787) (lf 134702859460787)) (node (lf 102762974726248130400632852) (lf 8855365006862502707272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846332147) (lf 129753781469226) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429905047) (lf 1008895937198424092) (lf 14429905047) (lf 14429905047)) (node (lf 106115557187765) (lf 981894675969933336) (lf 106115557187765) (lf 106115557187765)) (node (lf 990912328639266970) (lf 8707628889501600137224) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 14020102023849557327932) (lf 7748515319844572790844) (lf 14020102023849557327932) (lf 14020102023849557327932)))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 120960372670546) (lf 7158066364012550996100)) (node (lf 4362346521) (lf 981891934036115520) (lf 4362346521) (lf 4362346521)) (node (lf 119310502125705) (lf 1008892086491807772) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443580645) (lf 7969939272735994298380) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 3375457) (lf 13624270987) (lf 13624270987)) (node (lf 11745419407) (lf 864770297587499024) (lf 11745419407) (lf 11745419407)) (node (lf 43435743043599) (lf 8855401024664405458996) (lf 43435743043599) (lf 43435743043599)) (node (lf 131957302051044) (lf 8707836061681529323540) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 3422724115) (lf 89619862028304) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 1080943083460100112) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108004270018969750) (lf 963882476215369804) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 7852433461) (lf 108863597101106) (lf 7852433461) (lf 7852433461))) (node (node (lf 10537361555) (lf 927848737299611694) (lf 10537361555) (lf 10537361555)) (node (lf 17248559293) (lf 131948912214040) (lf 17248559293) (lf 17248559293)) (node (lf 6510321749) (lf 118756383326216) (lf 6510321749) (lf 6510321749)) (node (lf 140754267586798) (lf 7969939299124273365052) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 8707836095766389784658) (lf 13221601413)) (node (lf 1368103) (lf 109964249989192) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 8855337970971087274030) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911047) (lf 93468420816916) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000833945388945089052676) (lf 3342697) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174817425) (lf 7600761199080276983824) (lf 16174817425) (lf 16174817425)) (node (lf 50033618231379) (lf 981886979388637242) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194319) (lf 9002893904764476096550) (lf 16175194319) (lf 16175194319))) (node (node (lf 15944596496403) (lf 107215269134360) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916399648923) (lf 1080959575597105176) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426865737) (lf 1008923970718318676) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577781975) (lf 1605700) (lf 16577781975) (lf 16577781975))) (node (node (lf 85835946946058649289785356) (lf 900818886352986164) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 97926681115943860034904130) (lf 8264925057125391384604) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1008927827197264028) (lf 9002677717688710758412) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3162371) (lf 8117477227315245695044) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 13355835527) (lf 13355835527)) (node (lf 15570616456) (lf 1080977171206242382) (lf 15570616456) (lf 15570616456)) (node (lf 1679437) (lf 7084387492795500675124) (lf 1679437) (lf 1679437)) (node (lf 16175145191) (lf 103364025614356) (lf 16175145191) (lf 16175145191))) (node (node (lf 1140973575) (lf 3408249) (lf 1140973575) (lf 1140973575)) (node (lf 6863008549520194945170) (lf 8043591143241168617488) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327672045651) (lf 927847081992372288) (lf 64327672045651) (lf 64327672045651)) (node (lf 132507192107241) (lf 120957688315946) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85771907383428) (lf 819744752848519196) (lf 85771907383428) (lf 85771907383428)) (node (lf 4094124085) (lf 100063611633688) (lf 4094124085) (lf 4094124085)) (node (lf 50033349713947) (lf 7231754255613330292744) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255332443) (lf 1933420) (lf 8255332443) (lf 8255332443))) (node (node (lf 121506840682637) (lf 963877534855512118) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630687948871) (lf 7084387479601361141788) (lf 56630687948871) (lf 56630687948871)) (node (lf 140752589619360) (lf 107761535320076) (lf 140752589619360) (lf 140752589619360)) (node (lf 3375377) (lf 8707854102468317904964) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 120959835799626) (lf 1204357)) (node (lf 1319063) (lf 1080966176089964602) (lf 1319063) (lf 1319063)) (node (lf 57730333745223) (lf 8043699236229295472668) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876069) (lf 9002893890470824935436) (lf 1876069) (lf 1876069))) (node (node (lf 1812045835) (lf 3342675) (lf 1812045835) (lf 1812045835)) (node (lf 892989) (lf 1080983770423492698) (lf 892989) (lf 892989)) (node (lf 130306960629957) (lf 927840484922605620) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 115458653700116) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1224996691971784716) (lf 89620667195420) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 134153036538034) (lf 8265042144118633463824) (lf 134153036538034) (lf 134153036538034)) (node (lf 12618104419557713690646) (lf 1080973869248577608) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16577880243) (lf 9003001993354556440618) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330320810210796666888) (lf 1080971123422527516) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 105565801365684) (lf 927853678659469336) (lf 105565801365684) (lf 105565801365684)) (node (lf 1810525) (lf 134149546344456) (lf 1810525) (lf 1810525)) (node (lf 1056891) (lf 8707746011679214305340) (lf 1056891) (lf 1056891)))) (node (node (node (lf 73733) (lf 3457327) (lf 120960775323736) (lf 73733)) (node (lf 6510092321) (lf 1080971125838446656) (lf 6510092321) (lf 6510092321)) (node (lf 128106595131529) (lf 810743596075876398) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 8707836057283482812428) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 79170474541072) (lf 131403384971431) (lf 131403384971431)) (node (lf 1504262753983447054) (lf 8855446060660679245876) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 131957302001868) (lf 8707908119275567382548) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 5570453523) (lf 1008895936393117712) (lf 5570453523) (lf 5570453523)) (node (lf 100617260679318) (lf 864776894657298456) (lf 100617260679318) (lf 100617260679318)) (node (lf 48934106603593) (lf 112158239785036) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443654324) (lf 7969939293626715226162) (lf 16443654324) (lf 16443654324))) (node (node (lf 12550627475) (lf 963865988708352046) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 117655797940248) (lf 565315) (lf 565315)) (node (lf 6510321693) (lf 134149546344456) (lf 6510321693) (lf 6510321693)) (node (lf 1056865) (lf 8707836083671761879100) (lf 1056865) (lf 1056865)))) (node (node (node (lf 1006706695) (lf 3473723) (lf 9003056058540317540434) (lf 1006706695)) (node (lf 1324114368627269638) (lf 981896882039767116) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 129206509478091) (lf 8265069182209072152622) (lf 129206509478091) (lf 129206509478091)) (node (lf 15503777959) (lf 97866467393556) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720901) (lf 3441009) (lf 86321394720901) (lf 86321394720901)) (node (lf 63225610018867) (lf 8855139796094808195088) (lf 63225610018867) (lf 63225610018867)) (node (lf 120410953375891) (lf 1080966173204283450) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911055) (lf 120957419880486) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944596496389) (lf 113262784528408) (lf 15944596496389) (lf 15944596496389)) (node (lf 138001394393243) (lf 918833285130780696) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332287234073) (lf 1080983764853276756) (lf 53332287234073) (lf 53332287234073)) (node (lf 70926621122665) (lf 129755526299716) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85837127663780156267462668) (lf 1008905283517022260) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125907840344261) (lf 7084360458003596869660) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585337444088905816) (lf 8560036924712169029644) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 3227907) (lf 120959433146436) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7305658333200028598407) (lf 3162439) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3959775243) (lf 119857706909780) (lf 3959775243) (lf 3959775243)) (node (lf 59929625469003) (lf 837768494790950964) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175145161) (lf 9002857866071852417044) (lf 16175145161) (lf 16175145161))) (node (node (lf 5301985295) (lf 3539321) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 6863008529720864587792) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135158293) (lf 105561170018368) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248952557) (lf 7453331375972059414570) (lf 17248952557) (lf 17248952557))) (node (node (lf 98966516703364) (lf 864780749122306076) (lf 98966516703364) (lf 98966516703364)) (node (lf 499771) (lf 1080966172666970136) (lf 499771) (lf 499771)) (node (lf 12765696388745191374874) (lf 8117197971152999383048) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846250203) (lf 129756465823826) (lf 16846250203) (lf 16846250203))) (node (node (lf 121508719730837) (lf 1008913531129298998) (lf 121508719730837) (lf 121508719730837)) (node (lf 127007486189767) (lf 837755300651417628) (lf 127007486189767) (lf 127007486189767)) (node (lf 13060808272824844976194) (lf 127552744914956) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3522833) (lf 9003074065242245660740) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 7969939306820854759498) (lf 1204359)) (node (lf 1237135) (lf 918841539252813888) (lf 1237135) (lf 1237135)) (node (lf 48933166948361) (lf 927827290783072284) (lf 48933166948361) (lf 48933166948361)) (node (lf 860261) (lf 8117477196528920117260) (lf 860261) (lf 860261))) (node (node (lf 5033287691) (lf 3424599) (lf 5033287691) (lf 5033287691)) (node (lf 1433647) (lf 123158389522528) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464516) (lf 8855364995867386429492) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584194661) (lf 129752305074196) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731956873) (lf 783715955024183312) (lf 9731956873) (lf 9731956873)) (node (lf 134153036538004) (lf 927820693713305616) (lf 134153036538004) (lf 134153036538004)) (node (lf 135804250415303) (lf 963880279473832008) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056519836713138) (lf 1458226) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946378259) (lf 878301994572759086) (lf 1946378259) (lf 1946378259)) (node (lf 105565801316508) (lf 1008918473160097816) (lf 105565801316508) (lf 105565801316508)) (node (lf 53332555816989) (lf 7305793433487435923464) (lf 53332555816989) (lf 53332555816989)) (node (lf 974959) (lf 8560181066288524214332) (lf 974959) (lf 974959)))) (node (node (node (lf 4630618117) (lf 3195187) (lf 127558113624156) (lf 4630618117)) (node (lf 12953329809) (lf 927851487487967304) (lf 12953329809) (lf 12953329809)) (node (lf 1044945627757707400) (lf 819750795330633774) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986815079) (lf 9003056020057410568204) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143932939) (lf 3195235) (lf 42333143932939) (lf 42333143932939)) (node (lf 1433745) (lf 1080943082922508304) (lf 1433745) (lf 1433745)) (node (lf 131405532717199) (lf 1008906378532257846) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211023) (lf 93469628776486) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161191059) (lf 89620666875928) (lf 14161191059) (lf 14161191059)) (node (lf 1107986125593821334) (lf 85767544340504) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526963769431) (lf 981896877006602316) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023543) (lf 1540156) (lf 2023543) (lf 2023543))) (node (node (lf 14698373275) (lf 1008901984982138926) (lf 14698373275) (lf 14698373275)) (node (lf 1614019) (lf 123153356161048) (lf 1614019) (lf 1614019)) (node (lf 6241755165) (lf 6272559594774731063308) (lf 6241755165) (lf 6241755165)) (node (lf 8658034753) (lf 9003002003250161090620) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 8707908156658962727000) (lf 4764852231)) (node (lf 15503581351) (lf 112163273244748) (lf 15503581351) (lf 15503581351)) (node (lf 129206375243915) (lf 1080959575597416494) (lf 129206375243915) (lf 129206375243915)) (node (lf 66528037642341) (lf 1212436) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 702640716170477700) (lf 3539313) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102816619602099) (lf 7379481334988652527632) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089988771729391762) (lf 8265042170506912530496) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1974385) (lf 9003001991155533185062) (lf 1974385) (lf 1974385))) (node (node (lf 29139004465157) (lf 119859854393368) (lf 29139004465157) (lf 29139004465157)) (node (lf 1126003273486450858) (lf 981883680853491736) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123709622509769) (lf 131949449314388) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872528070710259515480) (lf 134153707094086) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 121506572230805) (lf 837769597188259894) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026932878649893058) (lf 810733700471226396) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1585337444088872992) (lf 7748398199865981878284) (lf 1585337444088872992) (lf 1585337444088872992)) (node (lf 3326211) (lf 7969939303522319876164) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40133852274697) (lf 3293511) (lf 40133852274697) (lf 40133852274697)) (node (lf 129204361715851) (lf 131952334995540) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132458639373) (lf 8855301945472603127860) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315742795) (lf 7748515297854340235284) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892722831) (lf 3391869) (lf 13892722831) (lf 13892722831)) (node (lf 7852171315) (lf 8043600150440423374864) (lf 7852171315) (lf 7852171315)) (node (lf 64327403610181) (lf 918844280784126024) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 8707709972986590625834) (lf 7986913395) (lf 7986913395))) (node (node (lf 3691192343) (lf 918820090991370268) (lf 3691192343) (lf 3691192343)) (node (lf 4362575925) (lf 105558753935384) (lf 4362575925) (lf 4362575925)) (node (lf 121510733439131) (lf 7231790284410349322248) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255348829) (lf 134154915053656) (lf 8255348829) (lf 8255348829))) (node (node (lf 8117414157133615939732) (lf 864793393975787578) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127008023109831) (lf 8265006121918684200988) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876163) (lf 103363488743436) (lf 1876163) (lf 1876163)) (node (lf 3293461) (lf 120959567364166) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 9002956972751445442630) (lf 155653)) (node (lf 270359) (lf 927843788759089210) (lf 270359) (lf 270359)) (node (lf 8486430125394151096454) (lf 8043681221830785957916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892515) (lf 9002857861673805905932) (lf 1892515) (lf 1892515))) (node (node (lf 9731907719) (lf 3342667) (lf 9731907719) (lf 9731907719)) (node (lf 8633913991695749628042) (lf 1008923975214694486) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12249124504285601103884) (lf 8265042163909842763828) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15906726091) (lf 9002893894868871446548) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892968591) (lf 3539325) (lf 13892968591) (lf 13892968591)) (node (lf 7852171285) (lf 7379562399781945344016) (lf 7852171285) (lf 7852171285)) (node (lf 64327672045589) (lf 918844283200045128) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255332403) (lf 118758665027626) (lf 8255332403) (lf 8255332403))) (node (node (lf 14429642899) (lf 963877533110681628) (lf 14429642899) (lf 14429642899)) (node (lf 499765) (lf 927851479636181016) (lf 499765) (lf 499765)) (node (lf 138003407855771) (lf 91268592222216) (lf 138003407855771) (lf 138003407855771)) (node (lf 7315628093) (lf 7305793462074738245692) (lf 7315628093) (lf 7315628093)))) (node (node (node (lf 1597579) (lf 3211559) (lf 8707908148962381332554) (lf 1597579)) (node (lf 4362346525) (lf 963875884313002048) (lf 4362346525) (lf 4362346525)) (node (lf 128106595147973) (lf 85769960718364) (lf 128106595147973) (lf 128106595147973)) (node (lf 958565) (lf 127552744914956) (lf 958565) (lf 958565))) (node (node (lf 11476770955) (lf 3440987) (lf 11476770955) (lf 11476770955)) (node (lf 11745452199) (lf 810727101253746704) (lf 11745452199) (lf 11745452199)) (node (lf 1062970472097415308) (lf 1080962874132299828) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057873101) (lf 9002956945263654748180) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 720655664502898824) (lf 900827137522073616) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1396180759362289702) (lf 8265105194513416765456) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1108004270019068102) (lf 1008916275747618888) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8121131093) (lf 8707709977384637136946) (lf 8121131093) (lf 8121131093))) (node (node (lf 3959644171) (lf 918829992434565166) (lf 3959644171) (lf 3959644171)) (node (lf 1441222253865304096) (lf 1080977167783411736) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 51133398229021) (lf 108860778528776) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056439) (lf 127555966140476) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10000343173) (lf 3408183) (lf 134156257230956) (lf 10000343173)) (node (lf 1400995) (lf 1008916280780783688) (lf 1400995) (lf 1400995)) (node (lf 50033081294923) (lf 8265006131814288850990) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040927463) (lf 9002758786880050085908) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167521805) (lf 3178857) (lf 5167521805) (lf 5167521805)) (node (lf 1581201) (lf 7084252365015470014480) (lf 1581201) (lf 1581201)) (node (lf 130855776862350) (lf 864793391090106426) (lf 130855776862350) (lf 130855776862350)) (node (lf 7449731119) (lf 8707709970787567370278) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161436819) (lf 107214597963800) (lf 14161436819) (lf 14161436819)) (node (lf 11585104750433446281242) (lf 95663149137944) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 53332287332425) (lf 1008919572671791182) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986667575) (lf 129754989428796) (lf 7986667575) (lf 7986667575))) (node (node (lf 51129237020685) (lf 107214061633582) (lf 51129237020685) (lf 51129237020685)) (node (lf 46734412161093) (lf 7527055294175667142684) (lf 46734412161093) (lf 46734412161093)) (node (lf 123160135155916) (lf 7748299120674179547148) (lf 123160135155916) (lf 123160135155916)) (node (lf 17248952513) (lf 7969885260326791331908) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 9003074085033454960744) (lf 11208302727)) (node (lf 1368201) (lf 981897981551394894) (lf 1368201) (lf 1368201)) (node (lf 8634004080183119200394) (lf 1080959576134516782) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282196226605860044872) (lf 134150351650836) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 918820095555379332) (lf 3342709) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 102816619585683) (lf 7600869285471334072336) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327403610195) (lf 8265060184905422045248) (lf 64327403610195) (lf 64327403610195)) (node (lf 1657395039200723052) (lf 107763548586026) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 99516339626131) (lf 783715955829489692) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362575931) (lf 918834384642424856) (lf 4362575931) (lf 4362575931)) (node (lf 1794139) (lf 5460866824533992112136) (lf 1794139) (lf 1794139)) (node (lf 1007723) (lf 1769560) (lf 1007723) (lf 1007723))) (node (node (lf 103914654638229) (lf 918841538581725238) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630279) (lf 810733702887145500) (lf 1630279) (lf 1630279)) (node (lf 123709823844512) (lf 6936777489418304241676) (lf 123709823844512) (lf 123709823844512)) (node (lf 3326217) (lf 8117540277710028996676) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 9518817189505810874372) (lf 3522845) (lf 8707908146763358076998) (lf 9518817189505810874372)) (node (lf 188431) (lf 981886984287633466) (lf 188431) (lf 188431)) (node (lf 48933166964805) (lf 7600977378459460927516) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990851) (lf 7969876222341210996748) (lf 1990851) (lf 1990851))) (node (node (lf 13490069641) (lf 3162451) (lf 13490069641) (lf 13490069641)) (node (lf 4093992973) (lf 1008926174237950042) (lf 4093992973) (lf 4093992973)) (node (lf 130306960629963) (lf 8265060178308352278580) (lf 130306960629963) (lf 130306960629963)) (node (lf 16846250187) (lf 111060607123476) (lf 16846250187) (lf 16846250187))) (node (node (lf 18143082815497) (lf 3441023) (lf 18143082815497) (lf 18143082815497)) (node (lf 134702322573461) (lf 7600959357463881646096) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 927851482454802504) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 134151828045866) (lf 16443662547) (lf 16443662547))) (node (node (lf 963870385950048390) (lf 1008892084880957468) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115557187741) (lf 1008916274136809496) (lf 106115557187741) (lf 106115557187741)) (node (lf 1126020867820241050) (lf 1114120) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 14020102023849020457020) (lf 7969876248729490063420) (lf 14020102023849020457020) (lf 14020102023849020457020)))) (node (node (node (lf 1089541) (lf 3457325) (lf 127557442535506) (lf 1089541)) (node (lf 6509830169) (lf 1008911880586788928) (lf 6509830169) (lf 6509830169)) (node (lf 128106595147913) (lf 1080949680529866780) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 9002956940865608237068) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476885643) (lf 3408225) (lf 11476885643) (lf 11476885643)) (node (lf 16040452263) (lf 900799095143333904) (lf 16040452263) (lf 16040452263)) (node (lf 61028197556239) (lf 8265123228703135580212) (lf 61028197556239) (lf 61028197556239)) (node (lf 1080994218402152652) (lf 9002983966861419020308) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5570207763) (lf 107212048072720) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418983) (lf 783712100156669976) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108003719927611542) (lf 981896874993287244) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 112434528969722038816768052) (lf 115460666966066) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10537361547) (lf 95668451049518) (lf 10537361547) (lf 10537361547)) (node (lf 17248559265) (lf 8053751832) (lf 17248559265) (lf 17248559265)) (node (lf 53332555767837) (lf 120955406614536) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105473) (lf 9002956967253887303740) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 9002984000946279481426) (lf 13221666949)) (node (lf 30239724199943) (lf 927853686511222860) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291233316286277107722) (lf 900815591039369262) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911015) (lf 8707628896098669903892) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321394720907) (lf 3285391) (lf 86321394720907) (lf 86321394720907)) (node (lf 131954281660560) (lf 702640712344371216) (lf 131954281660560) (lf 131954281660560)) (node (lf 102158438002440724053245970) (lf 1008908577555513402) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194287) (lf 108862791794726) (lf 16175194287) (lf 16175194287))) (node (node (lf 46730922074131) (lf 109964249595928) (lf 46730922074131) (lf 46730922074131)) (node (lf 138001394393267) (lf 95665565057048) (lf 138001394393267) (lf 138001394393267)) (node (lf 48933972287513) (lf 1080981565829988436) (lf 48933972287513) (lf 48933972287513)) (node (lf 16577781943) (lf 115461874925636) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127537679366701088780) (lf 900827139937992756) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 97926681079912863791333380) (lf 8855220867485170778140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 121510666272924) (lf 91268860657676) (lf 121510666272924) (lf 121510666272924)) (node (lf 3187075) (lf 8707773037675025088580) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 1080977173353726030) (lf 1400875) (lf 1400875)) (node (lf 51132458688581) (lf 837768492375031860) (lf 51132458688581) (lf 51132458688581)) (node (lf 15638257865) (lf 7748479269057321205780) (lf 15638257865) (lf 15638257865))) (node (node (lf 3154255887) (lf 3424633) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 8264952072126085890064) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51132995624981) (lf 981890277923520576) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175194349) (lf 127554758180906) (lf 16175194349) (lf 16175194349))) (node (node (lf 98966516703378) (lf 878301993364799516) (lf 98966516703378) (lf 98966516703378)) (node (lf 33539064504349) (lf 864793387331960856) (lf 33539064504349) (lf 33539064504349)) (node (lf 67626072694811) (lf 7305541231908302716936) (lf 67626072694811) (lf 67626072694811)) (node (lf 8255135803) (lf 1998964) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719763613) (lf 981884785264377910) (lf 121508719763613) (lf 121508719763613)) (node (lf 98531217785703672605851654) (lf 7379535384781250838556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843877) (lf 1146892) (lf 843877) (lf 843877)) (node (lf 3408145) (lf 9003002007648207601732) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 127556905664586) (lf 1335429)) (node (lf 1319055) (lf 1080971125435793466) (lf 1319055) (lf 1319055)) (node (lf 48933166964745) (lf 8265060165114212745244) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315726437) (lf 108861046964236) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885787659) (lf 3424597) (lf 2885787659) (lf 2885787659)) (node (lf 892941) (lf 119859854639194) (lf 892941) (lf 892941)) (node (lf 121509793800333) (lf 7896134304032744914996) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 118757188632596) (lf 1941613) (lf 1941613))) (node (node (lf 1224996691971784712) (lf 95668450910254) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1098981675319574676) (lf 900799098364952592) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 119311441748167) (lf 109959216529480) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315731) (lf 8707908131370195288106) (lf 16846315731) (lf 16846315731))) (node (node (lf 10330573015638421454868) (lf 107212853674012) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 864795044787683484) (lf 112155823800344) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 53332555817045) (lf 7231970428395444469768) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056879) (lf 9002893916859104002108) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 127557845188696) (lf 4630585349)) (node (lf 10805813393) (lf 105564055994432) (lf 10805813393) (lf 10805813393)) (node (lf 128107668906121) (lf 8264952088618760306734) (lf 128107668906121) (lf 128107668906121)) (node (lf 1099008067021611204) (lf 9002983962463372509196) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 131403384971407) (lf 963849490866044944) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322920480632667160590) (lf 1008905280631341108) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1957999) (lf 9003056024455457079316) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 1080953530431176720) (lf 10134659219) (lf 10134659219)) (node (lf 135252212596902) (lf 900805692213133336) (lf 135252212596902) (lf 135252212596902)) (node (lf 66526426882133) (lf 8265105227498765598796) (lf 66526426882133) (lf 66526426882133)) (node (lf 134706416615604) (lf 9002983983354093436978) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14698111123) (lf 963877534318641198) (lf 14698111123) (lf 14698111123)) (node (lf 581699) (lf 1008926169741606936) (lf 581699) (lf 581699)) (node (lf 6241820749) (lf 9002956938666584981512) (lf 6241820749) (lf 6241820749)) (node (lf 1056833) (lf 9002983988851651575868) (lf 1056833) (lf 1056833)))) (node (node (node (lf 2617319431) (lf 3506491) (lf 9003074072938827055186) (lf 2617319431)) (node (lf 1324114369164140550) (lf 1008918479804039244) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 113813212455051) (lf 963865983540953134) (lf 113813212455051) (lf 113813212455051)) (node (lf 9076870068535266164902) (lf 7969795161945964691476) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112709673787525) (lf 3457393) (lf 112709673787525) (lf 112709673787525)) (node (lf 32439150206995) (lf 702640714760290320) (lf 32439150206995) (lf 32439150206995)) (node (lf 133605092909203) (lf 7527172407557188288576) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040911023) (lf 129753513033766) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004497941) (lf 13086916632) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816351084699) (lf 927840484519739416) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769369) (lf 119854821228628) (lf 66526963769369) (lf 66526963769369)) (node (lf 66528306077785) (lf 134153572876356) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663781805736230924) (lf 1008905279020490804) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 112713432342661) (lf 7379508363183486566428) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401323098144) (lf 6936741460621285212172) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3260675) (lf 127556503011396) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (node (lf 32438747488267) (lf 119859854393428) (lf 32438747488267) (lf 32438747488267)) (node (lf 51132458688525) (lf 7379562419573154644020) (lf 51132458688525) (lf 51132458688525)) (node (lf 1080992019110461640) (lf 7305793440084505690132) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731956875) (lf 3187075) (lf 9731956875) (lf 9731956875)) (node (lf 1482805) (lf 7527091316375616405520) (lf 1482805) (lf 1482805)) (node (lf 51133264076869) (lf 8855446067257749012544) (lf 51133264076869) (lf 51133264076869)) (node (lf 17248952553) (lf 103365502009386) (lf 17248952553) (lf 17248952553))) (node (node (lf 1237015) (lf 878307490923020316) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 900825483422728216) (lf 4094124061) (lf 4094124061)) (node (lf 12765696388745191309338) (lf 8559919828922833928200) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16846250171) (lf 134154512400466) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730829) (lf 1080963977066709046) (lf 121508719730829) (lf 121508719730829)) (node (lf 113812943986823) (lf 7379562406379015110684) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892581) (lf 129751768203276) (lf 1892581) (lf 1892581)) (node (lf 3178773) (lf 111063962566726) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 9002956974950468698186) (lf 1335431)) (node (lf 87971266216078) (lf 927847087293972544) (lf 87971266216078) (lf 87971266216078)) (node (lf 57729259970569) (lf 8855364982673246896156) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 8707773006888699510796) (lf 7852630117) (lf 7852630117))) (node (node (lf 5033385995) (lf 3490135) (lf 5033385995) (lf 5033385995)) (node (lf 61026049810471) (lf 131952335061104) (lf 61026049810471) (lf 61026049810471)) (node (lf 990904631520952460) (lf 927840487338524724) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584194637) (lf 134150351650836) (lf 7584194637) (lf 7584194637))) (node (node (lf 88520417976457) (lf 810737552788455440) (lf 88520417976457) (lf 88520417976457)) (node (lf 1499191) (lf 981863889644453904) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 8265123239698251857992) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 120958225186866) (lf 2007157) (lf 2007157))) (node (node (lf 1946378251) (lf 837765199141748782) (lf 1946378251) (lf 1946378251)) (node (lf 1581121) (lf 1080976068271767576) (lf 1581121) (lf 1581121)) (node (lf 51133398294605) (lf 107761266884616) (lf 51133398294605) (lf 51133398294605)) (node (lf 1720445434587955310) (lf 111063291478076) (lf 1720445434587955310) (lf 1720445434587955310)))) (node (node (node (lf 172037) (lf 3277107) (lf 129757136912476) (lf 172037)) (node (lf 15100813457) (lf 109964249694280) (lf 15100813457) (lf 15100813457)) (node (lf 8560262138234951729288) (lf 837765193840148526) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274567) (lf 9003074034455920082956) (lf 7047274567) (lf 7047274567))) (node (node (lf 15944059559941) (lf 3228003) (lf 15944059559941) (lf 15944059559941)) (node (lf 1974447) (lf 79172890460176) (lf 1974447) (lf 1974447)) (node (lf 131405532684431) (lf 1080963973643927606) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584210991) (lf 1359910) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013723795) (lf 107212852920344) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 1008892084880637976) (lf 1531963) (lf 1531963)) (node (lf 53332287348761) (lf 8855446073854818779212) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147507) (lf 115461338054716) (lf 8121147507) (lf 8121147507))) (node (node (lf 8043618171440365453450) (lf 1008913530592428078) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 131949449314328) (lf 1630403) (lf 1630403)) (node (lf 123709890977997) (lf 81373255860236) (lf 123709890977997) (lf 123709890977997)) (node (lf 8657969249) (lf 8707908141265799938108) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2617434119) (lf 3408193) (lf 9003056061838852423768) (lf 2617434119)) (node (lf 12282290311) (lf 113260637093966) (lf 12282290311) (lf 12282290311)) (node (lf 120410416439435) (lf 95665565368366) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528037642313) (lf 115458653700116) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7526974222789667537028) (lf 3178869) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 100617462112403) (lf 783705505637187600) (lf 100617462112403) (lf 100617462112403)) (node (lf 1089990970752647314) (lf 8855337980866691924032) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 62129856946281) (lf 97867943788586) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46732801187861) (lf 123158389325848) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126003273486450842) (lf 1008905279020367896) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123159866687688) (lf 8855446079352376918102) (lf 123159866687688) (lf 123159866687688)) (node (lf 13872528070710259417176) (lf 1654858) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 103914386186381) (lf 878304194132918326) (lf 103914386186381) (lf 103914386186381)) (node (lf 918844288368394372) (lf 7896017197248293535772) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 141302345474265) (lf 7969759128750899150860) (lf 141302345474265) (lf 141302345474265)) (node (lf 3350935) (lf 8117513256112264724548) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 3457353) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 837765199679471754) (lf 131948912214083) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928551661581) (lf 864790092555223092) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 7969876226739257507860) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745222795) (lf 3416479) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412501) (lf 8855256889685120040976) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972254741) (lf 7896125307828606435400) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679251) (lf 107763548586026) (lf 7852679251) (lf 7852679251))) (node (node (lf 5838675991) (lf 927831143905607708) (lf 5838675991) (lf 5838675991)) (node (lf 4362575901) (lf 1008911876090232856) (lf 4362575901) (lf 4362575901)) (node (lf 138003542139083) (lf 81372987424776) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658002013) (lf 129757136912476) (lf 8658002013) (lf 8658002013))) (node (node (lf 8117414157133615939724) (lf 878307492936286266) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 118211393151111) (lf 864776898415689756) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876131) (lf 7969840193544191967244) (lf 1876131) (lf 1876131)) (node (lf 3326229) (lf 127556637229126) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 548869) (lf 3391773) (lf 8707836089169320017990) (lf 548869)) (node (lf 270351) (lf 927848738104918074) (lf 270351) (lf 270351)) (node (lf 8486466154191170060422) (lf 8265042150715703230492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 7453367388276404027404) (lf 1990891) (lf 1990891))) (node (node (lf 13490004103) (lf 3490125) (lf 13490004103) (lf 13490004103)) (node (lf 499755) (lf 1008923977362178134) (lf 499755) (lf 499755)) (node (lf 121509793849541) (lf 8855337974269622157364) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726059) (lf 108861583835156) (lf 15906726059) (lf 15906726059))) (node (node (lf 7600842263877932630150) (lf 3359103) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11363716799950764785684) (lf 7527136352371890192400) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 64327135043605) (lf 927851480038883400) (lf 64327135043605) (lf 64327135043605)) (node (lf 7718199347) (lf 120957688315946) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159239) (lf 981874339434151964) (lf 12282159239) (lf 12282159239)) (node (lf 4094074909) (lf 109956800512024) (lf 4094074909) (lf 4094074909)) (node (lf 138003407790235) (lf 93467615510536) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102023849557459036) (lf 7453367414664683094076) (lf 14020102023849557459036) (lf 14020102023849557459036)))) (node (node (node (lf 1335443) (lf 3309863) (lf 9003074068540780544074) (lf 1335443)) (node (lf 6509830173) (lf 963877535526600768) (lf 6509830173) (lf 6509830173)) (node (lf 110514274869385) (lf 8265123215508996046876) (lf 110514274869385) (lf 110514274869385)) (node (lf 827461) (lf 129751768203276) (lf 827461) (lf 827461))) (node (node (lf 13624254603) (lf 3490139) (lf 13624254603) (lf 13624254603)) (node (lf 11745452175) (lf 819734300642705424) (lf 11745452175) (lf 11745452175)) (node (lf 1695823) (lf 98964100251700) (lf 1695823) (lf 1695823)) (node (lf 132507057823949) (lf 8117540251321749930004) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1204243) (lf 918823943845543952) (lf 1204243) (lf 1204243)) (node (lf 1396180759362289686) (lf 963849493148254224) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 972895731106496662) (lf 1080973869785677896) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8121131061) (lf 9002857882564526833714) (lf 8121131061) (lf 8121131061))) (node (node (lf 6107389979) (lf 918841538044854318) (lf 6107389979) (lf 6107389979)) (node (lf 175930450911264) (lf 117653516222488) (lf 175930450911264) (lf 175930450911264)) (node (lf 6241869853) (lf 111059801817096) (lf 6241869853) (lf 6241869853)) (node (lf 2056431) (lf 129754989428796) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 8117540285406610391122) (lf 13221568645)) (node (lf 1466531) (lf 1080973874818842696) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 900815588623450158) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577798375) (lf 6567806583544469602324) (lf 16577798375) (lf 16577798375))) (node (node (lf 1946263557) (lf 3211625) (lf 1946263557) (lf 1946263557)) (node (lf 1974465) (lf 7379400270195359711248) (lf 1974465) (lf 1974465)) (node (lf 1071970524325265550) (lf 8855337977568157040698) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194347) (lf 107763280150566) (lf 16175194347) (lf 16175194347))) (node (node (lf 7748434236364146507923) (lf 107214866432024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104750433446215706) (lf 963865983540641816) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 66526963769429) (lf 1080977167783460942) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577880279) (lf 134153036005436) (lf 16577880279) (lf 16577880279))) (node (node (lf 51131384569877) (lf 837768497676632116) (lf 51131384569877) (lf 51131384569877)) (node (lf 55531042086981) (lf 7600842270470639566876) (lf 55531042086981) (lf 55531042086981)) (node (lf 1008927827197264028) (lf 7969660049559096819724) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 17248821441) (lf 111063828348996) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 13355786375) (lf 13355786375)) (node (lf 1908903) (lf 1008919577168183374) (lf 1908903) (lf 1908903)) (node (lf 8634058123378647646346) (lf 819754093865517108) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13282196226605860028488) (lf 7231970434992514236436) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 810727103401459728) (lf 133603213631667) (lf 133603213631667)) (node (lf 48933972369429) (lf 8855355995265201438784) (lf 48933972369429) (lf 48933972369429)) (node (lf 1657395039200723048) (lf 1392682) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 99516339626117) (lf 878297595318222876) (lf 99516339626117) (lf 99516339626117)) (node (lf 35738222026781) (lf 963870381587218456) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398278219) (lf 6272523563778688778248) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007707) (lf 1802332) (lf 1007707) (lf 1007707))) (node (node (lf 121506840682645) (lf 927848737836482614) (lf 121506840682645) (lf 121506840682645)) (node (lf 47834058006599) (lf 7527091322972686172188) (lf 47834058006599) (lf 47834058006599)) (node (lf 1153045214430691488) (lf 97865930522636) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3244301) (lf 8707836088069808390212) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 115462277578826) (lf 1106053)) (node (lf 1288047087359016974) (lf 1008908582051905594) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 57729259987013) (lf 918820091528314908) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990819) (lf 8117450174931155845132) (lf 1990819) (lf 1990819))) (node (node (lf 900799099506311300) (lf 3277139) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7315218445) (lf 1008926176385433690) (lf 7315218445) (lf 7315218445)) (node (lf 121509793849485) (lf 8855355988668131672116) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846250155) (lf 8117477200926966628372) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035172900632860393480) (lf 3506559) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702859460757) (lf 900799095949033488) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106587207) (lf 963880277192114248) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662515) (lf 8707836073776157229098) (lf 16443662515) (lf 16443662515))) (node (node (lf 13745439023113) (lf 1008913529384468508) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399665309) (lf 1080973869248479256) (lf 103916399665309) (lf 103916399665309)) (node (lf 1126020867820175514) (lf 118756383326216) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 14020074998952721350716) (lf 8117450201319434911804) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 872488965) (lf 3359023) (lf 129756465823826) (lf 872488965)) (node (lf 4362346513) (lf 1008913531800387648) (lf 4362346513) (lf 4362346513)) (node (lf 128107668906181) (lf 7084360467899201519662) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 8117540246923703418892) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624369291) (lf 3440993) (lf 13624369291) (lf 13624369291)) (node (lf 16040452239) (lf 918813493921251344) (lf 16040452239) (lf 16040452239)) (node (lf 1504245711217672206) (lf 8855419039062914973748) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 131957302051020) (lf 8707854076080038838292) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 3422773267) (lf 981874338628845584) (lf 3422773267) (lf 3422773267)) (node (lf 135801968418967) (lf 810733698323546136) (lf 135801968418967) (lf 135801968418967)) (node (lf 1777753) (lf 1008918473160163404) (lf 1777753) (lf 1777753)) (node (lf 16443654372) (lf 129754318340146) (lf 16443654372) (lf 16443654372))) (node (node (lf 12550643867) (lf 95663149309998) (lf 12550643867) (lf 12550643867)) (node (lf 140750441906336) (lf 1008923970718318616) (lf 140750441906336) (lf 140750441906336)) (node (lf 6510321741) (lf 127552476479496) (lf 6510321741) (lf 6510321741)) (node (lf 1056889) (lf 8117540273311982485564) (lf 1056889) (lf 1056889)))) (node (node (node (lf 882786900221427845) (lf 3391803) (lf 8707854110164899299410) (lf 882786900221427845)) (node (lf 56628540203047) (lf 112163272949836) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 918829987132964910) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781959) (lf 9002776801278559600660) (lf 16577781959) (lf 16577781959))) (node (node (lf 112709673787531) (lf 3375473) (lf 112709673787531) (lf 112709673787531)) (node (lf 1466419) (lf 8043483056850111528976) (lf 1466419) (lf 1466419)) (node (lf 102158438020455122562727954) (lf 1080966172667183162) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943823) (lf 111061815083046) (lf 16040943823) (lf 16040943823))) (node (node (lf 29139004465171) (lf 112161125400600) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916399583387) (lf 864790088797028376) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426865689) (lf 117655797940308) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577650871) (lf 118760409858116) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280084) (lf 107214463991860) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926681115941660810297348) (lf 783712105122873372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123160135041180) (lf 6936723446222775697420) (lf 123160135041180) (lf 123160135041180)) (node (lf 3195139) (lf 115461874925636) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 13355901063) (lf 13355901063)) (node (lf 3959808043) (lf 113262784872526) (lf 3959808043) (lf 3959808043)) (node (lf 59928551710789) (lf 8264979113515059462196) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175145189) (lf 7969840197942238478356) (lf 16175145189) (lf 16175145189))) (node (node (lf 5301739535) (lf 3449251) (lf 5301739535) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 8855247882485865283600) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135158341) (lf 1008911876090396736) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194345) (lf 129753781469226) (lf 16175194345) (lf 16175194345))) (node (node (lf 98966046916740) (lf 837759151358033948) (lf 98966046916740) (lf 98966046916740)) (node (lf 4094124085) (lf 918836583665713176) (lf 4094124085) (lf 4094124085)) (node (lf 67626072629275) (lf 7453115184498247565320) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846315739) (lf 118761349382226) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386137229) (lf 981891933365026870) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217821732469624815622) (lf 7527109337371195686940) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942183) (lf 118756651761676) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 8707908145663846449220) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 129755928952906) (lf 1597573)) (node (lf 1269911) (lf 107214866939962) (lf 1269911) (lf 1269911)) (node (lf 57729259986953) (lf 8855355975473992138780) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 8560181039900245147660) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033271307) (lf 3359063) (lf 5033271307) (lf 5033271307)) (node (lf 7315365901) (lf 1080987066810892384) (lf 7315365901) (lf 7315365901)) (node (lf 130305886822541) (lf 8043708256622689763380) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194667) (lf 120956211920916) (lf 7584194667) (lf 7584194667))) (node (node (lf 1224996691971768328) (lf 131952334995523) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 134152566751380) (lf 918813494458548240) (lf 134152566751380) (lf 134152566751380)) (node (lf 135804250415315) (lf 8265105225299742343240) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315699) (lf 103366038880306) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573015638421454856) (lf 810743601377476654) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 105565801365660) (lf 963882476215304216) (lf 105565801365660) (lf 105565801365660)) (node (lf 53332555817037) (lf 103363220307976) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007735) (lf 108864268189756) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1409392645) (lf 3522863) (lf 129756868477016) (lf 1409392645)) (node (lf 12953329821) (lf 107215269593152) (lf 12953329821) (lf 12953329821)) (node (lf 1044953874296258756) (lf 8855247898978539700270) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1892455) (lf 8707854071681992327180) (lf 1892455) (lf 1892455))) (node (node (lf 15944059559947) (lf 3539297) (lf 15944059559947) (lf 15944059559947)) (node (lf 1071952929991475342) (lf 981863889643962384) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 131405532717255) (lf 1080962874669400116) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211051) (lf 9003074038853966594068) (lf 7584211051) (lf 7584211051))) (node (node (lf 10403094675) (lf 89619862323216) (lf 10403094675) (lf 10403094675)) (node (lf 135252212596886) (lf 918820090991050776) (lf 135252212596886) (lf 135252212596886)) (node (lf 48934106603545) (lf 963882478497087564) (lf 48934106603545) (lf 48934106603545)) (node (lf 134706416615604) (lf 9003001997752602951730) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12550627467) (lf 981880387217866798) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 1080983764853276696) (lf 614467) (lf 614467)) (node (lf 51132995575837) (lf 9002983960264349253640) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658034801) (lf 8560280145480326545468) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4764803079) (lf 3522875) (lf 8707854113463434182744) (lf 4764803079)) (node (lf 12282355879) (lf 1080976071694614604) (lf 12282355879) (lf 12282355879)) (node (lf 129207314784459) (lf 981880382318870574) (lf 129207314784459) (lf 129207314784459)) (node (lf 1908841) (lf 9002812830075578630164) (lf 1908841) (lf 1908841))) (node (node (lf 112710479126669) (lf 3482023) (lf 112710479126669) (lf 112710479126669)) (node (lf 11289920813158069854226) (lf 6641611572038928285712) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1089990970954113218) (lf 7600959383852160712768) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16040714415) (lf 134151559610406) (lf 16040714415) (lf 16040714415))) (node (node (lf 46731190542357) (lf 117658683621400) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260109995) (lf 98961684070424) (lf 138001260109995) (lf 138001260109995)) (node (lf 66526426767385) (lf 1080987063388209236) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643749955258445950943320) (lf 1622086) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 86322065875085) (lf 1008913530995081268) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907571875973) (lf 7527082315773431414812) (lf 125907571875973) (lf 125907571875973)) (node (lf 12987084341976316444704) (lf 7231889365801174908940) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 3285391) (lf 129755526299716) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13745036271623) (lf 3227975) (lf 13745036271623) (lf 13745036271623)) (node (lf 102816082649227) (lf 123156241842260) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928551710733) (lf 864790090139303988) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925227) (lf 7453367392674450538516) (lf 1925227) (lf 1925227))) (node (node (lf 9731956871) (lf 3219847) (lf 9731956871) (lf 9731956871)) (node (lf 4094074931) (lf 7600878292670588829712) (lf 4094074931) (lf 4094074931)) (node (lf 64327672078421) (lf 1008911877701107776) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153054011731837160) (lf 7969840210036866383914) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1677910035) (lf 900827138327379996) (lf 1677910035) (lf 1677910035)) (node (lf 4362575925) (lf 918839882200645656) (lf 4362575925) (lf 4362575925)) (node (lf 121510733439179) (lf 8707493781512778776584) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 120960775323736) (lf 16846119099) (lf 16846119099))) (node (node (lf 6936696433977169445004) (lf 1080971125167358006) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127008023060679) (lf 7527136358968959959068) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925349) (lf 134149814779916) (lf 1925349) (lf 1925349)) (node (lf 3195157) (lf 115462009143366) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 9002983996548232970314) (lf 1597575)) (node (lf 1318945) (lf 927848738507571264) (lf 1318945) (lf 1318945)) (node (lf 57730333745161) (lf 981870486714220572) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693637) (lf 115458116829196) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033517067) (lf 3178841) (lf 5033517067) (lf 5033517067)) (node (lf 1360147563759878182) (lf 131954482544752) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 1062962225558880396) (lf 963869282075836468) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 925805) (lf 7969939277134040809492) (lf 925805) (lf 925805))) (node (node (lf 9731940489) (lf 837759150552727568) (lf 9731940489) (lf 9731940489)) (node (lf 30239992635415) (lf 1008885487811330064) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164807) (lf 8855419050058031251528) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121131123) (lf 134152364916786) (lf 8121131123) (lf 8121131123))) (node (node (lf 3959660571) (lf 864786796906020910) (lf 3959660571) (lf 3959660571)) (node (lf 175926223011872) (lf 112158239719448) (lf 175926223011872) (lf 175926223011872)) (node (lf 6241869909) (lf 7748515291257270468616) (lf 6241869909) (lf 6241869909)) (node (lf 2105595) (lf 8117477222917199183932) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630683653) (lf 3326259) (lf 134155183489116) (lf 4630683653)) (node (lf 15101075617) (lf 963880284506996808) (lf 15101075617) (lf 15101075617)) (node (lf 1044953874296258696) (lf 837765196256067630) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7047274535) (lf 7231871355800711905300) (lf 7047274535) (lf 7047274535))) (node (node (lf 1140957189) (lf 3260771) (lf 1140957189) (lf 1140957189)) (node (lf 12953444497) (lf 6420169578360718196752) (lf 12953444497) (lf 12953444497)) (node (lf 130855776895174) (lf 7379562422871689527354) (lf 130855776895174) (lf 130855776895174)) (node (lf 7449960527) (lf 129753513033766) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161207443) (lf 95668450738200) (lf 14161207443) (lf 14161207443)) (node (lf 33539064487979) (lf 1080949679992307736) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526426882121) (lf 1008918474770874444) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147495) (lf 118759872987196) (lf 8121147495) (lf 8121147495))) (node (node (lf 1286173) (lf 1080959579020197934) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 6641611578635998052380) (lf 1663171) (lf 1663171)) (node (lf 123709890977949) (lf 6936642381429482881036) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657969217) (lf 9003074060844199149628) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4765048839) (lf 3440961) (lf 9003074076237361938520) (lf 4765048839)) (node (lf 15503646887) (lf 113262784577614) (lf 15503646887) (lf 15503646887)) (node (lf 129206509461643) (lf 8265105211006091182126) (lf 129206509461643) (lf 129206509461643)) (node (lf 13282196226605860044900) (lf 118757188632596) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 918813498284261508) (lf 3195253) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133602945179827) (lf 6862999522521609830416) (lf 133602945179827) (lf 133602945179827)) (node (lf 8929206034056095482002) (lf 900825486644019264) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132323242088) (lf 6936777505910978658346) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 83418980732527781374738436) (lf 131954482479128) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1126003273486385306) (lf 1080962874132037656) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15034163414) (lf 1008923972329013334) (lf 15034163414) (lf 15034163414)) (node (lf 13872528070710125199448) (lf 120959835799626) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 121506572230797) (lf 864791194952532022) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412634141899923931268) (lf 8043591149838238384156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890961569) (lf 8560054939110678544396) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211529) (lf 8560235113882099269700) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205143286557491204) (lf 3162443) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1053944579064422562) (lf 131954482479188) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59929625468941) (lf 7600959377255090946100) (lf 59929625468941) (lf 59929625468941)) (node (lf 7181262891) (lf 8117450179329202356244) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706443) (lf 3441021) (lf 13892706443) (lf 13892706443)) (node (lf 4094074901) (lf 7379535378184181071888) (lf 4094074901) (lf 4094074901)) (node (lf 64327403610133) (lf 8043699260418551283784) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679219) (lf 8707746001783609655338) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691175955) (lf 927848736091652124) (lf 3691175955) (lf 3691175955)) (node (lf 532541) (lf 1080969471201902616) (lf 532541) (lf 532541)) (node (lf 121510733373595) (lf 7748299118475156291592) (lf 121510733373595) (lf 121510733373595)) (node (lf 7852630109) (lf 134155183489116) (lf 7852630109) (lf 7852630109))) (node (node (lf 8117414155484147122316) (lf 900827140340645946) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127007486173319) (lf 7527172387765978988572) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925351) (lf 8117414146134136815628) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 129755660517446) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 155655) (lf 3473693) (lf 9002983994349209714758) (lf 155655)) (node (lf 221207) (lf 102265520816186) (lf 221207) (lf 221207)) (node (lf 8486466157489704943750) (lf 8855337961075482624028) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925315) (lf 107761535320076) (lf 1925315) (lf 1925315))) (node (node (lf 9731907717) (lf 3359055) (lf 9731907717) (lf 9731907717)) (node (lf 352269) (lf 1080981571400237142) (lf 352269) (lf 352269)) (node (lf 130305886871749) (lf 7600977391653600460852) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 7969885233938512265236) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 103915996995733) (lf 8265006115321614434320) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762974726248130400632900) (lf 8043708267617806041160) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 127554758180906) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429642887) (lf 981891931620196380) (lf 14429642887) (lf 14429642887)) (node (lf 499741) (lf 963880277192015896) (lf 499741) (lf 499741)) (node (lf 1126020867820241098) (lf 93467615510536) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 14020102023849557459004) (lf 107764756545596) (lf 14020102023849557459004) (lf 14020102023849557459004)))) (node (node (node (lf 1597587) (lf 3326247) (lf 118761349382226) (lf 1597587)) (node (lf 2214797329) (lf 981890282822516800) (lf 2214797329) (lf 2214797329)) (node (lf 128107668906183) (lf 8855446047466539712540) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906709733) (lf 134149814779916) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 3318163) (lf 11476787339) (lf 11476787339)) (node (lf 16040452267) (lf 837748699420622864) (lf 16040452267) (lf 16040452267)) (node (lf 61028197556295) (lf 8265105214304626065460) (lf 61028197556295) (lf 61028197556295)) (node (lf 1080994218402152652) (lf 8560262109091584475156) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1812111379) (lf 927831143100301328) (lf 1812111379) (lf 1812111379)) (node (lf 1396180759362191382) (lf 1008885489422041104) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1108004270019068054) (lf 927853679062138956) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 66528305913909) (lf 107764085456946) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85232590957988797898440714) (lf 927837191689322542) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953559201) (lf 123151745450008) (lf 12953559201) (lf 12953559201)) (node (lf 53332555767885) (lf 115457848393736) (lf 53332555767885) (lf 53332555767885)) (node (lf 2023663) (lf 134153036005436) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 8560262143176444936274) (lf 10000375941)) (node (lf 160535408967684) (lf 109959216431171) (lf 160535408967684) (lf 160535408967684)) (node (lf 50033081278475) (lf 8265042160611307880494) (lf 50033081278475) (lf 50033081278475)) (node (lf 15638257863) (lf 93468420816916) (lf 15638257863) (lf 15638257863))) (node (node (lf 5167620109) (lf 3309929) (lf 5167620109) (lf 5167620109)) (node (lf 1974417) (lf 7526974222785304559632) (lf 1974417) (lf 1974417)) (node (lf 1728595) (lf 900822188109135930) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 7748515307749944885286) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 105564055535640) (lf 1220629) (lf 1220629)) (node (lf 103916399648939) (lf 1008901980485435416) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332287332377) (lf 113257751412814) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577880247) (lf 111063828348996) (lf 16577880247) (lf 16577880247))) (node (node (lf 51131384569869) (lf 864790095440904244) (lf 51131384569869) (lf 51131384569869)) (node (lf 46734412128261) (lf 783712102706954268) (lf 46734412128261) (lf 46734412128261)) (node (lf 123160135155868) (lf 8707529812508821061644) (lf 123160135155868) (lf 123160135155868)) (node (lf 141303352131776) (lf 7969903274725300846660) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 11208351879) (lf 11208351879)) (node (lf 1908873) (lf 1008919579315667022) (lf 1908873) (lf 1908873)) (node (lf 8634058124478159274122) (lf 8264961099116549947444) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789404873) (lf 7453331363877431509012) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1140973579) (lf 3375481) (lf 1140973579) (lf 1140973579)) (node (lf 133603213598867) (lf 7896017190651223769104) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995625029) (lf 918839885153534016) (lf 51132995625029) (lf 51132995625029)) (node (lf 1657395039200706664) (lf 118758665027626) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 810733704834072708) (lf 810737553593761820) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362575931) (lf 1080963973643681816) (lf 4362575931) (lf 4362575931)) (node (lf 51133398212635) (lf 6936606350433440595976) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007675) (lf 1900648) (lf 1007675) (lf 1007675))) (node (node (lf 103914654638221) (lf 107214598209590) (lf 103914654638221) (lf 103914654638221)) (node (lf 56630151028807) (lf 8264961085922410414108) (lf 56630151028807) (lf 56630151028807)) (node (lf 140752589652128) (lf 103363488743436) (lf 140752589652128) (lf 140752589652128)) (node (lf 3260685) (lf 9002983993249698086980) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 118760812511306) (lf 1138821)) (node (lf 1319067) (lf 1008913531397734458) (lf 1319067) (lf 1319067)) (node (lf 40136939708425) (lf 7896125283639350624284) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 8707745985290935238668) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1138699) (lf 3293523) (lf 1138699) (lf 1138699)) (node (lf 499725) (lf 1080983768276009050) (lf 499725) (lf 499725)) (node (lf 130305886871693) (lf 918833288083767348) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 8707773011286746021908) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035172900632860393480) (lf 3539327) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 103366241173652) (lf 8043681215233716191248) (lf 103366241173652) (lf 103366241173652)) (node (lf 12618104419557713788950) (lf 1008916274136907848) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577880275) (lf 8707854088174666743850) (lf 16577880275) (lf 16577880275))) (node (node (lf 48929945329673) (lf 1080953531236483100) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115557138589) (lf 109959216431128) (lf 106115557138589) (lf 106115557138589)) (node (lf 1126020317460381850) (lf 129751499767816) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14020102020550485573692) (lf 8560172059089269456956) (lf 14020102020550485573692) (lf 14020102020550485573692)))) (node (node (node (lf 1409359877) (lf 3408175) (lf 134154512400466) (lf 1409359877)) (node (lf 6509830161) (lf 1080969474624847936) (lf 6509830161) (lf 6509830161)) (node (lf 119310502109321) (lf 7379508373079091216430) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676933) (lf 8560262104693537964044) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 3473761) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 927820693310210064) (lf 96218744414351) (lf 96218744414351)) (node (lf 1504262753983479822) (lf 981883682867068980) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 130307833233612) (lf 9003001981259928535060) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 5570256915) (lf 981891930814890000) (lf 5570256915) (lf 5570256915)) (node (lf 135801968320663) (lf 837755296490422296) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 1080976068271833164) (lf 53332287348821) (lf 53332287348821)) (node (lf 134706416615604) (lf 134152364916786) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14698127515) (lf 107214061338670) (lf 14698127515) (lf 14698127515)) (node (lf 1597507) (lf 1080981565829988376) (lf 1597507) (lf 1597507)) (node (lf 53332555702301) (lf 129751499767816) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056881) (lf 8560262131081817030716) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1105927) (lf 3440955) (lf 9003002015344788996178) (lf 1105927)) (node (lf 1324087980348203014) (lf 963882483530252364) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 120410416455883) (lf 927837186387722286) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781927) (lf 6936777493816350752788) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093899) (lf 3408241) (lf 112710479093899) (lf 112710479093899)) (node (lf 32439284441139) (lf 8264843985735028801552) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361377491) (lf 102262635135034) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040943791) (lf 115459861659686) (lf 16040943791) (lf 16040943791))) (node (node (lf 46731190509587) (lf 112163272884248) (lf 46731190509587) (lf 46731190509587)) (node (lf 138001394393259) (lf 900818886352863256) (lf 138001394393259) (lf 138001394393259)) (node (lf 66526963769417) (lf 1008926169741606996) (lf 66526963769417) (lf 66526963769417)) (node (lf 1112522164304265398) (lf 120959433146436) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 85837127663781805736280076) (lf 981883685752750132) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926681115943859833552900) (lf 6862999529118679597084) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 91268860657676) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 118760409858116) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 13356032135) (lf 13356032135)) (node (lf 7181033515) (lf 117660831105108) (lf 7181033515) (lf 7181033515)) (node (lf 42336231399437) (lf 8855274923874838855732) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241481) (lf 8117414150532183326740) (lf 15638241481) (lf 15638241481))) (node (node (lf 3154239495) (lf 3506553) (lf 3154239495) (lf 3154239495)) (node (lf 8929061900174174208146) (lf 810727105817378832) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 46734814781461) (lf 1080969471202066496) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177961) (lf 134151828045866) (lf 16175177961) (lf 16175177961))) (node (node (lf 810733704834072708) (lf 878304192388087836) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094124061) (lf 102260219002904) (lf 4094124061) (lf 4094124061)) (node (lf 12765696388745191374922) (lf 76974940848136) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16846315707) (lf 120960372670546) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572181645) (lf 1008906383028650038) (lf 121506572181645) (lf 121506572181645)) (node (lf 118211393167559) (lf 837755298235498524) (lf 118211393167559) (lf 118211393167559)) (node (lf 942187) (lf 120955675049996) (lf 942187) (lf 942187)) (node (lf 3490065) (lf 9003056050843736145988) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 134153975529546) (lf 1138823)) (node (lf 1269903) (lf 900827140743299136) (lf 1269903) (lf 1269903)) (node (lf 57730333745221) (lf 918820093944234012) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258181) (lf 111060070252556) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885804043) (lf 3408215) (lf 2885804043) (lf 2885804043)) (node (lf 1351139265865924620) (lf 1080987068958376032) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 130306960629901) (lf 8265069185507607035956) (lf 130306960629901) (lf 130306960629901)) (node (lf 893035) (lf 127553281785876) (lf 893035) (lf 893035))) (node (node (lf 9731956877) (lf 734172510832263184) (lf 9731956877) (lf 9731956877)) (node (lf 1098981675319574676) (lf 918813496874467344) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 119311441748119) (lf 8855401035659521736776) (lf 119311441748119) (lf 119311441748119)) (node (lf 16309182643) (lf 107764085456946) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269787) (lf 819750800632234030) (lf 1269787) (lf 1269787)) (node (lf 103916332548252) (lf 981896874993221656) (lf 103916332548252) (lf 103916332548252)) (node (lf 6510321755) (lf 8707709954294892953608) (lf 6510321755) (lf 6510321755)) (node (lf 1007727) (lf 7969885255928744820796) (lf 1007727) (lf 1007727)))) (node (node (node (lf 106501) (lf 3162419) (lf 134154915053656) (lf 106501)) (node (lf 15100813469) (lf 918844286085726280) (lf 15100813469) (lf 15100813469)) (node (lf 972888033719779464) (lf 810743598491795502) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449944167) (lf 8707908114877520871436) (lf 7449944167) (lf 7449944167))) (node (node (lf 1140957195) (lf 3162467) (lf 1140957195) (lf 1140957195)) (node (lf 1581231) (lf 1008885487810838544) (lf 1581231) (lf 1581231)) (node (lf 113813078204559) (lf 8855337975369133785142) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211047) (lf 6936741474914936373286) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013707411) (lf 107212048367632) (lf 12013707411) (lf 12013707411)) (node (lf 135252212498582) (lf 927827290380009496) (lf 135252212498582) (lf 135252212498582)) (node (lf 53332287348809) (lf 8265123241897275113548) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443539636) (lf 107764756545596) (lf 16443539636) (lf 16443539636))) (node (node (lf 14698111115) (lf 981891932828155950) (lf 14698111115) (lf 14698111115)) (node (lf 680003) (lf 1080987063388209176) (lf 680003) (lf 680003)) (node (lf 6241820701) (lf 8707908112678497615880) (lf 6241820701) (lf 6241820701)) (node (lf 8658034785) (lf 8707854098070271393852) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 9003002018643323879512) (lf 2617368583)) (node (lf 11745419399) (lf 1080976073842098252) (lf 11745419399) (lf 11745419399)) (node (lf 120410282221707) (lf 1008901980485746734) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528037642343) (lf 107762072190996) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112710479093893) (lf 3506545) (lf 112710479093893) (lf 112710479093893)) (node (lf 11289920815357093109778) (lf 6715398548333900709904) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 981902380672499858) (lf 900825484228100160) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8855513644349823500462) (lf 9002956955159259398182) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46732801155093) (lf 117660831105048) (lf 46732801155093) (lf 46732801155093)) (node (lf 846779546229620890) (lf 963869282075574296) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 103971162662587912732344344) (lf 123153356161108) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13872528070710259515496) (lf 129755660517446) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 103914386186389) (lf 1080962877555081268) (lf 103914386186389) (lf 103914386186389)) (node (lf 125907840311429) (lf 7600869292068403839004) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585337444088905760) (lf 93467883945996) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 3293443) (lf 134153572876356) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13745036271621) (lf 3260743) (lf 13745036271621) (lf 13745036271621)) (node (lf 129205167055019) (lf 123158389325908) (lf 129205167055019) (lf 129205167055019)) (node (lf 59929625468997) (lf 8265006135112823734324) (lf 59929625468997) (lf 59929625468997)) (node (lf 8255283307) (lf 107762072190996) (lf 8255283307) (lf 8255283307))) (node (node (lf 11745239183) (lf 3375485) (lf 11745239183) (lf 11745239183)) (node (lf 3557187605) (lf 819734302656217104) (lf 3557187605) (lf 3557187605)) (node (lf 51133264076821) (lf 7600977402648716738632) (lf 51133264076821) (lf 51133264076821)) (node (lf 1990771) (lf 8117414162626811232298) (lf 1990771) (lf 1990771))) (node (node (lf 1677910023) (lf 918823944650850332) (lf 1677910023) (lf 1677910023)) (node (lf 35738221977629) (lf 927847081589604376) (lf 35738221977629) (lf 35738221977629)) (node (lf 138003542139091) (lf 81372987424776) (lf 138003542139091) (lf 138003542139091)) (node (lf 1130536563082215610) (lf 129756868477016) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 8117288054694580748428) (lf 107214598504502) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118210990497927) (lf 864776895999770652) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990885) (lf 7231970430594467725324) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 118760544075846) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 8707854105766852788298) (lf 1204363)) (node (lf 2214830105) (lf 105564055699520) (lf 2214830105) (lf 2214830105)) (node (lf 12101532535098123534344) (lf 1008892084881096732) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 893029) (lf 118756651761676) (lf 893029) (lf 893029))) (node (node (lf 9597722763) (lf 3359067) (lf 9597722763) (lf 9597722763)) (node (lf 1360147563759878158) (lf 702640708586242064) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1062970472097464460) (lf 981883680853753908) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584194637) (lf 8117513229723985657876) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715085) (lf 864780748316999696) (lf 10805715085) (lf 10805715085)) (node (lf 65424633258023) (lf 1080943082922999824) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 981894677983346760) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852679253) (lf 103366038880306) (lf 7852679253) (lf 7852679253))) (node (node (lf 6107144219) (lf 878307492130979886) (lf 6107144219) (lf 6107144219)) (node (lf 175930450911292) (lf 113255335444504) (lf 175930450911292) (lf 175930450911292)) (node (lf 51133398294557) (lf 7969876220142187741192) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105591) (lf 118759872987196) (lf 2105591) (lf 2105591)))) (node (node (node (lf 565253) (lf 3375413) (lf 129757942218856) (lf 565253)) (node (lf 1008911880453062800) (lf 981894683016511560) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1044953874296242312) (lf 7600923345159537033262) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7986798631) (lf 91269397528596) (lf 7986798631) (lf 7986798631))) (node (node (lf 1946296333) (lf 3309923) (lf 1946296333) (lf 1946296333)) (node (lf 16174817455) (lf 6641530507245635469328) (lf 16174817455) (lf 16174817455)) (node (lf 113813011087502) (lf 864793388674187322) (lf 113813011087502) (lf 113813011087502)) (node (lf 7449960495) (lf 7231970444888118886438) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013756563) (lf 95662008287256) (lf 12013756563) (lf 12013756563)) (node (lf 67623924949019) (lf 85769960259608) (lf 67623924949019) (lf 67623924949019)) (node (lf 48934106505241) (lf 1080976068808933452) (lf 48934106505241) (lf 48934106505241)) (node (lf 8121147479) (lf 120958896275516) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129505521677) (lf 1080971124630487086) (lf 51129505521677) (lf 51129505521677)) (node (lf 1728707) (lf 6715398554930970476572) (lf 1728707) (lf 1728707)) (node (lf 121510733389981) (lf 7231790286609372577804) (lf 121510733389981) (lf 121510733389981)) (node (lf 8657838145) (lf 108864805060676) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9597689991) (lf 3473729) (lf 9003056064037875679324) (lf 9597689991)) (node (lf 15503515783) (lf 963883583041880142) (lf 15503515783) (lf 15503515783)) (node (lf 8634058124478226456770) (lf 963865985822670894) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13282160193960349040712) (lf 120956211920916) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 918820095555379338) (lf 3277173) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 102816485367955) (lf 7379508356586416799760) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133264076883) (lf 918839882737614912) (lf 51133264076883) (lf 51133264076883)) (node (lf 13577380161132323242088) (lf 97867943788586) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 83418980840614172431630340) (lf 10939727896) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1126002723126591642) (lf 98964099989528) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564376776) (lf 1080981566367072342) (lf 14564376776) (lf 14564376776)) (node (lf 2056315) (lf 129755928952906) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730843) (lf 878307492667850806) (lf 121508719730843) (lf 121508719730843)) (node (lf 1026930679425286276) (lf 8264952078723155656732) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345441441) (lf 9002776796880513089548) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227913) (lf 8707809066472044118084) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205143287027277830) (lf 3195211) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1053937981793255562) (lf 13087211604) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12249124504285601153036) (lf 900818887158333492) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040960235) (lf 8560172037099036901396) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745222791) (lf 3473789) (lf 11745222791) (lf 11745222791)) (node (lf 7852236853) (lf 837748701165731856) (lf 7852236853) (lf 7852236853)) (node (lf 64327672045637) (lf 8265060189303468556360) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896947) (lf 108863060230186) (lf 7986896947) (lf 7986896947))) (node (node (lf 5838921751) (lf 89620667334684) (lf 5838921751) (lf 5838921751)) (node (lf 4362575901) (lf 105561169854488) (lf 4362575901) (lf 4362575901)) (node (lf 138003542139035) (lf 7969660047360073564168) (lf 138003542139035) (lf 138003542139035)) (node (lf 7852630077) (lf 129757942218856) (lf 7852630077) (lf 7852630077))) (node (node (lf 8117414157133615890572) (lf 918836589504331834) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486466157489772093634) (lf 7600959364060951412764) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990887) (lf 8560136003903971360780) (lf 1990887) (lf 1990887)) (node (lf 3490073) (lf 134153707094086) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p37474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xef422f44d5877e1352130c24104c10a061218280a10b029c84242e9848a0ba2176c24505d913761df84dc89af0efc26b440587761012178c24505e10bae12282ea85df0914177428384860a0a203c3bb080d100e1dd840287ff0eec1ff440187761002231c3bd08c511961de846489b70efc26d51a38d92422a83cc3bd20f146561dd9194a2c7090c8b141ff848a07fa8d0c1f102d5467e0c9919d915a1ff647687fc901f203c106519b8b3a329244dc8b3113521164768844a333019c10d4e43835a07d2470c72b079a21b44704e3d9c7a390a8cbc2a5014e09fa850c62f214146560378651080d464e07f80fb00510f361d883cc9d8f1efc2ea4e419c82138c27e84f91cf1390672084f109da39ea720ce9d0a0a3f6226cc3bf09b138f671e8e410a0a3b1a71ec4f109da38f28c8c37b0b5645ca8c7c22306ca06740e6518d89e23f6a7eec50509e23f728c5c7b7230a132444f88a1120e23ec45488972292080c28751898f6e15142d5917d230f089445a81cd1017219440541cb839a0a540e55173846245ca8c2c1a50ed6460e264857087bf01141ef51818a9a15142998bac8d8b1b1c362860ea2ff22b4475c8ed11d545f611285ab0ba945ee151827ca2f320dc43351779d063f9c2728fe099873abc7f584ef209d136638b84d897e3330c5fd836317e13b263a483f50a51390e7218ed709de3b228bace711f5613bc7c944d9828613628b9c7bf0baa43d41d15171808e42f21f0c04907c145be09c84daa2db0bc40148275036a0d728b5c64f0c961ea2661c36f06f6330a8b4c3bf02721362855c3bf09b1231e46387e1914e1f82416d0ab1059459e07582a0a2cb06b40fd51638d1e02bc14051618f5a1c943c4515f8da61b3c307515d8f8217a28adcb09017e2ff268ac5551a2938d62a0853b0a7e348a70dcb3f017e2aea70ccded031e36ea702ce051c3238342368e349c33381470c846b1c1d38662388e059c36386423b8e049dcf3614723818f1dcd45663d78788a2af11cc2378fe890db229c43647f9914e1fe28aac6f30dda1ea28a9c62d0e5d43a61d8847903864344874886f0ff7215c3fd51518b82179a8a7c5fd0bfe1dda8a6c5f50bee1dda8a5c7a507de12f28a4c5450ba9451e07c84c0a28b1f1411e83aca2871f142f351418d7603ac14f513f91f223ec46750f38f6243ca89ec37d074544ee35d869d0dc544e63d983a0a26f1eec2eb51338f8a44ca89ac18f09fa057a41bc8f3106d44ce11e85e8a26303e4091512fa25e3f543109042a25f186c30e8fd6a25b050c26e512b8fba21a2894c033005a381a893c033079544961dd80690206101a891cfcf08ee40c2890cfcf08f6387a88fc0a508c144760d781ab08c1446e35880290352086a88cc859222f241c41651158bae072c889c8ab100b23ec40251118dca443e855888681c71a1c36b40df81be003c071510d814a118a882d10d1faa44147e2510da21a11bc2368e24a21b405423d8e16a217366c6d7846d1b4944261048110a20f067c2b9510588ea11b470350af820642ba881c0a508c944066cd8daf08f635ba87fd0ff1faa11e471250ff88ee11f470350fd9c4240ec23d8fd0a1f71a0c35550f9846243cc87bc5d721eb2184458c8b3116143ce11883a4a1e3011c8588028a1df1dac0d28342a1db1dcc36287a8a1d71dd43d441ff8e2e050c17641fd83fa083c0ff50e985f614140948160a1cf186412350e58c8201741f650e380f623d640c87dd91ea1f72870c13721bf011c0f68166a1bb1f2c43350db8082047406e50d981b2435e0ea81e1043543561a6821a8237079c08d80d8a1a71d340c48334a1a3188401e8505079d433e30585f707c3124c1f050cd89e204ac0b050cb8e9a062429350c9844a08342ea880d120e22a2863c81b0fef232c3fb50c580920f72861c75b21831ffc45988eea17f05e43a083270eb605c6420890711cd05ae0b8801102d542f605180d8a1730ef485c50bba162059a85cc68f015e118a85bc3b9085a0f7a85ac77306b142ce0b3801f2162047c06c50b1826a04cc10d50a58a421d3a410c63d215219848528820a15f1b54260507f8daa13121edc3b907b5209e122830b20fd1f6e3ed882690f3229c43c50ad8f361b9448290ab920e233243ec8f310f921c61dc83e08f971f2c43850a9800218f412850a790e2429647988c2a13b0ee484e488d803e05ba3eac7d51119428e31d83eaa14312441f048c58cc21f3e3e788c490771f5441d48738f9e21ca84fc3b907bd208e47a8822a13b18c41f0509b826e05ba84cc8f31041425e31e8660a12b0454849c8af0fdb23543f646b18306061c01446ad8d6217d43565091830a0604014508f81d6044a846c6a1018611fa845c44f098142261048767068a1e2c843c84b120e23da041c083010e00a239bc0bf02191cc639b85f70e61421612082af04f5420e2a385450a5e2ec21b4c369197d420684084df09e63d2a840cf4d09ce3db283fc1370e1a0bb283ec211042a07ea7aed07d1e9e11bc7ae507d88e611e47a3507b973a34f429d8d34a0f306ac0d78464a0ef084c10b81faa0eb13fc2738f72a0e7378c17c8e02a0e329442648a4ea0df1e74836c1ad06b53c5678a906b85fe0bd478e4f159e2a0be47a2506980ce01ac10d506580924192833c04702dd358e018803b006e358a832c48907c1) (ReplayFast.packedGroup 6 0xf0c7e24b5f8c62427a373c6e7058e2d7a8e0c7b324a12d7e57786e724620d848e087c1046e2d7c63d822d0bce16442e085bd191e32bc3d987650d4249461d1878b249b237c42d524b845a030c91051c195de4704659487b90f622ba8e5c26d068947065af8c7b045e0d848f64b5f858a1b9e9268c7b0dce2d7c57746e78dce323c65a83610f5e1a6c9268c7b045a4702373d2310dce170411b91cb15de450c63d8b5f857230dc65a836111da236443191e104522d7a8e5ccb524620d848e5822d249631ea8e5ccb50f5e48c437385c106c21a749268c7b072247840d6885b10be237c46986e323961e5c657919b0f1549369268cb4a49f01e408951f1835e47c2905c08b22611b9e6598cb506c2493c64785ad0dce31ec8d5c23121ed1b9e34d85ad0f7648c41b0838b18e21d9c90591ab0f16080457788f710961b9c1a2524f996632d49188361249e0b0c63d823124a216442cb8caf035e47848e291caa4a331ec118836121ed470e8e186e2a49f32d4659836115de08bc92691ed18f54936918836124970e2c63891bd24930adc61b519d8bb246740ca51ab8f7646ac89b5247888212ba91ec0bf2479491602483daa48708249105241903e21ba91fd0930bb148f6075826d0222450491dd1170fd148e63b584430ae548de1d087ff032948d68488336a46703c4258523197c60e6416182b7058a2bbc61b8cb5245f088405f922d81d61aec3d7922b8d3a449a8ecc5b123b148a63ba858e833306640e651d9844a02fc89b91d9115e08243f68110a44f17342c651d38d72474a912c0ed09621054372522381d648861d191dd0221487e8e286e2a43b2014407521b8f1648664058902a42f0a4c6eb5215834a1dac1a252139bb60a4c7865211834a15ca907c2e3066148362278caea4171ec42d686a1241346ac2eb5109a212073a903c62f07b148168ee83a2a40705ec0ca5151846e4542900c5910b7632bc652819f0eca15c40e684f10f1147fe10f8b5ea3fb06bc2c651fb8d7212ba8fcc651080947de10b8122a3eb067c2d291f38eca15ca8e0c3a310b6217c46f88d30dc61e5c8e0878aa3e3113c2c651ef8476179a8ecc22523b147b687f90f6a3971ebc1c8869d0eea1b8c2c686b9239547ae22790aea3c71ebc8f19136a37b1d9c47686bb04da233488b884b237a0a7a844c7670f16422447b9117053d47a622791e783721dd42c651e582aa07323c9c7a70a511b9e13691e48dc31b9c3c986e0a3cb0af461b51e3915622bc46f88d323bd47863de83a2a3bf1e2c3cb86e2a3bb1fbc43051db8f7e0e8a8ecd13723af444c0e751d5916220ca87bc7bf21ee0e8a8e9c0ed095d474607c91a2a39f234c37251cd833a073a8e5c44f1935472605280e0a38f0b2465a51c590c623628e1d1b70bb11ffe3ff8860a38316cc65251bf83e6179a8dec2090689460e0cf8765230546ee35c86e4a373175c8dbc8b111ad1fc63f88112a36b16dc65251b38d860a8208ac115100f1fb4403486b8faa21aa8d8c7650ae146be89f878aa35b17548d5c78b2353237c455518ba26e424c089517b81aa07da8bbc86d102145b645d88a8a2af101c21c5149814e02bc260513b80be018410d47d78fae204284ad095226d44d610688bea24f044437187f18fe2236288ac6c90985238631088e0a1ff16a465250fd8d921bd2874c3ef0a5143660768112a1671ec42d885d4a147050c38b82eea11f003400c816e921f1e2430d878a921b09148b6490b808e42ca484c04721b1241e39f918a920b089488a48fb9c8245da47cc02f226923ce3db914891db1ebc89d48e5a1fe43f239bc2210e6d235623a9156916709048bd43b18762449a453c03d21d122961d990a28237010408d444d876a1132432c22d211d0fb61d983ec88930ed422443cb87620f2a1e4c3b107910f3e1d883ce89970edc26543eb87660faa400c8651001218e432886290ab219442a484990ca212241ac86510691fc643287f0841b22cc106480991662022442c8b311092226459888890af22cc45247ef91661fba3ffc8b30ffd002e42b800a903f215c40f47e390ae1f8a41ec85710791f5e45387d6911f229c44748d391aa234a43dc8d510f520c646a883090572354415489391da224a44cc8ed1131237e47d88f8914323ec450484d91f62132414c8fb105122ee48388ba8fb3241c3ec489f920e227a44ac9071129221e48388869097241c4254841920e2102465c8cb11bd069e47281a69103239444047e591ca1f9240ac8f310291f2647987c8911723cc445479b921e1e6a460c9090f3522fe486879a917b242c3cd48bb920a1e6a2f8c8bd0be122e645d85f0916f22e42f84815916e17c2409c8c10be1204645f85f0841b204c106480d90220832400c81504191f66406820c834f20040d3400b8fb2002a3ebc7d700151f4e3e9800a8fa31f4400547cd8f9a002a3e4c7c90015469e2518464a34b012c438444b876a112a266c3b70999465e1219196a1430ee48504ec784623b1a1efc3b907bd0f861dc83e0a2df0efc8b75137845e44da88ec3bd2239447e1de911ea25b1c5c8965103877a440a868c3b121a144361de910ca1cb0ecc87250cf8092433a862c3b9218942de31590b684f7090c13d427f848609fa13ec24304f941961de906487bb0ee41ee43d987720f62233c3bd08cd11861de846088bf)) (q (ReplayFast.packedGroup 6 0x4d0e3b388baa6831ef4910c22d24414cfe431879aa67b134c29547118e2a1c4299dc7670f154ce672c83031ed54cde3e091eea66b1e7c294533384764572956c213098110ee32a92ad087549d60789274a56f165c3b287b1044a496c1c292b6a663035411981fa91eb01f447a8246a65f06e43ba858aa5731ec495c532d81e603d4014419ba3ba0e9205cc0b90336073a995c19d0ece0d0a8a1c23d22854ca63d885970bad4c9e2ca932588864042991c23b0bd14a5e1179296a64308bc2ec5259870e09b492c531f8b62073a98ec17b0e7e143a98dc2cd062f1c6c18b53138c4a0f3290dc37324354c1e848802905b60cd28ebc6b90dc543c6051824321e138d68eb85d4864f05e43a083269a771a743508d3a9a933dfc3a98f809a2b15042a68d48975b34545dc8b8b0a7a2eb268ace351a2a35722a1d3071756150c5c74537a626154429b53198d3a1e3a98bc1890a554c563b29208a6274c4c68c8553170d4c4e29c853b171d14de2a7853717614c4639f8758a33b05e48ce530f835207d27e4ce0511aa3f2423d901ea61b154c83d413d828204f410d530b83f645940d58280a61315442a38d12a60f153c2a28b84a60b010c0b4519d8f6e08ac2a9919ca2b31d942ce9158a60706b410d53018b7a179a652c1010d92329297fc1ad06b9020e00c801b003a005c11980d5010603d409152fd835e11542c652fb80f24a1a97cc5a90a8e45ca97bc7bb0d3a1d942cb878aa5eb095415a51db846221648ed52f38daa040c261521586c609b490a52f1819e114c24d52ef83c642c2976c04b02d94bae1a292e707454ba6118826d06c61dac0d291db068a4b9e426885aa5cb028c971c68504fd4b8611891daa5bf212c1a252dd8e1a1cca94ac76b252949fe45d927ea21308843f7880922114b6e076822125b3496c96bd09302214a463dd822f25214a069408110a5ab010406c4115822a0722963d2c703660ba2969c07903294b1e0ff92c705d54b463468280a59f054c10f81cca59b1d943c552cba59630a42dc8d3ca59716c42d68c16a5931e8c3a3874d22d2162a963c7150b154b16021808ca587060419852bb8b5208ac95d52c1831214a295fc8df105d4af62d491e2a577151c95cc5d5256f46a43c4508984da4222904c7b124114ad61df83bd0b114a561369141252a0d12959c457036e1632955c44f25554ac6394815b1d5d4abe3d782210d3a02fc89352ad80e6044a955c79d0f424aa62c6821709814a9e90c81cea54b20244295295909a20ba90dc19d0ece486c0e751e38d3a478a924c04701b1480610b858c83331f3c45b414d829a0662434c7cf10d147fe0bd921ca3db08dc92a508d8092428265ac043227600a2647cfb31cda14147c54c7ba3521752638c0f104d649c261bc04507b52f8e3fe885d07492bbe32684048dcf2bbc5f18c7101aa323c61b8c7b0dce0df48464cb3808605b2638caef18e20b1c65a4c71a3da32cc61b8c7b06fa2f8c37386d90d3a3e9463886aca3db30dc63d823123d9471e88b829ca36b06bc2de81faa1ff17d43028732986f0b0c5774be397c630dc6478aef0dce0e1c846c6a11f4a32be16386ac986f30dc5f186e7070e46d261bcbe323fe16445f18aef211a496c65985bb195e1d941c391c718f60af41648c3721fe32d28e3d25f0f66218442d88571012237c90050ff8d3a1ebc87bd1af11d9423657788af116a234c431925f18f60af461b88ed238d32961f984c2993709ac1ae4aefa52a2bbc3738ca518f608b43d9837d21fe02cc9119221186e03b464d90af21ee32cc11b908d0bce1f0465a869d1f4a483624786aca11b329463d8aef045a0df43d990ff016648840768c9b244630dc85790f7196611041d18861110a4a542c885c1211a323a87bd0f70b5a165c9068c8ea1ff329463d837d15de08b494a86e723da37e465980c318e2323a652d295046a4a9487f8cb30f8a44cc2f385c103de16f46478ca50e621a849248e99208614142788fd5205a012486783db0ab21352952d295046a2bbc87f8cb30f8a179c2e08c8f01861a847129249858a1ab287fd2a515de43fc92452a3841e0eb294acaef17c602fc3739295070e31ec6fc80df25464a961628cb4a5471b9c57780bf070e37e494a8c7b23b21a746598fa50f8a08f4950c4970bcd4a7e849925ca33708dc2e0925498e308dc37385c103f645940d78c71195e0d9c8cd8fa0a53b0e8c94dc1cf25332024430529781da044294acaef0442497c43088090fde0dfc92e8111221230dc07685b90b4a326c64791eb195d46d68da8fa0a52749041e652918d7203b4893528f8d364982946c65500e610e288dc8951152176241dc8b10bad1f4e068911a82eb05dc0ba82d510761f4a92bc19d24ad4a2e41686e2a51306a40d58028a4af0dcc92b528782f20652942c1af03f54a0e2b884e30f094a063f6880ca4ff233437150ff8f7608bc93690ff226d49b635d80eb115222bc88b87ed11a645049368110a4fb1ecc1be924aa4f71ecc1b39220a4f31d143d45277888649d636184aea4e71dbc1ad87118e221ea2938c6c3053d49be11a9164a4db0a3437151ed86fa47b2935c66124d31f3c40c526790c2499645885d8a4c71dcc1ae526181d61aec893525f86fe44e292ec0eb0221496e2d887b10bad49660ce92578ece0d1292ac7c10bcd494e342827ca463) (q (ReplayFast.packedGroup 6 0x28c13f53c589ce11ac9e248f58062014c47a541fa8d6507c5ad546b8a72154c5ab536b8c5e01249b554698092427a84ac22f2129519e0c987ff07415196098870527cd518e16386a8a8c3007c0078168a8bf16c46a7480b90161e6aa2ec6fb0e55516e31692dca8b3106c1d85457984602fc59054558d0a0a02a29c2310f7e0e9487a8ec6a8a310341e6523f81da08bc91f81128fbf0f8c21c41bf837e042c3ef80c8918b231446e544f8aca354aa26c13705dd512e34286a8a89346dc37154478e1a04dc18582eea88b1d54a21c8eb11791f7e3ef807aa883017432083eaa6fb0124317937c88931f444408448a87f45fc3ad4d158aa6345202cc0590f9150f60bd822b0a7650ee3d8919f0ba94ec62f993b0a8731244a1bc62f234950d623783cea86717fc1765431815e1a3c233542f802e0362a16c347072150ae09b816ca8530cd419b82dd04ba183a3f2c0f124e11f7e3f287dea39f1ef435c822d239e0e92a13c7bb226e46dc37254258f7a0e7aa11c37d2821473e8e7885ea84304e426e541f8a82329aa0ec13909ad44b61df912ca8370c0c12354198d06117a94ec0650801490e2dc80c104421ebc1bf92432539505e39f817b0f720e9442e87fd113223ac0ca8511082a1d6aa0ac5971839504e3ba81b906b92dae1bf837316d550463d992518eca49428fcc06f23f1503e2d4872311e645fc3ac540d879221a6434865ea3ef04f48554b25841e47da591cb2316494e0630a9380a78701741284473812a11cc9e1540b909a0d0a6c4c2871b1117be2f784cc8e031c0438283428fef191c20147e782c21fdc3f3540985de18141405407868e458aa02c7a70de94f162b28d2aa7131a143574db785464b8a6b5c68308c50f5e5c985531a590f56347846480570124022804b0c6218bc1eb83d50c5600ac6b58db709e2389a6dbcd6b09e236da82ac5dd0b9902461db812f01221f22811c5c3035e17326b8c5c30b9a35b60d7858e82bf0a8c13f402b82be00ac6b5cdc105263a6247cc2f91ca1112604a8679089100ae2fa86110be600ac007800d1c7223e437d812b076e0c0c7168d752046132c266850b0ac610142328d6b1ada18ec33c85650be235c43fb90cd037a172a811c303278a2242716c2931b5d23e637d812b0c2238b41818247102e207444587f90996133447c90cd0a16158c0de81c30abe172c1499054a01718ec20a805507d538b637d812b0606091c40b881d11161fe426584cd11f243342858563037a16942e5855f1c5938e66db8e269c5f18ec20a86609b6f0a4c8214d7390461f32224c4750891057e2f9802b001a3a5c0af90411ae641641498e2e9ae717d430885f300564e246db8e37060638e437d812b0056003c00684cb099a142c2b1840508ca402c8118055012a35ca9c4c2931c4538e69c488909ae71bec09583b700162244265850b0abd057ea0284050a1635cc1498db702be418a6b9ce391ae6057e0c7812b0df6132c44887fb0606057aa02d4051c2a0a4c8055405a80e104ca025407970a063ca02cdb7052635caa01c0ad015e0d7298bc74d262d50061ff840700ca10fa6b4c037006235a29ffc30b25b94ff631293fb807e091a9fcc7b907424fa43ac48378c461bf412382d5106e205a9fbd25f27eb1f6442c53f384464a72863d0c702c14fc69c988bea7df063c03e53ed8c5a123c9f5c6830d5d4fa643188f0a7cf0b5c41e8812a7cb1ee43ac88f110c60e9204bc7b90749015e04b805700154f8e02393e1827205a29efc5f527bb181439653db8aca133293dc22d24f54f663ed886e997f0dcc65f53d78f921fca9eac011003e03729e9c041011a4f4600b80dca71701049c553cf8022007c06d53cd8022007c07053a18bee4e829e5c24904d14f26029807ca78f1954124807304d14e36247938ca78b207c87353c38aca112a9e0c41527394efe92090e6a77b230c32f53bb8c76197a9dcc70b21554ede123924107954ed60f680e0a76700cc1e6912b00f54ec62fe86aea71f09f49c7827aa75f1f849ce53ad82621f229d3c5f3274d4eae09b82f0a75343040c95347a68e20b48b353a78bfa1a9a9d2c68322194e8e316872d27431814357539f8c5a1cb29cec05500f94e6e006801902d94a4e9498246a7330bac17485ff00320982986c0a3050549a634780af050506660cc8660a0f749a432f4d33a0f634cc9868b94a72f19f42245265802221c283dc50b20f614e42a08b98908f499442343ed87da17b426548778faa21da935c61924d6439a9cac62305f2091a593c26508792c8e2a0855316452c965928abb0a762c9a9c9c0f104194e46328806f04c14e3e2fe801704c14e363419102a717023400b80daa713207c12353878a264e160328404a707027433e844aa7031d4c27e872aa6ff18c41f0537d892a21c29bdc70b0e594de621693778c560f629bac1430e2e0bc29b9c43126e301141ee536f8c5610b4862536d809221c285bc04b216d4dae24a83dca0cf07bc8334bcf97a20d9c5e75369814609ea9b3c62f09220f629b2c4150c764d8e02a83eca6c318c41ef535f8076057c863d0c7048d4d762899168a6b7191c20253598e0a04c4265535780864d5609c816ca6a7165c5ac53518c624d3e21783dea69710c49a5534d8dfa1caa9a5c62b07bd4d26385916ea68f1aec371531d8a824c729a2c3792271) (ReplayFast.packedGroup 6 0x4ac86355478f5a1c8caa344838786120aac8c1af0b7e1632ac7c84b24b14ea69d48758ab1b0d1c13e558b87021eb439295898d4216e40e892190f1d561e3f78852ab0b1edc2ec5583803e006408255818ab24572abfc2d921a53bee783841b1df555f60c4833882ff05fc287557baafa55ec5f0557d82a60554651557b82ae30828c3d1870bad55e63c387950eb155de1c482f1062955d641293c2aae71ec42d485d4aae355c4692854b1ab155c62aa854d1a2155be2d8837f22e555b62ac92c09d4f060c26d4e879cf63a1c2068ea6aad73bfc2068efa88ff110c23f5569842a0ce2ab3c179297d559603d95638fba1f32ab0c225239b0dbc8e6555f8b1a161c0d990aaaab71edcaad555d8e7e1442aadc22b108d55663dd85d8aaaf05e40c955558f761742aa9d1950871211e1938553108d554631d926aaa9f00fc1e748c780aa231c9dd5537aa6e36baaa6c31505be0e52aa5d0b1031555263a0875aaa8f16cc3c75545827e086aaa1c0f901420294a4f9509097d1dfe3c1877f1ef955060dc81b109b554fe26d8526a18306548608758aa7b230c84c93c2aa77062419b553980320232802cfe5081a40123aec5490e461d72a9bcfd5081e3ff2a9ac22f0a9e1764849810ea78719049e15533842214a2a98c2110bd154be7a48d8b081e3d52a96c4131ff5541e09f9506aa57228442d5529833e4a9c966419182a6064298fd50b0b19074e1a3831483a3074410081d29017202c98f5527840e07326b0c58f0b8d357e6b08bbb0a76357aa92c3470729548e3dc9236aa4314f42a48ba4aa3f3dfc6c7841b1ea148de1149236aa3b124c1ed550181425402a8dc1f309315466022808caa2f1a7469755158992446aa86d50d177635642a38d6099eb2dfc67a854719e1544e0dc835ea1871d0486192faa9db014ca7655118452543e1d093e90eb55436a868bb70a8a2ea2a86c5530a9a3552a85c1b9035e0e5aa84c06d0a361012a83c34905dd150e984854285f708ac2a9874102f21edc2ec88ad0ffa211447594bf03260bec3ac55058f5a1c943ac55038f6e08ac2a985d8a85f0034a17550183b6036243cc46d07612096412887921c953fe2a09202a9fb02840ed80e0a9c7003ca7154fb8a82439243dc87b0bb153e61a68280a33f467c2ec54f787ca14423b4c769089553d609b82eca9e707cc06f50f5a1ea4b82463c8c700f553c600f80d8a87f50fc2ec54ef84aa0cdaa76c03329d945de8bb90d0885710ac03287f6a9db01eca75d12b076153a6246910ca887510c3ad46dd8dba1d6c47588d0a9cf234c36e42b185621b5aa72c0a301b94f5e9eb8160a9c7005c04654e186ba4bfc0da80e0a9bf010406e54dd846607d2a6dc065080521a643483caa90b04a4a4254d9815609faa32c3b728c953163a294c4a527185c94954178a7a505a41bc2f9106d503e3d6940ea62b165c98a53478d764d1a98cc7af26314c7e112931ea5771ec495d52fb844e4bea8dec371237946fe11b91bea44708b491152b18b6e4ac2483c539120d532627c94c8a963190ca584d5da3023572a43c599290d535e08e92d4a23714e488d54358c5a1aa201cc03928694f6e27593daa613154c984527781e249da91cc1a524715356116925ca3b30e1c8ec51838b3e460aa52c62529a906160c294a49ad300fc6b4533d8e8a4cf2995c37326554c0611b9300a5fb16fc97e525f8446497a8dac2372369496e112925aa3e316fc8f8511581f24452a6ac03f07953b2e31d863d1d95534ea69836706fe25b2a69c9f906e625c2a68c2450486533e1c88399299b06b41af54598c2e5162a65c04909124722a64c62108320f32a63c57508c95316306860b0d6200a41fb8528a987114c07e84bea7f7185c9fd52c18e9a4b02a60c6430c8a1ea29b9c62b26e5431631590c4a81f1514a0754bf8e820c92a5ec5bd23d952ee0d7858aa97308dc2f154b58eda52d2a5bc06d080152d60d784cf0b7e162aa59c68708cd52c633f86270c1d52be3248402a95b1e9c0c38529295701a410d54a584b60cda259c0f10d8612caa51c23301ea086a6cccd992946529420a8fd2a947528c6cd4d99a956528c6cc54aba94a3efa716ce2d1add52a609490c6a94f529c17b83031e5d529e47c8e9aa94b106c2078ffaa94736b42068da2a9431c44177549f81f2086a4abc229032525564aa89570c1d3e76111822d04522a7a7c2cf8508ee11b47ce4f859f1a11c47c25083a106527c63a815316f1527e0ad81551699420e5988bd102ae2fda6aed0831772420c29a8d5c860b0b3c18252258d7203b4430885f0fde222446992250225527674a83032079526e366860ea93316ec22792ab0bce083c109858d0f4a130287cc7bf21f1525e34e87af0dc5525607686b90961179611e87c50bc9524e386872ca92302b42be8464a91f028c140548d846a0eb2a13c6b9284d521e0cf9486a91708940e65489845e4ca2a43c225039d499626b85f724c9521637e82d4a2371edc115911b26394f6e09593daa18f00ec863548383da45c2a0ad415183d5206316944a912b2254473547f8c5a454c30286a8a8fb028c151827a8bdf0d1c1cb44738aca17bc239507ba0f6091aa3dc1ed2491506e01d941aa8f3102484f547789e21caaa3ac1ed02d551ce00c82eca52700fc20b9292a8e304dca37c04702d951b601f9292a8d7)))) (q (q (ReplayFast.packedGroup 6 0x505a9cbd1c52ca9027604e9396ad33139427b904e9d3f13f427a84e31d3d5a5e6fd82871de91f5e02e87d6ad2b395c73184ed1cb55a4e18c967106215a4630c861f0c4a3fb26cecd9d0a0a36ce2778f729b3b3d4c2788f4a9b03017404e87d69afb36746bc8d7d09da36026cecd9d0a0a13bc6d94d9d9b4213c46ce568386ca5a0ab2bc6cd2206587a77dcf491b16106c7b34e19acae340a6c3cefb1b0d36566ca8fa308363e1a6b7ce191add35961448d649e270a1c7894d899b1235d2b47c05321c5484e1449212ad1b014c30f90e38062438c12340e3896a038a829c2851f613f7e8298fe51fe2138c7ef5053ad1a138427c9052ad1b41742769048ac270914b0948e1807a141447056318e2e58c2b45c03b1af1516630f8246a77f365c7dd8f9100664efca2c4d8585123612b44c2891dc5594667c8b810a9a340a5c2c53f17092fe6b288bf8ad0f09b445491170fc95a162cc8d2aad0706749f9566d85263dfa69ed6831a79470e3dd91c2abef4854136885110621f92a90c2292ce533d667a95f72cd92fe6a908bf8ad072e642a68d2c9bff0a4c6ff567facfe5a061498df8acff38947d2828b1e1159f6264902cacf704f426b56798026008407051c38d3e470ab3bc26d0fc959d632d86e49a3308ec0914b85970a2e1c68985351a3153b674f84ed1cf94c260cf859929152ee631294ec8a87150c9848b8b174e15245dc56738f7a0e92b36d66d16f546de8db86e0a4cf499c8795671826e05a2b37c24104d159b62a28b78acd71eec8e156699aba33c4afb8b78accf08c487ac7bf21ea1762b32c4970245598e3de86de9a9b353429d8baaacc318f4935565f8f7a1b7c8e291e0acbb09b477051819a2a46045d2cba5174d596e06680d3212150a6ae59428acb3084410c8122acaf154c5c056558f7a1b8ab29c3bb077210dab28d5210452088c59d564f8eca067c2d28570ac9b1e940d8954506bd2cfe1148223167d592e0d99226ac9311bc7ad56478b5a175a95ccd6d0b8521562c891649087210ca5f48498e820b3c3cd884910aa3f2ea5f8fc9840e0d0a702c7230a8a16a495c48d59c0a3f2446a847d08f23f2ab22d3e92a09590e8519316a817017412951e58b6e4792421d40b1085590634d933aabe757cc92b563f9d92183ab1ec3ef0a5523261fb852a8ff71fec4645219870a4862b1dc7250f5a08b49a29639a7d24c42561c229043e2b0ab1bcf670ea63daab1ac2310bb158ce46f8784ac2755140145199ac264664130410f900e043aa1fc7b70e7e14e4a1f56318286136aaffc2d92bfe0d6aa99d5330bd158be020808c80e30fec038562d846e17a2984c543261215542a68d0e98bf14ec62f4c5d8aa6150462e562b84220cda180cf6b1cb20c0479c5629881a4eea63dc5b118f5551609d954490f715847b1441f90f6107a6afc6030c121b5a6adcd5f1ab658a45db4d5b8aa615046ad56298a722ebab13c513087158963248406ac470fbc2ae56218e1a0bb2b0fc0f9097d543e3dc950eac3b03d403855118f725442b09c06b2c25586e6d48ff7082a40caa90c231044a08ac5984d0d830a4c1a640cc830b2e32025c3c54d0a8234325c2cb85170e14cc5c7453faa4214fc2aa854b1a995486a908bab0a622ec2b0ccda91f9e103c7fb56179b523f3c20d90328c8718ac32156158c920ffaad1c01b002e003412d909100e12eb6ad18b988a6f14dc5d655b5ab7656d25fccb7b043e2fe29e2d00f1f9e409c9e29030ac271e943d0916aac23028404f821aac1f012406c560dabda569c86a560b801a003c082560980d2100ab03c68904fd5816055821aa2d745ac1304ba58a722e92b01c60d09b5580659d815b16b557fe10a8334abfb003400b80e0a6134c246ab854b1a4557ee02395f981c2007c0b455f78aa6153467655f584860914513951313f14aee3b38371257557ce843933aaa4f1534a9352198eca16940cf9218ab531c943db95a8abe3084419a55ef8b6238d2af6c68904f957ae44d8860abd305ec39f95c18a9a5702af3c4432029562e063958aabcb1eb410f854d02aa578e39193a8abc310bc24c55df871a0b84836518982aa4622aeed4010869576e4448860abb3006c20155d7a7d2571aaeac5ff0c0a1b5aae4d2390ed65722a93c15504520dfc2db913910ba21843fe88092a4d48660e6921922c14ea60bc87412751574e0ce9392a9b30d64a6c835a86730ce410a835eaba3131c98e540f8456503aae7c67f0d5157360d6838d05b20d6aae5c241048a0ccaa93d527032556a6ad485d4a307460c3b295c991422302321c6430ce5526e368949aab8f1eb43918758ab8b005401180e0ab8717048f755c182ae1c9c9d4407b805e22dc3ee807aab7f011c0b455bd8a4e148c0c38402ab770efc1dd8522ab7309141df87170c1d56de0ee80e0a237151c0bd911b262213c48cf55b58d6214a2ad6c7b12b5956ce1b387672b631c8c3c455af820a086aad6c5ad0ba156ae1a394a6ab5322b445588eb11be1d643ca91609d4f14a47538522ab4f029c13f543b8456169c282943aab4b40cc7e7840d1fed568e67f85551a79568611581792875567e391872516a956763b2819f0f1248640e6559bab2e316caccc7290dcd565e39287231861203e426880e8fbf01cc3ef4c7b98f64ceaabcc8eb11be1c94abc55959ece3d542068f48ab27) (q (ReplayFast.packedGroup 6 0x375477e82871c1d213e6b9825090930474b17483fa16232ca3fdc229045a2ada36dcc0d0b6234b2266c6270dde1aa21a0c7b30d3a5c3c90f43258f6644e442e957910b50c8e80384ed20010c1609584f104071bec266417d8c5e43ea0aec2cf0ece1eb43928fcb11ee1e1c0ae884f05120d020aec7250ece1eb41678fcb11ee1e1c3c485910e82239c3ab8613107e0c14a8284f70a5a00ec1928203227221141919567297e18f40be88490db605743fd8ced058a2eda3fdc5e52e6e2df20aec4f70b62153c0ae87fb0cbd080e16782029f9721044258fcaa30b1e1c3cb86de914316748c248979142225a369c6d30f5138d61128e34af430e3c8a2579f8c8e0ffabcec5bd297106ce0db81b2ae830104ba0579b84c610e2bccd7870f0d4a9e9538788aee715842ae83ef2ee55e5e8699795ac62432abc9c23b0bc55dcebb984c2af23054c650577d87de5df2bc7c8eb2b8d5e36384870b29755e2e4389104af1306e43ba835aaf0f240c43183a2a7d34fa43ab57858bf61834396578385862b1abc0c6290e595dfe0ec8168aebf0ef4316975ea1d31e843cf90e8836706cc014577d8a4a148c10c977b8f4e130a1d0d29907415de61f886d109855dde0459658aeeb12f425f87a72ee708642955201897a12fc3d29200aee3035424d5229837248a20b8d54902e2559abb7c76d0ee2183abb6c6c909815dae07c84c2aed3012c84f5767802600940b457658c8a1d1430757638a2615d4a63860509a95d8634086830b0d5d7e341860eaebb1bac3d4538788524e1abadc11d27a55d6605290daaeaf00640b45755896e5822ba9c42925895a7e023969eaea3011c06e574f891e5d3605280dcae970bcc9db5749808e4f3c0b457478ab244caba2c04327c15d0e0f79248ae830294014573f814600a2b9ec09f014a1302b9dc49501bd51e60259478ae7304e4014563f87720f44b1f57378f821782b9ac7c121f95cce025862f090e21c2b4fc1ed2d3d0b5638282d4889719e422551498d92452497150c38aaa430ab98c5552a910f5605783d4ae5301bcb94572f8f821b242f3821309855cb6009802101b95cae8348260ae53194420157278e9214a2968c34f25a15c96acc8c7f0e4a344a756d59914fe1c944e64e8f9d5a3a042358e8eab331c8cacc470f8e261c3c3d457238e8a1ea4389852aae430c0c863571f99121c9469850a7a14e4eea843d08706895c7638487070f515c6e11696398f7258e41d2571984420e1c05f81ceae2f1d942ce8784ae2b08b489e571382c605948c951b381e246ca933c7bf24cd5c463138672a4cf08c493352d3874a082c42e87fd25a54bee1168be325f55c3e3cb8786ae1b1a14a475707845a5c1ab85cf6d1ef213b47a657098e7e15043ad50e987de43a410c84c2ae0f066c089570582f61cfc3dc83a510ba1ff444c88eb12ae4c742788758aabb05ec2a0955cadd70b2c08186d52dd55c0e1c7948ca5a7089c96947ff8ffe59cab80c7bb26415bfe1f792f28ad71ed499088ad115e23ac469875501031e64372407f8d862174430885911324e4c45d856b0a1d0006040800100fd5bf61c692feadf70124b7cc62b213d5bde0b280d703f956f62f985f72b7a3a9c26d801908055bd63418466ade719343d456f1893e126cb77c62f213d5bb612082b4add742bc8b182b4880301a420056e98b82466c8a182caadcf08b41d15225845a1ef491283a2905b1aec371882d054159d63da9674adcb1674264904ea40b08b4902810ca7bb18b49ee86a8adc70ef41dc86070bf21aa424c56e18bfe19ca1b4c36906ea0d8c635436986d231d2759ceb31fdd57662e094b88c07180caec56df87060df463956dd8d725a6aa7bc73f0a7a53dab6dc0ed26815b663b392eaadaf1c3417856d58be617f435456d387fe5b46202806909815b3e1108387017e54a2b66c04b07b55b26345845e9f93523cb64828090871a04354420384060804421432590ba2164422884b1f920c92975c36304da1ef435d96cd053e081410492eaad9b20bc88b884d10b20d1410091e0ad971f9493a88891065487e3de921f073d5b2605581fa895f082425756c79e92105c7b349078b26241a158c68905614f8e0f793e29587089c56152338d8648caa64c03329915b1601890e6abbf1dbcaef553b8e9a54ea99ec18326794bf63b892fc837f00b40df417582f205d2b61cf691bd611ec7a456c18f6e1752afdcdeb050e3b926a6c4791bd534560f795fa974b35745d28d4d1aad2e9668a8ba4ad7f485c6f951c9891a47226eac29305123752543ca871522132453e56bd85225af2789cf131c6d5af614982891ba53fee7fd8fbf08223f4a7fdc41708163feab5dcfcf08f2387aa57c065295d5ae670f82871e055ade1f792c0ad6b23ec72084fb09c23a8ab59d1630935428602290a0ad6318bc1ef56af832a5ab63ff839c9c2f11ac70b56a78b4616bc6a74dd9ad4e0a3c1428dd909da377ab55c2871de54ede312803f276d5aa62788e08a0a3337c1bd8c0c9d6741442778eb2ad4f0a141478dd4ad3f029424780e0a427484cb4f56a5847644c2a24c7bb289255528dcc7bb23721b8a9cbd3972ce50ac632582b0ad470a2477552178512485ab50c619082a01548714df39be60a1c7764d6585263592b4fcf0d050e38c2b4ec16906295a6e9cb91e0acab13fc1e754178452) (ReplayFast.packedGroup 6 0x15a4221928114ba1b547e4580bb01247b467d5809a3365b8ac01c55314fd4bde1dd83bf02f205ecbfd4fc987760ef407284c514ba03b4221892b01aa2932733ca7f1cce282495a8a730b2e254c11585532d8222d44318fc914420d9c9704fc99156237c7e4507f820641fa7e4c2351cce282495a8a730b2e181c7e4837125ee3bdc53e826d057e26ba733ce67139a600c51098050046181c15b827eb00f0b3416c956713cd60161ae879d2e05600e95a8a730b2e5ffc95a8a730b2e1d94a1e823100460ee400a83bd01ba0df48e098018d261262bffd43d0bf2181c06a8a4d0d5e0df43508fb6affb165c87c543da56a29cc83e81fd03f6051c11a823712a6288453b859707760efca1e8a6f0a4a14b4a2957fb93ce4c5c5374e6f94ba41fc4d74e6787060bcc01380151cce29dc11b816d03f1399e30582f30bf21cd495a8a730b2e399c7dc4e6b857609fa733c2f3004e00541de83bf060605b47338e6f0aca39aabfcc1a902c607e2bfbc235071e07e20e9c1d306315fd61bf8bceafe716dc60957f186ce3812bf7c011001e077c0dd57ed8f521604bd857ebafd615542a78b5aafd7320c2a98b4eafd3122c26057e78d56235271ac19d0b5e0dbc0638e34883f1eec32d854f083d3a4e7e790370a0a3a4a8c3c2250b32461abf2cfd71b6736cc74d57e386ce4ceabf0c5b1044a4822befc5770eed52be36494aeafbb19fc34087a8ab5f5844ad757db9d560be472957d9aaf62cf40ad8b5caadf3084677956f1aa911e67d08f8708f237e2bebd57d2fab050c8654e7188da3d6a732c70b09b5117607e845c991f323cbea8e6509f239c2beac4fb09fa3e4a82ecf4b09c63d4a75ace8309ea39f2754d05d1d5213e475a505d89f6141482e57d39f9638a42768e32afa307c40b7573f848601941dd80412e7d5f3eb2585c8af9b122c23253a5891e4e92be5d493061d5f2601e83caaf8f03e40798462af8b0eec1fa81832f890b5e37e82d6af8b149c269860eaf87185c31e8868a01f403c2378e1e96f321545bc445d88ba1302a36c62528d95f0685190d2ac4b1b24b12402b87b600ac1ec57bf81f25db2ac2c22f2b091b7e89f86deaafb1d34abe57bd8aea58c2bddc3ef2ed55ee63b9835eaf6f19448698260af6b1a2c2bd8464af6702bc347827eaf631c3c26d57af8bfe17dc33957ad8af65b229d7d3af10395eae3858f258aea136a727c2f905fe0c0c7274e559caa0bdc17e8f249cab39c417a8e54aa531694a945643ac86434a5e7cbcf06f20db45f457a990c2222435c80ed248e03b4430885f0fde234c08891d701661a4c24f57a78e220bc2bd2d0b102d95e8e1a482f0ae73010cb9c571f884a4d82040c7b510ba217c47588d301021d6ab76c179100148be10a835a96731ecc0cf85a527e52156b7682b716860b0c5588855245e2ce2b87c7ef11ae23b2b4ac591228559063d79640a57f0e0c8f1485590aa2eaa8dbc0b32521215642a838f0f5a08d4b8191450f862e9c5d482b72d2a2d0a5b7d1b7226d21565aa83832b3e1eb411a82c3058a0adc5588ba916864afc5b7838b228a21545d352bf8d3a1d9c1368787257e45020aec36d02b95bb61628ba8ad2b5a5442ac6bb0d3a03ac11791bd224e49b42eb8b6f01662152b4ac2c31561581613d80a72c0959262a885d8ac071eec9369700a47b088491e55e38aee13526cecd9d2d2955e6acc971eaa9758c498b5505885e30da4a7c94f129a00a2a01c2632a754d26264931c97c708a45f14f859f0a3e9291bc469077233ec88242d582620b52824c68308c9401e50c8a59149a278c4a782290f5a578a800d54b04353a9e30485fb0d5d37ce3d1852a9a7f37ac673d6491e91339624d96f5094514c611b94b90bd25e743cf80870a62339c0ec900703125e74a5c8ce7046e4ccc89985910b8217a43d580870f3e14c480081f103de07648038173043220fc6f9916f030644ec35695bb0f3a01cc69f872d0622091417880292806099c8828ce51d4e545c8248f769d4f0a447ef4d3f846e17a499994b90b82021c3cf85312b765e748008ce703e207bc0ec913b200e060c10c883f1be63a9c35687a10f3a17d42fd8d3f00520d6ca01830b228e10ac3194df38c0a577c69fc6ad057209f469cd6bd1be533f6b1893490621339ebce94b90b8208dc2f4879f010e14c480087ab0b2244cc9998cfd023a08540b986ad00e607d41b08ce5220a0f54b5f4ce58d5a3394a8b8cdf172634ac114941099cb34e46738ce516ea1a742a690349a7348dc69f8d39173a08a434e9410a46f0e7c42d88df246e2e6c3919318a46f153491b50498d5a545c6a48d3099fb56ec293852900ca33f40a096032511401e29390070c1a45ba803d5bb0a4e086c09c932ca00330dc43884250bee3a9a298c08b0a613f2e27084f91c553db67a68e5d9eda13bc72e4d359f96400469a853517394006299854d17293f2e5c98d290a8234c27e1d03709da409a191c3231f8533f608c821a8a6304742984cfb8c0e17e43534531af3a52e42e0853107aa4ccc3568b85242514f62fe85f50ce514c699994b90b821ab461b82370bd21e84bce9147220a099c94e8c370a62135c08c813c8a631ab42988cfb1a0633e46808cfd0a661a7426490488a6314f4ad285310a9234d229ecd291a6214f4ad24efd84865bb216dc2db0661383e94481f49ae7))) (q (ReplayFast.packedGroup 6 0x5352028d6531396291402884c508760ae451c837512460b3eb6d86b90526487a028d653148a36341dd83bf059e4c5c51e89cb0c4a268435d89e112460b0c297894b06ea1ef4114817b073a519c42c8157222e4ecc029805105412786b2989a1148a041c165894b044e580c8998a42859f182c013801505da0b3c0b683bf1e62394c2778a3a859f182c01382ed139617e417b82cf0e6a5f6a167c9e113960b3c4fe82f505f2009c00a83bd077e28d47d9901d20961594be89056946b182c2fc873490f3187443c4a319c6611bc80e4a2d8d761ae44d284c5149528a635d86b914da13144e14a2587720ef41df8fc709da4062510c84701b52876a75807c94331904a054a1787720efc7208fe713f73aac277904a933f0b1429749738d76470a4a4c3bb077a587a490c52d2d69230611781108a5f14bc4a48a2d118225cc2c88597301d14be4a48a2d0f6210ec4cf89fb124203ac11785d7115e1fb429780b3022127ee50b852f8a5e1a4c1dc83bd093a27ea50bc52f118225cc06a89fb8d422862297ca21129228b446089730a5e2354514859730561ec47db89fb117e22ec458885711ee175c2e887850402138c2b849fbb02228d2297c9fb129228b43d888c112e614bcbf38a348a5f28842c8982b129228b43d88fb7120223dc45888bb0ba21ce4296852f2b7628924fdc949145a286450b8a31118225cc4fd88d514520ef4c149327143927ee4a489fb0ac6170a96bc22f251f4b5c2eb49fb93f628a2941c6af220927ee21d899f118225cc1de83bf1ada1e941dd84bd143a1b0c91489fb087625245168a190b5a1ec44cf918386e2422250bc949145a10ec4cf83bb077a0efc36c91830b22285cb0f8a1d2506286467d95e7145248a48de89faa507252451691830b2210ec4cf86bb0f6223044b98fb70b7e28a451086e32372512446b88cf0402215c46f9282a3071b644a48a2d118225cc46a8a290b2e285c1dc83bd20765dc467d4a178876267c35d89591241252646089731292277e2e09808929325244608973108e28a450c89df146233ec34d8a1714621ebc21d899f07720eec1de91052c3e02cc9478920942f33ec50c83bd2bce28724efc8c112e6288450c8847145208dc30585f9077a0efcc148a1d0886285cac08a25146a1cb42648723203525264608973108e28a411b820113be28642d08a21230660a450e844323e6285c45195811132252451293491469460e460897313be288450c884714520eec1de83bf146233ec34d95e7143a5dd4b3e8a2493bf0ee41de85c11292089cbb8892091833edc21d899f146a60443d6982b13be2304426925893bf277c10f894893bf3edc1df83bd13f648a4514819f146a1eb4c08982b0f36609c40089df144a460c51049df87760efc98b89df02f225227dbc3bd077e1d9c7db582b8876267c1dd83bd0d661b0c25e8a1cb04f10ec4cf83bb077a03ac078982712415716ae29104b0530eec1de97feb04f587c50e4a1794320ee41de9231142d10ee15c843ab04b393c72a4a3f8cf21f5a4acc22f237125164ac9229128927f61de83bf13fa48a451f582393e24c5c5425821a62e278ac0fc69d26756076c0e8a990f762a72c0ec7b50f6e2a5ac0dd03b1fa24046236901088770adc21d498392d64c5c4c158198d7259aac0bd8170b6e16c453b5817930216a44c6581581824732c09c5f90c0e1abc37a581187760efc3a0873f13be4c5c512580f91aa28a2c06c2d906215f9e2df8a2914421c8cb8b443b857610ea423c5bd11a910ee51884c5143a248414c97e7301e603451a8409145a1eec11786b901da0ee41dd83bf1292540c45488af110e1fb446994950dca10ec2ae850b262e55d442389deb01f01cc2628a1d14621ae41dc83bb301a594c21c85590caa252451a8a250f6a1b9446888eb2e11603650b807912915f9e2628a1d14621ae449080ed2fce044c3f7980b91ae525abf3c22712914ba62df88d4a03f1a6c37144c58daa13127dbc9fb0eca48a451444c587760ef408184c49f0b3d3c7b784ed1ef93c3e10a821103f139be8228fe309da415a733ce671f6e0a2477b4e67850a0a4478748d5835e4ad215fc9811cce29dc8f682bf11aa0ee41de849b19f5399e15f8e67035e29cc737892b07720ef424d8f849f930eec1de86b30d72131452e4f85949a16540618e2091ab0ee41de84a111aa2932737c2bf1cce06bc53981ad141239bc1618a209cdf0ee41de92e9135e0b0424d85f90c0e0ee41de97e714990afe73381af14e606b450482171f0a29dc15f8a211cde24ac06a8a4d0b2a0d8c7d04e6f8f7e02cc737836324410afe7c28a770166399c0d68a0907760ef47e4892b203e0afc4d7826d287a2974bffc6c9097950f694b923b0fc9407e73382171f9224ac7378f8514ee08bc05981af14e60ee41dd83bd14fa1eec25f8a5d264e1ae452684990d26449a7e4cf8514ee399c0d78a730bf2181c16480d514fa2934355869f0b2a40ea7c2ce67035a28242fc86071f924cdc06a8a4d0d563e148a18a209f0b0ee41de83631f093f2673380b3035a282410b892b2286288473791ed14fa0d9c9a04e6f87760ef407580ed1cdd399e7338a771f9245145104fc99cce29dc7e4980914993f2695a8a73287a399c53b980b0f66254c11492f701660ef41df85a12ffe24ac8f68a7d0d364984826901f135e) (q (ReplayFast.packedGroup 6 0x24ac45d80f71f920b0453e4a6fa5ee087c0ce925910a620249c9971914ba2524495490386e6174c48181bd0c1617e4396833b004e0ee400a83bf0e4605a48ba83950bf2008c30383b9002a0ef416286a90586036424e49038ece240c2dc85b71499240e2e98a6d149a1eb41b987230f1223dc481884b10c6497c21d9259134929b60de8fc694b3558c03e4a438f6a196c86149bf8ba60eec1df89be94530eec1de86b30d7212f44be4a219c0e3fdc70e4a158f6a0eec1df8a2d117e1cfc3a089f7b042293a4e1c22f2b0a030c94f45958b261654526417f899205fa4dfc73f0e825fea49bc6b90d8626fa470c3bb077e1cfc3a08a6e8ba7256c5108a9911c229642e98a9d14fe169caaa88af11a628a4c0e901e8ba7174c5108a9914fe238452c85a712b60ef41df8937152648a450a87b12b5a22ac46f89c32fc6411a4e1c8e10d42296249bca211532238452c83bb0ba644545368a7f0b4e256c164852f1d8e22a44439277233d174e49b8a211532238452c8a7f0b4e256c11785d3115e1fb4061925d1386131494b8a6c93270ef41df858f2046161a470ca2113262384c0e8a9d145222bc46986e311c21a7454e499394422a6453f89931526164c470981d12b617424c9c9f725d2264a4fbca2115320efc1de9229142a2384c0e895b077227da470ca211532256c1dc83bd077e23849148a150f62290c2df899313ef08941b9819d18f657bc34989f69487288454c88e10f620efc1de9229142a256c1dc88d5132608941b9980118f52386c148a21153229fc4ad802307720ef4549859311c21ec43b28a43087614bc67284990d264b945448901116245f4990899301aa24da544ca2115321ec453f878b0f0a0d841c383712b32264c50a8a49835a6012521c8e114422a6453f8a930b26256c1dc83bd300225824fbc0b3093923865108a7f1526256c30585f9077e1cb42e389f711c22a24264855d204d27de5108a9914fe164c4ad83b9077a035424e8693208e25863d8837d1d8e46a496648e187760efc98b89f714422a6453f859312b624dc5218961142e40bc5108a7f0e3e1ca42b083b9077e102474888e11f9925865108a9913ee256c0a395a112c1290ec148a6d14422a64a4488ab11be22d411780ed0eca1ec453f859307720ef452181ef093a1a4c3c284ed1f8a25842b496ec948729fc1dc8a4309e213bc7eb4a4394fe0ee473b4a218c1617e43968a43144229648cd899314fe009c1dc801512c205a40aa8a491cef39dc6d4c4ed1d3529261df8e909443290cc148a6d14fe0ef41df8a21266636a41e18a490ab22a248f288471526110c264900ca3cb290c53f8da9078629244b08993043e288499b8469077a0efc2e59229142a0dcc0ce91e49b5336a454988471f8d4796521982914da0b044e180f1266629fc2ac8961151247fc8f24da9948660a453683b9077a110c7e24a21948660a45368469004600541de83bf264e36a4806844308de2a4c5108e1ca64f290cc148a6d126e11a401183b9002a0ef47e284431526211c4c980db0182381a6d4ca4314fe182c01385f9002a0f0c27684ef149236a42ac8a8909922a4ca5e872d246f05a474d4ff789da389a521ca4314b22a7453f8fe98c1617e41dc83bf0d361cb467d90431faa13b48164a439fd211a452183871fd216ec5498ff708d2290c54e85f90c0e0ee41de86a90d3a12740599529043e2582826c69323813fa6b71860b0bf21cb452c8a9d14fe0ee41df8cfb0b661a6c8268fe909da41828cfc2c113853936115919e895b22a444388ad113253dc1f2820b0959391672282f91c9948be1c586a6a38708bcb01505d86f24b82705c3bd077e22ec9a187651c15416e30585f90c0e18041dd83bf0e7e1d044aa93171285411e164852ea03314bc3e19702a01f0eec1df873f0e82608a257c88910ae110c25791f29fef1ebc3d68a9c928b0ef41df89449f8f11a42fc860707720ef435795c493cb0eec1df89e5262e297a16bc7412ace0b5c3ac4fb7858a1aa27d7c3bb077e266498b89b293070eec1df873f0e82260a7cbc35706b2083c3ce83ac9e9b1b0c9f84a6f95024c5c4f64a3dac6622aa4adc95b147a29ba798c37f16713aae21a8267086d29be30386010bf2182c4aa8a890a9a29ba729d05d09f213847b94e0b951a48a450749bb8d721aec53384c5137536361de9236947b363451e4da987720eec33884349b1b14cc2a089529487264c2e08a58947b258429a8a7e92b7256c29683bb077e1494add896104221e7c51e85e9153128f62a3980292b7256c2a9854512a5256e51e895b0a9a29da49dc027003a008c00a893b0b82253a51ec52d2b761e7c1dd83bf2a62149251cc6bb14d528d677782871be928c63b287b30f1127f6973932a93c302fc9f949cbafa6382a353c1ad06ad0c8e7cb840d1f5d02661dc83bb077e0c8c206904709da416a02cc09900b1043e0e88221021d1136c1486a68017002c441844c92970ee41de8a311fcd248e0b68a1680a30ee41dd96190776014417989231b523fdc31293b708d2008c00a83bd00aa438c083894a93430b6419983310f4648ba4a5c0dd201d0146028892387723d321bac1ed01b10146b2989cb00a20aec16282c7134214bc491837513c2252c361982914712786162852f058e248c116839c929703ac297886110b21fbc88b829f050e) (ReplayFast.packedGroup 6 0xafc4ad860b0bf2110c4518a8711aa2894396901c91ab110c1dc83bd0ab248c452248a3877e0ef4806489787760ef41df97748cfb11bc7eb460787720efc510444d857e11a47f443738d36410a19ecf5d1bdd0afe1df83bd02fe28249148a73137e11a42e98023077200543d686a114da0afc19e83730a5e0b2422680dd22090dce1df83bd02fe28249148a73137e174c3d686a114da0afc19e982914ba0dcc49583c581da49f21b9d82914ba0efc1de922914e616843b282c1135e1b0c45d88f706fa4b3219ec98108d233ec6c681f3067a0df47d2433d94fa1d9421d867d135d0afe30585f90e5a0efc1de817f141248a453985a113020afc1e2838d1d5905fe0bf86a102fe0cf41b98607137e174c3d68981108e29cc2d08767112e484444f88f706e24b3244bc981108e29cc3b3844314ba1314c1489af14fa19f635d927e8c0f0cf41b9898102fe11a42e987ad0c1617e4396895b14ee16b43038ead0d4219f4297838f057e170c4c987058f3a523233ed7e323523b1a303ca7708d20ee430386a1089a3fc2303c4690ece256c1e386a1077a113481243c78b5a11b451e95ac878b11a42fc860707720ef4451433d82fe182c2fc872d0676174c013801d0046181c1d783b90c020eec1de83bf0e4616cc19e82f1078e1c1421d828304c20f142e9817f0b660f1c382852f08d2170c2e689930f3a5c0c33e4705920e403c44b467d878e05fc23485cd0ba61c8c30585f90e5a252a226c5f90c0e1aba1e3c5d302fe0cf47e388470676009c30582f10b661c8c2fc872d003a008c30383af077218041dd83bd077e113446a88e108760a0c130894b078b40848278feb20123cd47888ed90e0a04c41e283c70c8219f46c0494b88d217e430383b9077a4a0c01383b9077e07cc833837122e9113639183b90e7e1d0422648e191aa5e8429748d58b66225e3d6895b2b660f0ebc788fc867b05fc2d985d30e46182c2fc872d004e0ee400a83bf067a0f0c46a816919850f0e470833d02fe16cc2e9872308d21eb43b383730c1617e4396895b004600544a78847112e22ec1e180e112950f0e35984690772176c51489911fae0f0c4ba86713025253e1dd83bf262e05fc2e9872308d2182c2fc872d0b9a15744ad894b03de285a470c33d0ba61c8c1b98983108e2554807433d863605fc2e987230c1617e439683b9067a1cfc226c8e11fae0ef480b84690bf2181c221846d13ca1134821433d82fe16cc2e9872308d2182c2fc872d0c0e0ee41de833d114740847f5846d0d5e418219ec3bb077e4c5c2e9872302fe11a430585f90e5a256c1dc85cb0b860cf46c681f303de285c8ba85db06ce5234297433d8b661eb43b39829067a298c44b88bb0d8626dc21d82c106ce24bc450c0ed2495225e39187ad0ece23dcad987890a5e16561b09144867b16cc39187ad067a297c91c95c90d86227c4d988f72b6610ea19ec5b30ece0ee41de83bf099222847f0901b113e11b447b878482ff174c3d687670c1617e4396895b07760efc0bf833d108e16545268a510e46167444b9317149e1cfcb7284c91142412c451889f10ae176c47588f7142a22fc3aa878514ae1acc32a86930de9225e2ca8a4d02fe0cf42e9895b108e29444f187410b3a1eb43b395c711ce23a445d88df145a56cc4cf8a568b2b05fc4ef833d804e00540b483731302182c2fc872d07720efc6ce417f82fe0dcc2e9898d13021c8cc0b87ad0ece0cf41b88e050f1208061009086867b0dcc2e9898d1302241c21d826d12c905fe0bf88d5067a29dc546859d112d0cf60bf88d506e6174c4ad8595067a0afc53985971512279c0ae8a99139a0e3c297433d91aa174c30585f90e5a0cec01380230c0e0ee41de83bf0e4616a44838cc3151210ec17882831e6a3c4419e8fb9126f07b424d459591aa182c2fc872d0676174c0118607149a29442ca8723120e10ec14189a504da3c420bfc17f0ba629343918a53004e007401180152576253a0bfc5910ba61eb43b3895b153a16442df817f0ba61c8c44b893712ab4aec82d49378b2224dc3d6876712b62a4c45f4937920e10ec1dd83bd077e2554bba8937147226a24aac99f120f1d9c11897f0912f174c3918a890ece182c2fc872d0776403c54689f1034a05744ea889723e6241c54b982914ce25542538ffe92ab1eb43b388bb11ee56cc80c4907a01e1eb44ad89bb2f1e22f244bc7230f5a1d9c44f88f706e21e220bfca890ba6256c63d8907150a403c54689f102fe225c45049078ba631ec391860b0bf2181c30089072576255263dc5d30f5a1d9c4ad8a9c9513174c3d6876712b62a2454ec9bf14ee252452e8a93117e1b0c4d7843b15330d9c8b94a93916217424a4c95b098a2524c1489af125629f4b8086bb22d92a261dd83bf262e174c3d687670c1617e439683bd0e462a24542900f151a228426488572036400c45f84a71376299cc148a969513174c39183bb077e4c5c18d87ad0ece241c54081a506e238143c4823111ee10ec42591cb1f5d241e2e98371120e1cfc39187ad0ece38143c4822f046223dc497843b268625244db86c314c529fe11887b722350dce0de83bd077e0dcc2c898170b4a16dc53992b51207161c107879d0bcd0dce481837312a529be1dd83bd097a1acc89a4373920626fc1b985d30f5a1d9c0ce8a6f135e10ec92f89e110b2))))) (q (q (q (ReplayFast.packedGroup 6 0xeba087c60b0bf21cb401c85d30e46052c028812f057e129c3d68023004e0ee400a83bb077e1e2447b88bb0e82043c98b89e3075f40f417dcfd7205e170427781691b510afe1dd8ffe829700e42e987230f5a00740bf895b077a0efc507900f24522a343b283c30f11026601c85d30e461eb400e812f0c1617e4396895b07760ef404c900f2b8e239c80b8fff094e382a04cc36101324514297409981320dfc1cd85d300721c8c3d6860b0bf21cb4011895b07720efc81e8fd7205e24ec2778229200e4ea42e0896a813302641dd83bf262e043a04cc3bb077e4c5c01c85d30e46007430585f90e5a05fc1de8a0f150a48a40a58a8c803b174c3db82fb007216a44ad82bf1156237c00e87950f120a443c2401d87760efc00e93170792256c2e980390b520afc45688eb05f61edc2e7860b0bf21cb401183b90eaa19542ae8fe701324eda0d0c7630ec222da00ec95b0ba600e42d482bf115a23ac0bf801d079e276a00ec95b0ba600e42d482bf115a23ac1e783bf077a48a44ad85d3007216a415f88ab11be0bec3db89ed0eca1e2400e837d0875007630585f90e5a0bec2e987b70072256c2d482bf1156237cb8b87651152221c4568893116222d4097801d075e18041dd83bf04c2266436180f124ea48cc45f8447088a1ce439f873b0e7a27a4295894302e608ac40085690342141c2848ed70c3a00f43eb43c992b6174c01c85a9057e22d443188a9222e22b447582fb025e05fc3058027077a0efc179905d087614bc1e482ed079e26644ed922913da4adc4b58c71245d0f3e3a095c687930bcc2e783bb077e4c5c01c860b0bf21cb44ad8027002a157449142c1804605fc1de83bf140248a452842078992143c10391b0825f04bc01c860b0bf21cb40bf85d312b60ee41de83bf05820bec7eb902f206e139c277903d1cee1eb41e48a0514ce48a415f8a630b8e22ac0f788df093a1a4cb8b43c987760ef41df83c7aeea157217dc0390e46174a160c0390c1617e4396802302fe174c1de83bf1402294c91487230b52170c81e412f8072008c2e983bb077a0efc0879775078e292c8cd85c10885043e01c85d30e4600e430585f90e5a008c01383b9002a0efc7eb902f09de139c73b903d02d20bec2e090708073008c0bf85d3077a0efc52689bf141248a43d68a730eca00e452e84c5305225244d78a7d14ee1aec856865b021d00e60118a4d025e00e4087ca3b089a181a01cc3c9077a0eec01c8ff3081e10346d28267202500e61e485d30f5a0efc1de817f141248a45398765025e26fc0118a4d0c1617e439683af077611141f387210e3a12b47fa85651ff217044c0856f0d721b0436184ab14fa205433e89af0582219c21d892b079e00e41bf8033021d15be1df83bd02fe28249148a730eca174c3d689bf117e22ec4448859246626bc92f843a895b26fc2e9895b094e1034a2143e792b60eec7ff84a7081a51121e4c5d30f5a0efc1de817f141248a45398765025e26fc0118a4d0c1617e439683b907760f242228fbf1f9a129c2b288bd1fa221142e08981089a28ec1f389531fae0ee41df8fcd02fe28242e987250e423ab4a3298071e4d0f261dc83bd1f8904be1de83b910723f1441c895b0ba60efc1de817f141248a45398a770b2e0afc454889f23e61d942b7812f0f5a26fc45d86c10d7a008c1d788970e421c7440a881110ce223c1e484ad0995225e30585f90e5a014241cca7712b6174c1df83bd02fe28249148a730b2e0afc3d688a90eca26fc45d86c3135e1b0435e860b0bf21cb41dd84a7095620e47ff85d30f5a008c1d787210e3a205443383c9079e00e40199535057224aa41cc3b907763efa33ec7210e3a45da303c9df130111361df83bd02fe28249148a73033e1d942e987ad137e256c1dc83bb12a64bdc10f844d14ba3d344d7843b06fe543c9469522889b087c97b83bb077a12fc0728a6e8887008cb718a4a85f7008c0bf83bd077e0bea1e3c3bb077a0efc285977513ca25f4af2895085f716fc9148a0085af1d04a0742bf8f6e1742011c023057e182c2fc83bd05ae1cb480b42d787720ef41df8fc509da4032028c3bd202d008e15f85d30c16009c2fc83b9002a0efc0288023108e1cb43918fd7205e13bc91b402380a2113415f84690ba6182c2fc872d0e460b5c011801505f64cdc8f680da85f70ee41df85cb03de5f9216bc3b90cfa181a028c2bf0b66174c0bf83bf077a01449148a0f0f6e256c15f84690c1617e41dc872d13261d7c39183c71fad0b263a08758829713248174051889a05fcc14805112a2110c4a240518ba61134c14814b0f6e256c2e888ad11d60afc02882c9088654544f242c98ba6113415f895b07760efc4f69317150229fc21d852f136e0b244e1892e82972a342218a6680a3174c3a0844d0db20afc0bf895b07720eec1df87b70ba2467417d95a1115a01cc0a5884511d6014416b95490eb2158441c861509e2141420487cf27763f02226c2bf02fe174c1de83bf089a284c9148a91112e607454b88a3150e166c4ad83b907760ef41df977514d6110c7e285d122fe0eec1df931713ea1d044ad895d02f250ec3ac48a38ba60afc391860b0bf21cb41df902e912f0efc1de817f089a284c91482bf0ba6182c2fc8897150e1cb4391902e912f1134451889714d5228e22683bf077a05fc50992291522) (ReplayFast.packedGroup 6 0x225c501828f05224a421b6c36d00a609c453282bb152a0adc15c8a2b12620b3c1b08363112e2832497d03b05123c12495c8fb0bad24a62d489288c175f8ca08860a924724a4490c5452ae524663d99714922703b4b8349078b5624a247dc5a9143d23e68d585a914f11cee51787bf142217ec30486a904860e544c7967f0b621cea473d663238a509245fc245048653322cfc8bf1516167c4c448bf917e26142c9897e917f16642d58a708b3f167c53a436d80a60ae41b648bd8d3a263c59c8a8e8fff08b4b39436d917a09143ff82430482014c3d082b5042e084c1b6802500265e1445f85c103f20c440b648e186e227e246aca2f06c6284245fc8bf0042004c06c48bf917a09143ff879d0486090402987a1056a085c1af87c506da0aec45f94d30bf6182412186a92cfd22fe2e09076917b09143ff879d0486090402987a1056a085c1af87c506da0aec2fd8609002622f42e094b90d5222fc251909f085a223a45fc3912f0a09140f68314917b09143ff879d0486090402987a1056a085c1af87c507291ffe029836d0576454415b87ff112e0e648a89767048a5e1418a48a394e225fc50f80bf1671225e122824306ae0d6410b87a51df91ffe2fd86090d52004c01080d90ffd223e21782688fff534c12183952cfd1f5e2dd84668d5703b493d46078c12008423185fb0c0d19f611696dc8c1724b41df891c8c0f004cbc5436d80a60ae4029972d057617ec30482430d565afa138c1030daa3bf2029c7ff0c1659e40de860703e607b400994fd06da19f416587d71372268c4de869f0c1217ec3558913048a0904121811d237e1e74a68835f05e6266c6d7903b1e5a3c247698e9900a616cc018827102524f5a3ebc36d133a182c4d187d72356169c4d5467d8cfa1ffe30582430ec33a9cb5f467d8c160b1cb96460b8fae0db44ce860b137226ac97c893c8c17182c4da87ff0cf9182e305859d1355182e1b6899d0f661f5c30583a310b6237c43088570cfa181ca088a310d3a26f48cd89b922e6223c4cd838d0ec1223e0d291b109c626aa33ec60706da258c1ca83bf06da26743eb89b50b4a182c33e8839852650423ffc60b0fae0db44ce919b293226f44d3869d2db9182e1b6899d045224f2303c021002620e444780d92cf2181c30589b88c0f0db44ce883912c6088c3ff86930fae17ec30486070d52504499b85bb1369182e3eb836d133a4b8442d88df0f7e20e44b187ff0d260914121867d0b620eec305875f06b120e641c87ff0bf6182444780d5112b0b1c355488f8fae090cb5587d71bf120e63eb82431072211eb558df890730db44ce87b312325c5443087ef05961ffc753919b13721bac3eb80b3091e4a5c4d384c101ca4882408c2c701b119f63eb836d133a1ecc59c89b5077e19f44cd47ff8fae1ffc400c2891f491ffe1218ef30faf0db41be899c8e7702ccb414705848a3ee417c8f208d8318342fd873486db0db4360870513291b0639d899713821b040ae899a86db0db42fd860904860b1477082890d523d0a382c9c10e76265c49e838f0e0a258a39dc245048255f44d8833306621ce43d3821913820db439d86c113361d9c3d682c5137a1e3c49e88fd11ee226445d955d0d720f8c26189a68f1f1ebc34e878686db0d84122836d132a1e36bc2831086db1b041b6899a8e771cec3b0c9950e4a270239dc73b12c61c6c122838f06211cf612288f88e7706f44d5871b048a1ca4bb3831513291c863d7981e8d83091412186c107123e5a382d5e513551b061228243245e18342fd89950d820d5c10782170e0a1c8439a82451ca91c8600990ba8e0b265412280250026059c72746c1932a0914121922f12c60efc4da819f004a004c1b085a50eca24f40b392cf02a6202448089950c1a09142fd824313561cd43948e4505121e321dfc1b9077d182e4cd896324be2164425822306ca1d9c30592568cfb088c1b283a310b2212c0ce876724ae181c9f9860b851a4702303c5b71355180636782b48bf31e3c3c8878c8ba7154cad4456f8f461e7c1c492a306b515a61c594128a5f005459280d1251113260a3931a898b144c8fc44ad86b60d5c255c68d28d511360d6870506b9111eb8488952ab9111660285a51a3510ee72088fb124227ea1f3d61908760f9c2058da2888719043eb443b9b360f9e20984191f7d0f3e27c84e31fb50f2627a84f309be3f821e1cdf91f42070c73443bf848a090c3ba835e877b088c110891e877716c43c543b98b9a16221d7c37906fe2f6217dcb2503e90b0611487ff12ad0afe31083cc82ff1ef497d414b9b0a363a097c6a92d7d043e6b28d888133067c9fb4051871a08cc06a9164807303ac90e9718804f0e2ca46402384720eb200ec0331439005601c817f003a02642db810f002a0b0400e8099007216dc4ef8986802b052c01c85d30e461eb4097860b0bf21cb401183bb077e1d94b8b8051057e23dc25388bb0e7e1d044fb85d30c1617e439680390e46167481e85d30c1617e439680390e46007401383b9002a0efc17d401d829600e42e987230f5a0074097860b0bf21cb40bf83bb077a0efc507900f24522a34b8b8fff11ee382c253901682970ef41dc80990b221a4c01c859d09320b02087c3bd077e48a4423896e813300e42e987230132052c0878765058200e430585f90e5a009c1dc8015077e)) (q (ReplayFast.packedGroup 6 0x50424a7c2292d5d252e2c58ce4927b157421e473b870e1cea1e7c4f5079d24ee1cd97f4922303e4bf448f784565922470c06f2f6d1c861538720917b0c348d048518f7e58d241cc7132bc520de09f97a28ff708c43fd42db83020b6a0bec48702f9204624b94f29017028c968445d8d9a11723c6c0150532014c8c9475d8b4a567239dc0c72b111cbeb2b976a8e431a24b0647058f6656ca35fc7ad0eb91a9e38591f68ae716d4b5343bb89fa5a6219dc64b23310c7e2aa8b86863b182412184cd2d7d0c5e029826d13890a6e0d292948403030c34f91268347014c097c299059500e635d87bb25164502005c053048a008412180130e5e1a9c01c8201053604bc18b80d92d7a0cec2cf831d063e158c3d9895104da1e343b3885910b63b746e991171096237c01b87e524b20d143c3891112f6082409681a3106e113c14f824b1de21afc005433b8e5e0c5c00980210536036409786a700a6090c19d826d1ba60eec4b880bf123d0eee029826d12a2216488b884b0fca485492c8985293225ea19dc29b040200e41dd4317853608042c8803900a60c5c99b833b04da0eee4a5896c867717ec30486a9053600e4353872f04863be434e8a11131e28bc92b92e724bd0c5e14d82010072014c18f826d058e0c5a18fc96d0b62283218ec9710b6228aa097c29b0d4e090cb3c812e862f0a6c01c86a70e5e17ec30482430d523be434e873b15290a6e02982430d4e59741008039053627fc2d98a06853700e410085fb0c120c5c14d86a8862f014c397803904021a9c14c82432cfe0354165829ba33628342d48a06840300e4353872f04020a6c4fc83170d3a1a8450889ff233646ac50643178d4e0c5c7538fa4862f1cbc01c829b13f208043538fa10b8216fc5068a0b0462504214dc6a700a6090cb2e420180721a9c39780530042090c009829b12e225b4136876725d6263c10088112d7908063b387b32fc608048e0429b853600e4353872f00a6090c18b89f904da067492c8ef710a621444258809106223dcb8c8721123e28bc1dd831c862f014c92f885910b6445c425882924b20c7c144805324be216488b885b1052212c92c831f11be2184404822300721a9c1228021002617e438d87050ae6036419d831720e62712382c6a70bf21c6c01c8705050e0c5c4e245738d4e47043cb8039048a17ec3048243058e1aa4508967f1e46597cb3c811d05f219542348493277d0eee3538243002603e4bdf91a3239204ba18fc29b00721a9c02985fb0c12090c77b87e514060c7c77c82970d523a9c8e8833a863f00e4010824300261a74b5e8a1101b24724bdf429b8e5e1a9c01c829b00a625c44c2896d0eca09b490a81a525d6214c428884b131e215c41888590ae61f944a884412f7e25ea14dc0390d4e1cbc029829b144e282c3d9826d2be60a4cb41429b80721a9c39780530eca067c14d89f904da496442988511096202442b883111ee5c642b98721123e110451797bf063b1f9450d429b833e1a9c3d9822310724fca01cc29b048a090c1ac879d06ae06b41df80390b2247bc2cf4039848a090c1ab81ad063a02cc14d80390f66065c1ac875f077e1a9c9f9831f058e22f218fd1c1045224e218ec8e1053700e43d9824504860d5c10783590f3a1d7c0d683bf0d4e008400980d912a25af442d88df0f1616442f3829b130a165c4c4429b8f160eec2d28a8a807309141218357032e06b449e83bf0d4e1cbc02980210482004c51389dd12e2169414d891f01b20ef405f80391b9a0c746f1429b8e5e09141218357035a25c41df8a270b4a24f44ee83590ebe1a9c12088e1063e24ec353872f04860a6c77c869d058e28ba14dc72f00a61a9c122829b058e28bc3d7869d0f163c8c4a788f6863f09141218357035a59e4059872f12e20efc51385a5127a2774107819706b21e743af86a700a6090424b85e71e423bdc7608a2b063e0a6c3d8880a91c31a9c2fd86090486518cb3f46a78e5e0914121837d070e2384353897092ab1d7c3b287672be9254e97096e712610c8642c911710c203ac1169167064208324a8c7b32dce497c48b494f863e22ea18bc24503a217e40a38316929716dc5034949911249d23ebc7d708c525162ce897e927b0914120824306b20d5c3d1956892773adc1448ec28f1b014c120824304da0dc475b472f858609143c682c50e5e24ec4eb472f8c1a09142fd872f1e2924ee02982450486246c49d879d06b246f44e2493ba28a2744a4691d912cd23563cf889784220eb21b6c23525090cee4b680bf123909c62dd9142825f3a9cb3f405386da014c09782b9056e247c15d893304e224741df8897125a0d842cb91aa84e309c449386b904620d8c34e969a825f04bc1b6805304e20aec15b8a1b145e17ec30482430d525afc34e91b6825f0db4029893b06762354970885f11a604bc0728efd0d66525a097c6d90bf61824121812f268123561b1893a86770cec1cd893d0576235407687bf0bf618241219221025f02cc097493b86da014c49d894506c2225c15d8a10928b014c1b6893b127a03b43df922101660aec4a1c5fb0c12090c097493d84e20aec534493b8f7e08bc138893b23564b8487a852d127a280c1df859714c124f642f88d310c222243f785910d725b6c91296dd2f524364a4a86e508fa01cc1f18655087a28da49dc27106c2) (q (ReplayFast.packedGroup 6 0x37841ba873c825f09141218edb05f23bba05dc0eb137502d617986c0813308842dc981480b7016c04c800b06c202d405d8053123e04bc48b925b115e234c47640b5813208bc02d87bb00a61a7493080b30db2250a04cc0b50132016c0ac800b00a626241c58a0482b3016c04c86d9001617ec304815907161aa4500972d0c0e014c8de89fe82b31ebc005836100a646f434e88ed12da233c1df88df130a251496640b580a602d402d412f8016014c1c58a06816b1b64097409980b6026405a891d237a014a05ac05b044202fc501409980b60efc02986bb013203ac95740998f5e002c1b08053125a1d942d2869d21ed016e1398099016a016c005836102b2073c190897112da46ac1df859e864308bc02980bf24ba1fb4457925a839f014c0058361141a262405f83bf0442497454587eb033e20142cf81ce85a72014b8c4273813202d402d800b06c2245c498891d077e24b40cf859904e60e2448d87b1256e0c0c8c3427380160d848d5891e8133026405a805b00160d840298917124e24c4112819d04da1f94419882f116221348e58791120e175a04cc0b500b6014c04c8a65131209b411080bf0fca48ec92e409980a603ac05a809900160d84162827312f6286c3df89e484e7002c1b0805304da50f43f280bf222e476c4b840b5816a05661628098816b026402d800b06c202d4498891f017724a48d540b580a602ec0ac87b104e6286c4aa89dd0d8602d2139c00b06c24b848d5886110b216b42d485971112445c52d805324ea48cc3f291b32706220c3ed8a1882b3002c1b08053145629943d996e710c21fbc44488652466090412289ef2afa2a0c1f28a4100e6053633882688177002c1b08053017628ac53287b30d86488cb73886110b2216c444911711be49d43f2814d141a22fc1df875f15160a3445d92cd0ace0c820a6c26d00a502ee029800b06c21ec405d966725c246ac911886110b216b42d485970fde222488b8865005a296c93a92330fca46cc2099383110621fc3f18873273a14ec87240bb845e002c1b08053143602ec4fc83bf144e4ca498a88a9115e445c3f687e5051a4a5a05dc7b1045e24acb438052816b0914120957d144628cc29c873f22da561204cc05b0132263c0298a69152a002c1b087b1016a28bc1c5838f1422275c3b3826d0fca20bc46f895d14f102d654a800b06c223e204cc93300b62a5453480bf25b5016e01080530532006c0828a09077a357c5348933131e088402986c300160d8402d8099151e0efc5088767033a02fc8e5958724b90266499898f0442014c075800b06c217ec304819f0eca169405a8a2f0f66254404c885902e622ec39c8321132627ca05ac00b06c2014c1c48a11017e472c884885280b724cc4c7822100a624543068025004218244eb80b5047a1f1405d8a110ece067402d80c114aa05340dd877704361ea40b987391e9a1eb454d414d847a275c30685fb002616ec39a8a792f4a4ac202dc19d0442014c075800b06c2044494087e90fd6445c4258887100a1f948d9932b24ea47340e4827300b60b4c2d285b902b21f4444093828177088402983bf151e067c2d280bf2e32201c92e40b593ae24cc4c7822100a61b0c48a800b06c20e4c51783bf0f662544547922310c2216442d87650b4a02d405d880910ae222488b88df11761e243c5814d121e47d491991b30c7e1be451f43bd94120b144a48917077a247c00583610042090c00980d9072a0efc49687650b4a485c8e049499412283c005802100260b1406c8395077e256c50a8243242e25244bd87b313e1256e02980eb12e2289c11080bf033e169408888072e312526121921700160d84029822d142a256c4a8941110c2159c4a44a1580a603ac0058361130a284e3d989e492b708b402986c300160d842fd86090f6625443b2886110b24e4c88b88bb02e61f9439c83211326256a507c2c50732002a504c24314121d86b9687609413014c14c96e8940f46f448e4a05a37a2832501d22d00a528063e2915093bf16fc0d789de93f7189c35449f78b7e033c22b849a93eb01b4a5549f18b4a5b3a4f6c0c1221127ae3d787250f0e27a6926942493cf06e43ba932f09b20d6a4f2c0bf2441278e4ce81f693bf08cc8bd49db8d721a7cb4d49d9916a218c87949d5820200a24e6c20b032927061178e04937f0344a6e49bd8f661a841be9250937708bc8c549b98a464b043a282ec912b0294024848901ba18bc3418894936f4cbca749228936b590cb94953a904b033409147f1844e01e43f896748ccb012c9aa4663904a28622f5c6650bd6198a4d9c02f27dd26c632496f2935f099415a49ab870645824d4d6452689005600a9738934f0054ba049a5802a5dba4d1c0152ec906ce00a81b2933f005470747d3802a1f4a4cec0152511266e00a97129333005491a4997802a584a4cac0152cb5264e00a942893230054ad1498d802a34324c3c0152935260e00a94b093030054996497f802a4c1a4bec01521e125d600a915e92df005465a46c5802a1b12486c015121925ae00a90908d6300543584029802a00a2307c0150c1d25a61bf925f12cb49342fc44af8b421ae434d87af0eca12bc48087848bcb16f42f24963a83e1b9a37fc6ff02e9257639485a90f11256e005836100a609b44ec838d077e0e244b489eb13ba088c2d28f31051a) (ReplayFast.packedGroup 6 0x372434c61710d1271eb0880dc938b04dc01449bb823e045c10d49b9937226ec551815b153d26ee0aa8157157d26e65588ae502a62b2a4d9c233035a07da4c7c9a50fa926261cc952506292616bf586e692f706cc2c54971816200a24b6c9a50b0d1e0e3c187812085259e311941a917322e48b1495d8d6214924adc6852b1922e699794308fe7387c14990348fd31c4417647d58d16119a2c1c5830f5111ce148903482c326942c640358256070c01a84730fe6058230dd0a323ce44b22f8c61b0cf20ed42b286fb117217c444087d50fd125561488953851e38c222bc1b308ae02c24a8d7db06060bdc79949499cb20bdc78c49458b62165c6014943836a24d60d88028913f14845774891815a119241ec5e30bc2084499a476b9ff65692380d7b3282515c6acc85450b52415a1dec98102450d164ec950285ab08cc981417585b20e241de40578ed608942a996c11152227c88383b5033e15c44558805109622b442287b7290e522c1a283430e024b3c04a8151029205d49ac90c91122015c41e832705a924ce21084c4926316dc47c45f98e4616dc2fc492d92ea24ae3c682b492530a8cbd94927842e447483c86cd0985249630a850528a1248e20d946c83471bec0d1491f8c2a425a48ec05f1211246e090821a922f54ec26c49158a4e060c0b6490f921e245475184ff1cf1245627384e91d05243ea768eae8323088c0c8446188c61184345858a920f18b48a990ff0e0e1c241c986a891f75b8439648f98f5a56c21d0c22306ca0e848c748c593ea100a45fc615118a1caa2b3c5ad0acd228e342827d2f66479a44ec1f329ad19063208814912f124c86248838cd6183a43fc031262644ac01893c890ef0adc13d483b803e0a02419cab7156614e455d480f860e4382239c87d111611ca05ac0b50b62165c5ee48078c8e101a286c50d100e21dc9ac41678086059a403c50d21c91fa6225800904051f8e9fe86252482553a3edc6b90f76474c88786e28f1303b435c922a8ec3003c00f816c8e7b03b448c822d27e91ce645787ed11811cd62d48b1a8df30b141c846c1901e472a31fc59f1a6e1674696459f8b52167a305c597172d181e2b38d370b4a304a2cfc5971a55159e2b385ab2d09159e60885931819155e3f089b28a7700349e841cd80aa0732265d04d0de90fb62d690f887cb03b493843dd96d62cbc1b38b30877f240442b88fd1132081a1dec56f2bfe0cd43ce889687271bc4bae43758d461a94307431d863a2d0c2a98c5a863b15142a38b4a862f079c85e41cf826e0c2c0b641cd8a1a063c0958557113a1f2c44583ec834704ac27784ca82b326e40c1852482271234a7940b597be1694655405b853e1e5c8e540138226004c02982990596004c02d892512661a743d780530d7602d448d800b06c20e241c7891d02b2422202dc9330d3a1ebc02986bb016a246c005836105320b2c1c4838f123a245c2dc90888027016c1628013124a068cb9683928347004c49282c5123e1ecc00583611262254c2d6823110b6237c350860a80270b1448f805b0016183400981a3016607340e7892d077e113c8d18395042e084c2df91f103ee1624b78914b22d1073e00583610f66254c42d88df126208c42cb82930c15073605a891b058a247c3d9805b00160d84122919b2932245c4a8892d0446218442d87650b4a067c40488df039a051c29d41a3858a247c02d81a31262466ca4c89171e6224b20d1c2c5123e43cc43088b1126a08c4491411386ea02d402d800b06c2014c08982c503460e3c1c589d7138a0c5c34e829b0072273ca4c89d083470b141ba80b500b6002c029815903460e240e787af131e284411080bf24b24a948e641cf80a60c740e79499077a263c5088a95017e49649529560877b002c1b080530d761a748f1908914190c76029831d13e2067c34e97191422563c401431d80160d84029898f053625b20e7c00b06c2014c5478a0b0d761a7484441a38016275c1cb89670f5e1a741df89f1139d0566010801301b2016c2fd86090b22450c2cf844f1f6e127a089c1a3077a05640e787b3045a002c1b083a310c21fbc02980eb0482488c08980b300e60c7413441cf91f628aa0acc1a3077a0dd405a805b0016014c12183dd039e0efc2df844f23e20e443af815913f209b4782415986ea002c1b08245045a1ecc1d191c110b61a4c46f849f0f1205641f241cf80a6002c1b08567039e271c4aa8a2b144e0e343d889f9034a472c41d88528acf002c1b0856723562a2a2b3c22d0f66002c1b0941100160d84029829324450f761de800b06c20f744b891ab13110f760058395077e256c02980eb00160d8450943bd86ea016c010801323360364a4c919b00160d841de895512e2289c11080bf033e169451987ad254e1c8c50f43bd80160e541cc8361048a090c11687b30746218442d880911be0ef44c280bf07ba27840e881470a76065c3af835e8a771e241f2c71b06290f7600583610b6e228a1dec22d0f66002c1b083bd282227c44a243bd8486485a1c9cea7001617ec010860900261f0487e867107ba441423283bf297a0e521bac2430ec10c863d9922284e702fc96c412f9bea0be46f040b5816a09140978f1d04e60bdc0ac8e6284e7090c51a41cf844e251a0acc00b0042004c1ba412f816a04bc00582450042004c14382f90606)))) (q (q (ReplayFast.packedGroup 6 0x22c009802886830df41a050538452519a4c7c5332e0911361c5844c92ff572c4bf494b8916263c4a546c58d8a194a75acffb0b72307a50bc469142d39ee89090349ce339c47b44da589e63692528ce7b14a23ad273dcfe31fce140c73d4e5b9cb6395c2728f4a9b4b13e46d24e5b89c213ec72d47d7815e1f5a826cfa71f0e141473450479e9239642828f6aa04b1f8c7e74837862a20dc18c4aef843e2bba810c19d259d407e67185b319d93f8619a95cb12d537c66f8824106612a062758a811fc10e161c28bf6a03b45a42c74999ab96266280dcf691e9211dc7b250198e1e149a809c00b1301403e94c81d0a01b5aec818496d8e1e25b2803c6b10a4d40161158b74998702ac1414a7f998629fc8c6890e9ff7173c2d68ffaa00704f4bd84ffb8b521b6a51ec7b1147a175a2cccdab1fa2106c81c40578b32015a539ca730f510c961bc83249fef011c9da4ff586960baa7f9c0cb01a200a27f4c6270d5d2dae0d78b6a85ab0e6416a83909fcb0f8caae4fdb82c605940144b6b8f5206b45b54fcd846603540914fc9a66203545924f898a0a13c47c4439f8f720e7a67dc7a319f53f1e1e884389f8b58c41af4eb7933a3ada7e0d32f09b22e1a7dfc1db13753ede24393ea9f631e743d286f49f5f06cc2c44fa386aa494a7ccd19b0ab93e5e10a80b112d53e561c1837d17a13e3e00f80ad13e514be005852f03f13e0e1b78bd09e9b0b641ab4f419b2a0a146c34f3589b210ea0d8c35d03621fa41ac4ddbad2e0a3c1428dda9e6742c49824f278c5a3bca791c1b311213c862d88c009e3b1ec48d64f1181aa2a1e5928a8696472c948988b229e1b42c40b44f0586a20e540d7914c93e744ec4f94efd850e3c12547ca8f072926564ca96589df345249718ef7802e101a779d71d0e593bc6b9197270c1d1d263a486529ddf183c536c74914d935366a68f649dc702c44ce81b507293b8677182871bd13b0e3179370928b07b47618398888b2514222480190023b82776c79f28090f5e1eb8d309dbb17f42034edb872a0e6416c835e9db300fcbe14ddd85120a4c6ee48c78c32231a76bd0b12b7d3b1e1798730918f00c44634ec3860e2a626fdce25051e3e924aac9551bf53ade4a183949d5b17cc2ff872c9d4f414c7864a198d6225ac32242d185a22862751ceed050a3d0a741d53b0abd2fa61c3837d06e22fa2221c3b30885254e4a98fb09cf30a44b404e778dce2d442a98c8a9cbf37ac72ac2931ed1393e641917318e528ce13d8a332c092f3e1c38bce8c8b19143a74cbd86fa0dc465e4e458d021aba720d3b104c138c6216849a9c57089c5674e1fac2251ea707d46128f5382e34184c09be31d1c19a4def83e2126a6f6c04b2ddd378e34087769bc302aca7c4dd3894616eca184dcd868e0bac302948e9b93154c6504dc3803e09ea6dfd4c52f8a4cf2630c62714592d1e5a38c5d18c136f63da875a82bb2d9c5dd815d16e11dce1af876f0ee536a621d88549b4b29447574d8d926a283a6c4d11303a13616b6a97109b030b641ca4d658d3a4c526afc74d131934debea90d29a37191cb934d0d8f5229d68768a7499f71a444d14cb5a06a36bc20c8fd498071e8c6014c7ba1aa58122bfc3510afe5fba638d00520b121ae34180b0806b39647b08deb1eb600d47b241a39cb23d847b58f4921a221ac0d14c118c5a28b23e9c0cb0fa52a763468a9c98071a443a34b878eea544a5b5d7dd0eed2d96b0880e096735c748a946098c1217ec3544b2fa17a028c1c6827a9467005c5194b2393ea101a577c15324312a761a7827c95371c3c8554a9986be0e5254bc4530981174e11585d2952b55ecbec8ba895275f048654a91817e2f82547c9df0eed2a3600f8104951750cc2014a89a8e6100a543c23303ed2a16aaf84d495071e8c1a5833482b307fc0ac4a818a02243a53fc90f0a0a330a53ec145005129de3408a758ede183a539d2790e92183a538c5b117a925862cb896094df14147194a6d87ea194a39ac5970e6929ae1158aa894d316a490447738ee6183a533c9b1224928de14085fd146d299627785051c55298e6df8dc909da370a530cded0ea637c252fc1eb0bba08fa52ec1f32179296e979943094af295c28085031ea5295e7a785051ef9295627f8e5e94a72c842a98b1c94a313ec27e84f71fd5293e6c58f67082a3d523a3c74b0e8e183a419cb23106529364d28a4b83661632522c519232929063a08b64947f18141784a3b8d161ea251ccea91fc928de302874e9467007c0c54a2f8f520d7c388874e913f01b444f4a2dafba1aa2053c0a7020928ae5158f8f08223e0a515c40b082e3e62206cf871f4610347ca4a298d6252da513d56b1e0d289606380c31589288e26097291b31287e7a28f410ea63cf250ed7dd0d5d286e21c851b087d285e85c9104895b028c256827a857f36f46fb8e031bc652142829179057d28567bb8e6109ee3dea509c71106565f743074a11814256da2e2c517077217124e8c9d11f0d283e10d896b2e55283610b821303f1282e1be838717e528260f481dd0435281e26885c6940b43ac2e14a0386fa0e1c5fb49f9814627e492449b781461a3c8b189b708cd27fe20a88c693f3028c48481e100d625f24f9c18b043527be31686ae93c304acb9049dd8a0a0c0ca3649d78c7621a24e8cfa108d63e6a4e7c049092a) (q (ReplayFast.packedGroup 6 0x39bc1e78feb09c2413a2dacfad1f7213e47c6435986b20d5c38995408b37181c2cd85b518494ba62768fd0a5cf06bc2c44eb58b3a3092496c2df12591b6e75a86daa5b34b64b1852db83fa4594a2652d9a826428a1d7cc7517b2327c11183af28214b3e3d187a714e5224634188909fb313a47ec52bb9ad60cf295cce1721a51a2e345910c9fbb07844e34eb383d20774ad74ea186ce599a682ceb31fba3a842768e7e99af307c05f8b1c90771a341aa883b2f4d29964d2858e878b335c67c8b0d078a3412531ca6314ca5aa470852b79e9213b47b0519992aa005c00c9198a56b171c4874273845e09ca7fdcffb2fe54ac697e94b50c1d4a9e9ba87752c614a961ca8307170d39261448e48a39b49cc8e652a3802253c294cd5a718f5456e09b94a0a1e337e4512ca2522b50d261c3837d16610cc61a483309def4cbc878445d88ba3bda94acacb0b4a2c6a0a6c2690dde053288dd02d09de3a62322c54b0a922e720a6c14d058e0aecb618e712036044cbd98800829b397c32282c727aa037c162814d0f821bb498091ed29e607bc91a97b106323674abc911b1e891916322849d05764a46bd996be8c8b05348cd82c525220aec376814d0cd219b4162864509325ecc8bc4e0f85123b92322d19b0f82123494682c70026383c1ca8d0d246a1912948c399251b3da4945c2911e714a2628a97eca50b2e745a08b75166a1ee407589e4a50742ac6ce4f9b86fa4be23bfc77f1f021e047bd4e63a5fe48c26dac7b32f3101c60c380709aff3e1c7cd846d1f4929be6bf85051b69295e5378dc480e304040384a5594ae395c52a8e629eff02a42324ed9ad463dfa69ecf671db23aea0a6c14d1a7a21ea93dcf9907313e5e10c8f96a4f302a410d486990d23b8293bc3f514ee29ca938d2ff28265b2292bc5152571494676d818a9e8f49447a3901188ee4042928cf511ebf3dec2358f5ea49b088455b524b845e089454f5249a76e3d22920d6891ea148ee9db8f4e90033a8c1488800a4734edc79b4d3da47209a21ebc3d71a7a151c2a28b9ca47319c42a14f479e9e11c47a350199ca65c2a4d1cd1b0c1e268c80c4d779b220c0c6bb52378e1e135291ad71d2f013c5e78b82f91ea548c618893ab063148be0068404a45b5b44bcf447d88fa37aa915c6e70a8a15345ad4e719ce23d22912c1052161488e23a8f5aa43b362c90cc18f1cb119166c0831503a60b8467d8644a42f485c06380c31595485e60680bf162948460f780de87ff5ca41ff453faa7614fa907c49701bd45b68b68f18a3ff0c3439851f38c624dea8f2c3a9153a1ea213cc2790569299e8ca8a670c01400e801821aa3b746c472b84fd1ea5474e3a3833687ff54ec1ff94b70c9a0cda8e8d2e31bb53c0e36a91d0913f0ccc44f83309deb40d41448f029d4f3a9c14882891de9474608182b4a39b498c3074e199c3233fa73cc0472346058c067802884ef09dc73c48d58a46235429251c98f5226c43a751c5801a5d5a8dfc747066546de8f39630a36313e427d8e62a35b1a745cd4917922e4dd28d4c1f128c1468eadf9461026a04cc4dd9248a33f1a745c6508587520e9c54e938f2bda42143d4832f18f54676aa282f0a33306ec4fa5193814603828c7c04b2df146361e980d30099462e0e9948ea21f475c8879494a30f1a743d789f0a2ff217c469916094c329846fa42ff85fe3ce2485c117121545ee1539606a2f33b948bbc2891ed145b617c8f6a85ab0ca416a478f87061e3ca4b51618d3a1b823c7c7970f1d44fe1c1869d0f1e44fc37051078d7659aa07bc0f72b4d3de609f835c9e7b3cf417f8f78a15b551417747018e02186a6a6cd4d1e913eee4c384bc926b0d641ad827512690e161d7838518e93c0604a8f009b4b36945284e37851e38da6ffcdff1f75429630290a4997f458465f90ac92ab441c202495392a60a4c4aa4dd39ba6127278fcf1f05ee39a28b0c37f2159457e30c907b8c7a41ea8a5c55d086944c61478e209cf31e3430045738ae6307a711d66d1c4537ee73c8dfaa0c7188c831512b869e0e42890c6bb0d722f1288dccdf06f2322288ac15b02ae2cd2889d6250de938262718e08a20f453c4d850fd818e0a5a87bc3f108a2183a87ad0af2329077e0f581df043543462c684da9ebb079c0ed821a98071e9c6014e17aa961572540c6b10a4e10a42954a7f8a3e145c21a46c786ea1b1c329490f94fe243c2818a80867b3d7419e8e1721a143c6343845ea1c3531c3028f24a007160c80150ddaa8a588286ac68708c942ce85994a494775754b8e46878d0e28ea778cca128a631d226bc57509ad11be80b846f1c4d1e4e3c98ef0a18b4314bd950d19eba37a2864c797238125c64ce897083833e8471081c11d29431697990b89b030c646c08314a187479c1ca47198f4e1e9438c8986a1674374a2044e789ce412a856cbef06ce2fda852c5f70d51425ebaf849aa123261c2614ff58f4a130a514d46128a9213e094884e93cb0dec4f249bd8b4226f21dfc59d077d01661d98058933f002c4cf498f8452263a492c64d2149231e20a88c6807b00f449246038c0628a2164c7b9059126be36a89ae904b03cc41247d78d1e1f5a38ac7151fe94226024951ca10f089485950738302483a838c03f26250dd61ba82c70025419e2ba84850bea119400f905b8bee136a82cc089010a) (ReplayFast.packedGroup 6 0xfcc86052ad8f424ab29fbd24b2d814bde9db8e06a5730f4cb494f97842a086497b4df98e8e3e5a524cdf9149206a495195bf063124b6170892c9bf31ab46fc8a4903525a4c1e9849b0d0627ec52481a92d260c64021946104d236dc7c14df98d5a06a46afc49125f1333e62d8ccf237a3562524cdf90aba06a43568013214a0c6415b81652572033c9728a491abe48c295ccdf903524294b6a855d0d5a004c9fb862f09221084958926f257248c29fbc6ad03524be6179844c9cc70a3c7034e51ae061e74852862704ca512ca9d8e629bf306a43568e510aba37e400996f7019e1ac416583190026266c4844df9835239440fe816320ee1ab4b7b801305964be47188df904d210bc24d52f98f8e1ab42ae82cb035239440fe81632dee004c7c18f0f054e4a22728c6ad214a125c245855d0352004c18c831105962f460f2816327e2266c17892f904ea39420d4c1a9228a2f4296dc38717b12f4635692db07a610b42178495092218bc0d4855900264fdc13482cb04ae0a8c12c90a50d52210c3a797dd038a177c78a940517a2211aa02c99d03f54b6e0d4855909b9455ea17848f2daa1a1405192e513f64b54857915689bb1ab42348409214a13740b5876122d208dc2e0915125b6011c0b681371e2a41bc91d9239283e0da296dd2db22ca3c54a2a92391bb20da226ec6ad214a137420490a508d21a4c180940524720e1449d890f13ce1352a02c5910b760ebc26a8d9c89bb11a420482370b8207e426e81ad121e0c041b4923883531ab446481a8a7eb02fc5ef53c9a9de086497a530f9e1e126a826c25512552236007888c9ef345ec3d44f0fa2c602bcbd9932f2dea00a41f992f29bf30a8c12b8970835306a4356844d88d2102492441a9835211340b54bbd8d0627ea226c6ad03523c5485294f5177a513409b844d0f8e1574659874d18c24fd2226c2b7089a4b949374bbd826e05ac2ae816d03b207942df93f10312086c9e4960a83531ab40d488c9892a18bca1441c585da3de417541a980261ab4a198df90aba06a42968693056e0c045de83871f4241342d88ca0835307f406b8f0f046a523485281f90f3e06a40d7899d09b623220e0c1c5038113760fc81a9035e13726fcc30128661ab42ae84970a5a1a4c15b930f177a0e1c8268df9017e2b92987c50b0d5a125c23485bf046a429498784db03452ef65ef8be1280a2ef2a19d43306021b9c52a92cea86716442968301208e3bc2a14d44b1f05507eacc941da0ea3d4a7cbcf970669506e8698a132a7543d671490f504d1503ea2a8f828a43148410d540b90761ea2a02c6bb2cd6492e115924aa7ef10b49fac26927df09541654f83a7de211a49dc93b1f0631a29f9c0c3157d37a6a368de885670accad35279855a0b2a824c89124f241229f8c2552a752a369158a8d16a94fbe14782851bad4f5e13182652aa54ade95b8f6aa7a304ac0948f2aa79315741f78e16a77f1b9c9dad6371ec50bfe17f8f6aa76719bc9d5c62f087d4ea653b835ca73b098413453938e8e264a931c2652a7538ce50f86e69c5310e49c882689b8b371471984f11c513abe10b926297a31b9c0b583852b322f442db837f21063aba62ec4bd097e1e8462e5125a24a465415a538f87e21b4425e41ab835602c24b6c5ff12d946de8db90a2a08b411428184e91d214e0e81e87532071415e4ea8fab930e13026e0c4e509fa3eaa1e1c03b006e37020e2c1c507852f6e822902909e23a525e8cbdb165a263c5e850459d3640bc275903c9d4b3a9482b84f120894cf6a0e81af2679409eb9490af0ae53e2e09c895c945740c481b84e9204d0c8e51583231f154d660f181d722754d260089538a68b176c3e350038a2e145480150c193aa130a827d04f0dcd3bf677e8e20a1771d040bc90c0975b2eb42a7855117393e1ea3093e1200d2a5e01489d5152d3c7e3f18f869a3720fc0fa4c5f842617a262ec2130bcd2d2e2998ab2968f346cb884539968e317429c8b4a98bb2d1c62e8c5e838f01a408241c5838a071c6e04e5182ca1ac498342f59e3e0bf417a8e50a11f1e5c8dc4dc9846a267a6a9c5971aa52d1611285d8951b372437347398e72174229cc5390aa62d123acc7b70eb105be84790bb151a05ba141d3030505330e0fd916519854d06647982518fd43d687a84388b374c1c8e24573a3f2432c9c845678ace166c2b9533da2d250742ff8160a66f144c26c53358a264652999c217042607d26a0cd41163633ac33e8d509ad702a46b54d9bac2e4ccc20b841d1b354cce7e984191b594cc6890966a93ab03f44ea4fd780ce130a6d8d0411fae106c6d8532d845e6062995c301289a3c52993c4c301fa412298dd5452f4d4c4e1fc8748a60f07940ec821aa60b1c4cbef52fba83235ac8da94608dbb1ed436e52f983b2059410d92f781621ac2975cfd3205613b482052cf96aa31d41a28ca0a09f14cc2a68b569f2740c481b84ff1f9d16d67c985b487bb0f742a68bf08e6b1cd45754fef98422fdc565867d18313fae28992368b472f6464485a3193d3f9e04095209fb3189431186191fdd3eb63879168879f57acaae43c987920f3a303d46108c9139e2cb8c9e87930f2427384ff1fb1139e1e484e71fcd15ce2b385730c0d3e4e7d684f309ea3e4a7d6cfb309fe3e2a737c79f259d30968658ba486b3504cb188358879f))) (q (ReplayFast.packedGroup 6 0x38e32480e2a08b302466e8f311a3d2f6e8228bdaa9371814881548980da062aa43c6a12a2d521623587e2969b08ac1188b4ca8e71a8416391aca8cf5b540b054658d62587276ec0f501f23b74be354638aba589c2b054518a2e47daa22c3b300aa5592129c63d04a55106651869b1911404e0f89013260d50f626f84f5205d3db63ca87569e6b3cd418a4e5b9cb63db2704d7d31c1150ee4d88404a867159c7fc4585815a16143d4541f812a112a277ce591e9213bc7b0541baa96434a7fcd0391b565a847fc541580de109c1345405b03648ea29ec2c70a7a0ae4a3553bfaaee0c629d4c42d2df54d6e79d8f4509da3cda99ec24100de00a2989cffd1b5e5a8481f4f0b85123c2a987c6312ed14c1600593a89bbb1814a2645858b0a1192087c10f1ae6106c6ee52f986121dca967cc7922e632c27c9ce6f0a55322e6cd935b07cd29c67c98a71191549c61618398a1fb09f42fe9508a0c747e415a8f032c293c4e15c97b298231e8c3ce8c10947f0d1c51f958c8ee34cbc8b182810ee2161a040c65b01013a3635090fc9bbb37747894a6b848e516483147df8ffa226490187df2ab91fee3fd8a6a960f1fec7468227160d051610c814513a9493610f924ca4df5ecc69c4ddf8512377a380d12d0e02428a912d3d526653a363fd8a6b16f5285e50b96be94831cfc52047f590e61fd223bc47708da3a320acd2c102b1455e06f81e9138d44f689986ad2bb20e6287ad1e722dd3e561c38f94a03f407c2d68cdf0b52407a868c229045a2ac23a5cfd90e9529ae1178a6aa183122c9144d4f8b42353a7eec0df008e3f7283dc4610b11415e04f81049a0b4a8cadf474b9a0a41ec71e46d38e961b4a598cf9d1661413621084bea03b16745664fb38f5a1e1253ec99d14f92996756937b14c93ea69ba825d2b71066e116819b02193e4e2d685b917bd3cf69da82ff0dcd3b8e7718ca10b66322a771c5ad0b523222053c2af014d201e40384369cdb3ecc7d484f11cd93ad6be583189d5f3c3c3888f14825704ac27590c69cf31f84003807c9ca30994131843e9b7f5184912816892e307f483b816312e1139e27385a90b3a32aa6d2c04b2d2517c623885f08f131ebc3c441cd89ca073267ed0b924e133ee09a977e997f1b449894a798d024c124d7c7b3227909e607d82788d13040c4d742b38d120aca4e2c2451389299e00982c714f1294600b8ee2945336947494a23934a4072509c5f71b7d283e2048a228b8b08542e249f78f4e33ea297c2330a5d27ae1208a0e8be313a42f8494b848a284a49dc37913d524d6a0a85a91d69232617f923889cf139c650483f9f26409226ed391087906a635688c9107e06a4356801309ba0c641888137126a429449d848f2346011c73c81d5010a299a49dc49b14521a0cb4984cd011210fa49ac1a909ba0c643568013126a468c73c81e103aa02144fa8436926b1ab40d4883f09ba24d424d868305960c6418880132d265184044843f0c4e19ac132893b2b9e56e417094552dd60ad410b894a926b20fc356849b0d060c6418881370352004cb7b8a5119fa1c5c4fb893b1269294641f86ad06320c4409b8013261e3e0a49dc627110515c61f98a9689bb06a441f86ad08d2102426e9133056e24ec972857102d60c045468a51204915c68998469291a035c3ce8cbf25fe3cf437390250b6a15c41b88c6c92771ab40d4883f09ba0adc899849b0d065ecc49d816b060237265468dda927708d483b81fd21621d842668935a0b210fa26ec1a9107e1ab449a848f12761784aec85e309ba1e7c3ce92a3214a083c10890d10a4d24ee49d8a8d197e011c180493b9e7a1b9c7c992ce926b0b2c0d4883f0d5a11a4204801309361a0c6e485e12bb2178c26e879f0f3a05ac2668211107a4fc42938301087e48e41fb81ff011224d449d4dc988d237245468ba5197e0c0478a96ff27e2003c0b58ce5296a53d26e4cf931e7a4092514d703046a49bc3cf8a292461351e5cf8d43068a351a528d3b714a133b699e85f722d133a66748cef303233b265fca8d17a30c04a158f14907f1ab424892f9107d299e11a843f086e189c72889f520ae201a41fca67209a021404482670d5a06a441f93bf122b0c0484d8f14907f42948998497291a08d42df8cbf1b921e7c41f85f522de24548cb8ba51bb5299e0d486ad0922122c16590af21820c64188813714ce57640b491c5214a010c21f84370c4e0994266880728964fc47574a67a1820b2c533808904ce0c4418c86ad091642bc24b84910352004cb6a90a52bba2f44b494a6783521ab424890c109160b2c8578013087e10dc33582650c4e42943e384cd1086573ca258a6728363abe3008eaf24614306165904d04ce1ab424590af092206a423484092daa4294aee93f11e1e4922826c6ad092206a421f8627197d3c3e18094f51e2932fe24b942887bb0f7465f4a4994ee4bfa514d6f7131a06140679404835306a452491450ab21ab400982cb1e1e4304342944b054613341e891571452413424d80af22c6279c67292f3085209a2826c55909164132514cd81134228a2860c0130d5a06a45248559228a0b2c7878f8323460c62826c3192d26010c87a4f0fa14a08dc2e091512dee5fe43ce87a121561e34826868528963c3c26683d10936033cb86905900524c0c0368438a09b5bf4826923087e7) (q (ReplayFast.packedGroup 6 0x1aec14e87af23aa175208cd17323c230cc42c86bb238d02ae342827f28c202ac234925301160b0c08c950903a605ac1cc8f950602103491c40f3857208cc34292e501e6068c66186ad05071a148cb9664834703cc97282330d0a090c35692e324a6569c0078017071a5994bd289e281e7267c04596ef01e6068c35692e30b824bc4abd41a38b7a228a079c08b133e08cc342855b0506068c97180f304fa02bc9819229214a51424cfc00f25c50a0e119801701ea061c14141a38116156c97282332902068c28b96311442267c188935494431a1494c41a381165bbc2ad850b046652043428a210d5a11a492995a7071a5e940d14a218116090c4ce96ef0ab6099c972823329021a1466185c308d2465c10d8bd10a36460c8028a21051e10328c1cf1f0fc6398a7fdc243265e49a47d74fd7801e5bc236bc7af230519fe33f86d69fa749bc24e4fb7871e53421bbc5270a4a1934201419184520ddcb5681909af718bc7db4cd986c207f450149559e16410a4a8c031007635ea41cd14705951b4636887b70f723362368cd230f7e3372312c6190c4a3f4a1fecffb0db50fe68578fd70da2130407e84bd07fa451c9c785fd0be656a41fc962f0be60f7c24e43f98bfa17cc35485f3271e0f7c36884bd271e451c1fe864d07261bc4b1786d1097a42bc9c7914707fa0fe42608217042603f4ad18fd7058a17cc2fe85ff0c9a56a424d959d170a164439688392b5a16fc4aa95af03e20d2c1c6843b12a23bc2ad7d2c503e956b62e390eb072a3f0aad4d0db0d5e5afa5e9cadf017e2f4aad2d2c50631444e3e09112ab471b448a384c1215e084cace915d2b4344cc165559d8da212f41fc938f0abd3f5e36885fd2f663f5a9ecc3bb1d494f0e020811d2e9d103e18a81d326e90ec620793c327b20ec2ac7c0412e99562681485132061561e2dc85ad180955f631393a70ce555eea1880a3093555de3b285971e3955ce10b821303ed52ce6f581c31cb152b6869894b2a75418e3859450880347e4781840120c550763588f928d8b1a943628374a5d31e94a5d94b29b4f106c6d35075805227d435894ad29d13dbe7b7941d1ef93dbe83a92e91edd41d683a84e91e95182e2d6860aaad7466c2b04c618efe3d1479f877d1e851ba63d087a70dd23182634c38306e20df46345563835a5bf4ab15569897a0acc25f5565854609a2ab1d0dd06bd546ea8d849c9fa3085463d45218a421ea26d5d0391b56248c7e85561811610faa7cd545233a53e41949610836706cc26d52738016250c93945ef85e617bc1805555a6724922aa9c3010dcd553eb498f94a4473da49118deaaa97169ca2451838d761a748c15541843e574a199c307066554e62d99640867354c413a82d90f4e1e9419c54778c1e25d413c533f8876344a792c6fb28ed33c63de8741267e1ffa1a4c1ef23450c8689983210f8258b450593a1058e289490785e9043a1644377939f06922e3c6898cdd181226bc0aa900e86930b1c5128a6086430b1c3e0962d0bd2084c89986ef27424ec41a49367273e1dac6cd8bfb295e01949a484c10576023479280430876485c9da8b2118b60c846785535ac5a172a5fdc76b29b6366a1a4c3490aaa2fea759c53b1d66037a993d327283154ce7378522aa63007c0078275125554963189468aa4723848fc55218c5219caa8ec1ef2285545e0228065084a023244dc62f269d143e31584232ed10076312801d02ae4eda048c89b041a024428748119022545624b8cae9237124435641198232246aa89ca732875435686a801f2f61543e29697971749395e72b95931e9553e6014825b05e10436116810ca45f150c43d4e8f974a39f62ae8f629ceb0f641ed85f3245d11de5c98cf91a622c548e88cde88e33a3c23b8e7d08e239d2a7bc257059553c616594ef855209a2a76cae51862327c651829b18d553aea28821a9c130ffc98b49cb9c12272a7f1c7e31fc553a629485250f3e1e8c2c697b0a9a7098c7814115844202fc08a54d1871206eaa66c315072d3bae1438eeaa98f42ac1e44445888a48eaa62c1650099351e33e8d46a58f3e5450f508183fe4cbc9634c5fa102317aa5bc2270f111b2e36595cea5ef07bc76b52d384ca0532968c2290a8258e2874c0eb0d761fc262fc55907de43a462f84c2a3a3089c03c85550f724b4cb835123849254ea840c3ef204b1e843d385592a65404e227849b25524e3c1e889a4a00b48e414792f6900f201c21f4fcfa0261ea27e1d1d112a517c631e85f09ef30f5c7b14dc7871e0c626dcd2d11ef1338e6dc82891b8d27f64fe925e846308c46718229173108c611890049ea7188c3128f5297a30bcc5e84f759f9e3f0c812478b8f661e2a47dc62911f53d3e8408f4f1ede13847ba5035a24640d2360c0eb0d8152d625e84c304324122a58c30721350abe15789f8a95707c4a5c5489962602fc6044fd7ab4e13027e5c51b291138469c88fd704c1051610b81449c133f2c7048e10969b2d345ad822918ed41b606a91a28d1b09fc13d868d20d9404e346827e9fb308cc0fd816302ca404a6cacd310aaa2e4a6c9cfd91b2a4edc6c945c98b92159c7d05383a70640c217dc0d505f55196b6a944b26093afe1fb94649b273afcb478d9285f708cc17d4bfb86fa0e1c5fd54a5880615642034721adaa18bc304944b0ee5192654e87210f51) (ReplayFast.packedGroup 6 0x486ca4c85b9189926b603d8adb188a316c4abd1d1168522ee5d39791183d1f7e045918c80f70ae403d476384663f6c4df8313088f5514014407b888e458c1638c590f7a2d0c1148c5b1b7a46ec32c865721de0e9443088b100f6540c62b407ba2c60b1c62c87bd168608a41d2885d081226b4083823b0d3a0df43b191ef0bc61e84296855918a61f7c03d84210d725dac62747638b2216eca088c5480f708a41d2885d11321ff442c85410e7e4b440bd92032aba22ec38e895700aa1d8c03d50ef9b7a313491e8c571686458c62d82c718b21ef4114869f074a4e5c42e86b30d72226462790ef1fca5daa926c31d24cd46ee5a1916318b60b1c62c91bb18ae0c747f351bb9b7a316c5a19163058e31643de8229074a217442f88eb11a65c248dd90eea47b316c5a19163058e31643de8229074a218445895029b7b2d0c8b18c5b058e3164622865b0aaa3f9a223d163168608a41638c590caa26bc34e837d10ba597c47587990d661ae46278c5b1b7a111c2aa8c44a043328c3928d5886d70dac810522d8d3a46e28b1c2c322c5111e07c82c718b21ed426197bb07c6111c629516385723102877d0ef18be0ae462750ef8572314a74fc5592645088e3dc93e904453a7615582ca9c8f458c24f43bb9d3a0eec74f8e9a9b770a4c6714a6ba1ce29aa632c42f29c5307651a83031c8e0a1c6dd417f98ea2b946518b5502fe31921a1d0ef0686067460e4ea5a7920b2a74ec3bb1d4a3a6c2748e9ca43b5b1401893aea3c32b946518c752db632428eacdeb2bf60a4c1a394551ed147361fc93852ffd373e6e7847b1da5300620e952c961b2c3405f8c00a38f07547ed81e113e946be90e8f62a2ab455405193df2aca09fa8aad1552f024f7c39880a3291e09fcaef82b92c1d4556bc087090e0e46bc8aa88fa847308ec11c87c6a35f1024bc0873105e64f7c051948f04fe577c15c80df230711a49244f319aa233bc7988c20926b24d42d285b728bd419e6048cc71a4a2c4c91e8c4a8a0314048334beb817e2faa8bac65b18fd45ce113924e8fe31ae43f8515784524a1a082d39b020a5e9253ac7a314e9445610f9556a1ef06f40b590f72af21cc474d50f7837a43dc5c9911516a143de0a9815519113f863ca87549c3300441718fe0975b2eb470c46a78a261a9a7d5d0f71f55446e9c890cb2329404697c83949ebf40447af50e1a5e65eccab450b589125d32833c4ff1d353ef63158870968f54f45a34e039c060a3c1498fbc9c0738ec1488e02a0970dfc59642438d92090cbff478b8b4a1d9442d88df0d3a1e2a7e7c04b008e128a789cf130f0d0cc610a83309e4b34dc99e42b385663f3a5f1c3951a712cc640d88cb1e492b0e5f1895694130c0c5044449876a025422440f781ee2b0c5984d19890a3462802c7410eb13f5e03292c49fa34d240b44025804a00640b189e29f9b275425f4f898e82510a7c3c60508c9135e28984d7003e5d8a478cf8922e91ce6b7688f12a9113ae3dd873887774f641dd850309d6412a111c223012d296e50889bb22ad19068b197b32f12296a1d9c3b30c8139267248e988b3f16b42cf4f75abda47927b6d4970d3a1ebc8d74f338d760a82789c7911ed93a3631d84110cc139e69a785f3270d364e24994f29a33419c438800f00224382054c0a913aa118a504c03b12ce4d7c73c881c83d307a4a288a08998711a4a39440d804210321f9c60507e531de0109476876f0edc9d64c2d842e3f425a3c6172c510a761c38e8c8037006c14e421d8f3a08720e6c41303992c1e13392d294a32c1c3fdc5cf0ff5284e112924c814f019c053499f81163f32412c08b10491b3e342919684f31b3c13c4087858e021a4cac7a324ad24b60078a509223091449648a3aece3e1a441d289153520ee179932a8fa74a941cc45c588f6446a298c00b2399115e11987d2881b005c22b43f38c1a284a15ec5590b890a7600683f285071bbc5a342438c8e48b210ec7a51075048e1638087216a1aa2090c3ff25810466337888281ef087c1108223155102aeb8691631fae5152043c6850156021c11d811901ee1ab4b3297928233022c133808701561ab4899811928965b5499197930a6242843cf87a10b762444ade8bfb170a282c7cf41198d0a03dc043823b0156520489985311e662622043d44b0156520408c82670d0a048c07b808702420ae4929958d276a45b437381d3071a3c32091c0ab0232520409182671e79048e055862f0bee046404586850d5a11a4a4082f3024608cc06a930b0b7e0c642a1916f1ee9048e08c9481010e5a4a08cc68501ee1ab423480ab2902041c08c82f3043a512c2f9862f0c4e10fc6cd8fcd0246282c6c98db7054622cc00b980d04c1087634282c30232520415c827f24a6003c00f838d02d2262208cc6ad0d0a03dc08c8fcd24e1068e5d28f6282330ae4342811904fe005c4fd96d52739046635680ab29021a144fd944b275618bc6cd91971f9a048c50581190b220ae413f888d060226147274123857a08e49728122823303cc34291971f9a090c4ca8d9b02323c4c24d41199376242c1a9934081570ae405540f3ae1a5aca055c6ad2f664b94a25862f09361a1413f800f289618bcad392532daa1ab44fd92e501e614b4a40826b0b2251840558d190506087411c826903a626241248f9517a24b3c08c8c2d18ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaec37986ed058a19b433886ef0cd20b1c009908915de427c242800f04865db4bff85190ac23434159915117c50c1601d83048b07220c54d97b102c214542c1430592ce20743fc881711160c0c18285a52199363e19587a89ad73e5497f8c688237538c020962f2a02046c89d4d4d865e086a6a1c9a50f51096e023825b0312434cb0889c49883288ca1046218c425952303c6072942007c5a39544984b028c96a47338e1a0c2439941cd9ee23d5c6c781cd1cc13076a598f648da71b4c63b4b47854a09ea52fc52d1849286e29696b70a8525d626b8b068df3424cb8046ab822e115a029c29900a625d2303c2a72bd9135e3389376899710bcb66445f80c24b1217cc1a90ac102a67be82f91e350176aa68398802b132c1638d7b002a0174b9b958f1a9a3de200ac05d058e132cac786eb002610a499380a9035e117c652845b0986084c0fb80151fb64cbc37c445f8d060b1c37584630996563c2149327015201746b582c5001e117c6bd89ef00261bc426b82110aba007c00b800f110637cc4bd44d7835e14b42048361058e07dc2ae9003265e3534bd282f31ede1aac91d445fa18a1f04b97845e81530b1c2658429218a017434186eb00260b140548213047e130c3e0845f9b82117a054c0850d0602247918395085243149d08b47170e4cbc0a180a929d501762658683058e004ca4884d70c0e10a4862805d058a02241cc83951db6297c1af82df20b202a47c785590b99017637584cb0c0e10a40f58b470aea52f40f8852d0b2235ec34189ef08120b1450d82f3183a0b1cac7805d1bd13076163958f00ba298a50dcd9d26723bc2303c4d70d06132c6bd8fe927624e843758607086a02240f5915d03e20b1cac7868313de004c37883930576098cbd98a1b1ec630745464a1b83d607c4341838d062a286c19682db0152077a50dc74f26360fbc6b546078d060b1c4f78d7b0996563c20485cb0b9a15d4899839905e60aecbd987d30876485c6f444d789961a0c375879d0af65eb47bf84c3085254d42e144cb9af61a0c3578fe927624e844f786eb06c210e421f86f1058a181c2c8949109ae286c1c9875f0af645341a585cb03e20e3416394a71b3a31d486884ca9437053428c8a450e9e12dc620821b03be4152303cd7b0d063fa421c86eb27420b14378843f13de181c50d91ed0ab20e641ca83151b020d2c8e44a1b8d0635ec7f4843f28c60b1c6bd86831fd210e430386f1058a10fc29689ef06c2243c2ae83ef0a323bdc1c882f31b561aae80f96671a5a350c58e8ccb01861aaa303cd7b0d063fa421c93a1058a10fc9ae8de10c0e47b40f1855d14360fbc6b5821a8c0f1a0c1ca932f0c0d37863419079112237843e94dcf9af61a0c7f48439087e4e9462296229b83450ca5e85e10ab23f041ca4b47a96a5062513d0592709017686282c72b1e099c36c84411dc20a1c77f8f07144e098c6e08eb911862d1c02e87cb2d9622926e0c2630c4a1b6476595950cbd36f66de8c050b6e343a6dec5a91e4136e6314971d0c1d2d7e2108b5e98b7314c9624c598dde1ab262bc5bd035e08dc0fb4c55a7be54ca629c06100be435a627c1ed234531363878fad22de14542bb87a8988b0b1c9c6848f297a037a620c32f029930ee6e78ec48127024c7804c398d3a1a846464bcfa4622f3a618ce691b8239b25e3d40f1bf52e9e93284d4968706b41c581f895df4de45834adb91ca412419e4a438ffe576ca4a4a3786fa31d24dfca371b71255e67b8cd3161203b43d987f186fa48823acce73082239fa258c1f12289107e14c807a87d345fc48c431d863a2e9c03d8adb083e03b41f4441f80f62b6c1168c5b0f720c749268c57083e0e9442e88eb11321ff45a186d90812313c62f8c530a824b44aae970924061854853900a87d301ec18e924d18ae1f0462d87b915b60fa44f2852d2c5a2f1a1f4c07b15b608b462d87b9063a493462b841f074a218444487ef10ba23ac5a186d908121d6435986c9189e03b44898111096201dc03a83e3204a314c39f817b25a25c2404883e90c2a4ef23acc31d249a315c3e0841f0ce21bd4349924d18ae0df403d8adb045a316c3dc83a510c21d645e389e5017e44244f880ed0b723154627949918991d6618e924d18ae1f0403d8adb045a52f48a88c55137a313218ec31d00f60b2a18ecc591686255c62b807b15b60c748ec8bc6863b1fc462c8b4312ae315c03d8adb063a5c0445788d3115a23ac20f8c5b071e1a74a4b87990eb21c6c0d48f688fe331645a1895718ae01ec56d831d2e0222bc46988ab11be1fc4618495798b61ed403d8adb228a255c6279143137e30c45218c4d29e6030c6f54a438f8a316ca4c915118aa2bbc5e349578f8a01ec56d822718b61ed407686b9040231348a88a428fe3566c3c7441f98b601ec56d8c45083e313c0768b4312ae1fc462c4a43a55e2f1a4d6c9f50fed107e6228c5b083e15545a1441f935a30ec62c8c5b188a315c03d8adb045e2d0c2b08079083e0f8c6208a4318a64b0461c4c4180f62b6c32d822f287d30ee4d68c57058a01ec56d8c5b0f6e4c8445a886321e631025d3c2c5188126b64d68c5912af316c1628c4100f62b6c4ab8c44935b31144d68c4118b6196c3da89bf18624584acd88d1227e23ac7f049bf8f8a01ec56d9703228a2f1c1c48221187602fc8c3869d18aa) (ReplayFast.packedGroup 6 0x4ecc21f81612e6e12448ae82130f82287415d8d7b2eda25140d34161a2660c4c16586cb062605f489982cb215e004c9ee89f7123617842f194b926fa1e7c3ce820f04261ab4a2596d5072a058405883d3224a0d7cb18900693ef06a4189c0ff011610fcbc98491195d03fe34986ef18b244ccaec80ff01164c8cbc9823b0f3e164424884970b7610dcb2c866b164642949ee852722de136cb18805d06263c547ca8c8f075d03fe62c95d922661bbc313944b0d52210c34189f7092216ec16589bf215e03fc13382170426086440393dd0bd206a43cf83951f8a149a4fbc6ef0c4e1aa4a2591330bc6084c4dfc2cb04ca18024a2d1950a3a446a488ca6d1cde3432339d2370e1e3bba291d2950b6e4072218c2430ce5091629196fb085a18ac1f0936d019a10c4024906d023e045cbc98265062a0914aa280291d7e068a291c523122218ac75a49118c565bec2168523048606a40098049122211cc7cf44e3a87a40a4271903c92235a4c1f0936d20ca01242a681e102c6075406790748a47004cb7d842d009218ac6c9950115de2cdc4df90bd2e762444899866b02c224d4818969d085a108c3159631174a27dc2914911a17a540459a826512561e944a2839512220c524dfc243166e01241c78b350f1a3d746c996fb085a52e41c681ed15de540400984230c564df433581610f8e0c54009804926da58c4067895d12d626fc8bc4b37adf610b4211801f27aa4a8ca3d95d9062a04ec0a1852503452cd612182ca95df012485a4a41a54642f4495474394822da43a18bb0958f0c147bd4557a6be2074003855694eb090ca904979a7ba25de37586f11e4d244e11a8b4291030d1ca4780a31b9a18145a382ef2a0e42b4008818113760c5a43ac7291d3521ce2dc900f24bd20d621395208fa30dd400a47699c8a0e4a355c4890092029403786510482532c06e86ab133a047c76e82b913d51afe0e080808b034de4a828319234a50dc2f985f50bee3ec415d82690b0248c413092ff002e39aa2c0c319286e42dc8d285f50b0210bcc068311058e0aec134827d06523f7469c45818ac2466cb66456daa760974a56454da34a57645d244b39f7e06047f9424b8b522e4a02dc19d04da016a0d3c24304d102060d38bf5166a305c0408c0f131e30320d3cc170102303c59a81a717aa0b0c5638227058a30543da95e91819069ebc184b3182e0204607873f0f6a069c8a282b707122f0c5f686bb01d609b414f88350ece1e6a0d3c081181e305c59a8541166e304a040c081058e2b1c0d38bfd182e092c5fa91d1166902061258bf5182e2cd43dc8229074a069c5fe855501023052125c24b2f0512ce1628c148497069c5fe8c17166a0b1460a90e915dd069e60b81a71826092c5fa83451669092e162824a87cb160486a424b966a305460b81a718261afc5638553166d069eba386bf182e2fd47ce87b9166a0e9442e87fd10ea069cab68be522ae153460641a78d7e2b1c62f8c0b01da2fd460b8b350f7221d40cd80b30ed25604109820f1f3a0e9442c911710c22224431855912f20f8c43982bb17861b0c8b383e5096602dc05e824904d609b422080b120b20494beb8be50e8205e4125879b0fb21f442b681a690e715643b4958104223b2410787c117ea1afc7ce8c170f722cd41d28859222e21744228c5f18162b1c4bb887290eb15643b4958104223b2410787c117ea1afc7ce8c170f722cd41d28859222e21744228c5f18162b1c4bb807310e7090c15d843f17860f94135826d17da21cc7d8862f14e921ce60b835f06ba0b34ab38edb17c91da65fa86bf1f3a305c3dc83a510be234c4308889158e317c60580ed0a1625e460a89130d72475c8fd91cf292a1fc433c86570cb20f8c9b280952ada21d44398be5110222dc3b48cf08d7f1afc6098b35182e0d141618bf48d7f2cd41638c151d3e1f1435f8bf492272b1c60a87bd1226302a62dc7972d352cde8e18aee8d7f08a460b967310ba23ac59b8bfd0cb61afa59bcc17181a15344c78c0f160f15647b147578f5e23444758f130eae23fc3cc94e691a31ebc46888fd23091afe35f8c0c95df0adc5e14a978ea600ec181896724d6206c2f688cb270113a6274945c934702fc59b491d80be01842cd48978d3a3212336c0d7019e19b2338d11d08c1019e03390568cdb386401446699aea0a446b34377a9c6117c48e92c4848719a4336867104860b1c00988970a862e1432287c10bd2178410882130b762c1c376909f090a268c00680110982181426d83768c8b59443228d94912f2a5c5838671112e090c37787f2952f2c1c15d866d0ce2090c37783d928d2127cbd9921292eb0b1c0098a968cd311a44ba44d798b64e2a121c243160d0ace018968a848719b43388669058e004c37686f315de427c00882b309ae48d412144d7a2a21582159d7b1153614546a142438ce2090c6f98de10cda19c426b909f0022003c577848521120aec37986ed058a42dc3778669058e004c1598d0d13ee26240e98e099f2a3ce2159d7a704f60aca6f9ce090abd3786338855e97c75afc4c48dfa89af135c33882bb0dde5bec948849e848719b43389469048642dc16286ed0de60aec5f184d69b830c541c697a697c719b43778669058e004c24f84512f66183c6dc8711062a34e43fcc2c700260e4453a94ce85670c541cc8d388487)) (q (ReplayFast.packedGroup 6 0x2e4c20487af16ea0df45ce86450e46196c46888eb0eaa1e543cc86df0f0d0f5e1628a3117322dd45c983d70b52514a518cb75173a0b1c55682bb250a0b1c556822d297a47b45c98b970b220df43918a30850f0a1c6c34bf1a76a2fc26afc26b170d1f9e1498dea81271f9c04948718ab202c2327c62f1c8a0e4c37886eb058a0aec327862f1c8a4e24a1b8871001a09841958f27062a533a6a9c6ad0de21bac31782c5057650dc438936d001a003c02292e3034e1abc9d093b10d0209844a5872d062a350ea678f828d7f07f435f4d3b8146583a334c66905260a3c6cb4d0f8c46187c8214cfb9ec613ec72c4cf19cb20bf47a14c5380823094a418c530959338e34294d904f9323e2d491aa991708dc2e09164991308b41138b7c98f31c8c5c94c598812322a628cf851b551b6e2d986da988b239487d833c987f5ee45c38464982f08fc10d4c158f462a0c19a830722b5179e3e2823d2342179a0b7d60b02dd304e8ed8f62947328e47548e8109fa3fc2376c6ed1b71303e01f80371c0d303601f80371c19302e86296be97fb171c24d405ba22e212c02d4bad975a3d8a5fad3c31022123c9f6969f112a48343778dcf188a2fd45fe8a2919f2343c2d6949d1b552ff6247920d188a4f0c6e7856097eb123c9f586270be610246cd8d992eaa54247ae8caf01bd2fb627d87e297cb028ca41906d1fed2f561168a30819354ec79295b48127041c04980c8978f035c0264a318f665e1c5184bc3846e17040fc4bb19e8a3cfc1828f3a974f12f47e681370e3114368628d38895b002c8b880a303aa07844e28029095a0a9485844df89be1432598c31916612e7e75a873096d33a9c4a9849329c92cc650f955288a311447dd477bad2605aa3bccb3112cd19866ff82911c6d18e63568dfa8c6f348c60491d91a4911f623e8f688bd720643e785eb0cc21dec3bc86370c7249fa5b2c42d14eb3ab453a4ac78c8e10c2325c64b0cfd296e108821920fa3c3250ecd531aad28463138430922b0cac8b549038d721aec03d9121187e4644628483ba7e602023b1cb851ec51c4eb638f628b47099ca97459f8e62566474d4581a94e0c54373452f95622ea45bc91cf173d145ea97924883af075c0f1821a883f17f42fa843087c3453ca6043b9839a3dda15ecdbb19c60a1c72541dd9776349403c8b2883173f6c0fb40e19206162206dcac71ee101ae6518c7916ba263c654402b81b6012484e802b2a0a0772015c02b26de012418c8311286e469426581ef03c217dc070858100d65394733859f1ed2037404f800b1a7609a4a7c85e70f3a4bfa035c31903aa002c08b80cb13761d8c035826881b700ac9b7804903da079c50e821926da541484e85f703ba0e3418a954505e20c541948268805701240c580db18ca00aa0c5c11d005505063d4834b294100ae0158049213a0502015c0492326037c08e811f005649140c585592286179c3ce909d2d2653f4afe93cd24a22d92015c2f3031603849b7802b020e50ca0eec049028207740f0946f2f4a04cc08b8fdc83bb0504070936d0bee062c02481dd057a136c00f80190a5e037215ec0e126da17d48819245031605040ee8a0d209a0c045ed8c89193e324415e932483bb0504070936d0bea17dc9be818b0092076c0f38a1d043253ac5ed81dd267224bc15ecc9f0b4232220a0c18b01c24dbc015814102d6037c0838bdb2672168c7fc4141a6da17dc5d384db0a2e4f3c0a089ba831703840c585ca83bb539420f946a83170124015936f213a42340c594e503e607747518f0b0d4255e20f4d5991ed507760f781f30631062e0f981ef0602041c1639313063230e2070c04901c20f842fd818b0b7a07740f480cb13761ac42ae41e981c201240f4821914b507a657780e1031607cc0f78049213a433ca729413063207a4846936f1ada20ec7d88c391d45062e06f804901c228440708049213a0f8438993cd023e045c16385fb219e423492289bb29d62da48348029014a0ee491482bd03160ca418a8397122a45147ca8c391f492da69b782688e2705a467d9749026626ea070c04901c257e407091a50bf617dc01581e10e2601244e38aef0a760864a288fae81c3491407081af009200ac9b6909d0bee17ec3898aef01ba14ec9ea91e71f5e027c85594eb0ab2079c11a883b063231a47718fa08e2706bc08b811f019653aca5d8ff520f50386024967901be0384afe94cb022e047c0508a4b1f5e1c4ca754ac79cc22b1c7c04a1d9f7e10160f389c6805710849038a1d080a40b4210802a943b10842898e74880b1084922802b07b217cc1ed800d080a144c365c2931c390f56057877107a917669b885f327090c4e3d885d882c30c1ca7a40ff867a1afa058c161143a457411e8089046e1bac3e086cb01fe02c43528ef316d102c60b08a1d22ba08f4189808901fe08dc109820f2e6e1b2c0588b69ad262da2058d3a12762483c009862d2ebe4e2498280b1178d2da67ca89151c652d1e1808319258e1b9a5a1c6ad2daa429484b4a1d86261b2c9ee81a88d971b2c0b090a101fe1b2c8998a1d0d5a457411b8395002a084cbb686eb0f824ec421a95dd0b962cde914851d21d5287636591332bb2357c1cc49f789221132365c3132266058420497370596098c89e85e10bc60bcc3d082130d5a0ad4234944b0c5e49220b0c0ff087a) (q (ReplayFast.packedGroup 6 0x33aa1dec2c71ede3cc45fb912111cd0b7e161808b012630b405886e9058e189c15c86ad019a034c06a88c9177a451c8528609072a1f1c5168945143226ec107821706623b5c41b4093919227b40458b252cb21ba41638bbd0d5a11a431388430c1227ecb6a82f30812021c08382c304ca08e40de838d0466528c4cf882503163f6c2488bc71ac60c544c08917024a024c71e8d7d17723b82049cde90126396211cc08b164a0e5476d97b9060e0b7c3ef8981077a008411c8029172228ba464c2c727ba189c04382c72daa022c6968b25260a59645b686ad08d210246ca82c317d2365c21188c89b2f022c95c84369b2b189c04382c72daa022c59293050d5a11a4204842d05862fa44644d2d858e1ab406a80d32d2627b616393dc938b022c5928627010e0b1c4e282c3234251944f1cc69108d27163568bbd1c61191e3238a10907708a49fc474399be34c41a28d2c8dbf04dc97646cf8b7e47a2295c5b913d912fe7d59090897320ec36f8742828b01340a240a9897e1a0c97986db13f61ab421c94c3089e122c04280890972271421c84350596450c3568469081206a436780a922da139a054c0a9247512e636d84bf0d0627ec21c86ad01120214245844f091e11a497980130972130c10989e30596450c2048935267248ea25cc6db097e1a0c4fd84390d5a530c82c8089010a122c24792f321c2004c0d484b90a56265e1d382ca8a57278c4cb964d299912fe36d84bd0d9a06a44fd86ad086a10e425f852b0d9e4682295d339089912fe1b084bd0f4a1e9c25f82190426085c97990e12402317424d8e1f0aba14acb18835f062a529c52a94ec9b0f11a406f833c8db718bc0be95cf09790ff636d83fc9aeb1a745d74d6d8d3a2eea6b3c2b7063935263a78a2c9a6b2ae455386d7154131e692f952b23e90efe39f83be945716e492f837f253511762fe845c89c7138c5154c5b9f3e40c43c09036985b10dc122843c97f7007c7c540ab8156391a5cecced25cd2e6e22d85c292ff35247b143dd87ba3ce24bdc18512fd25d61e48ded07751b3e045840905e6010c627897b0d9e25b435680152ffe0aec5c985dd067a49224b6c2f323051d163648974804b00440124687854642122c2c6870b091836306896c881b003c20643f38e8a0fca4a2ca451289176621285d8906b191c41a42b3807e0aca5ccc01f1c3108e61638238972f083c6164a8184322a0200dc01900352e5651d860e972747146df4971801625c2496d3a525f50086010892c8c2f185ca064b91801a3afa5c0d50b0b112996bc28a6496eb10245fd4b6d9fb253725b1c065282929260058a4896a30bcc787496d8bee25b252bd1b114ad2a6610c906295030844a2846cf8086226c4bd97451fa210a41838169026a5184009855d15021e8c3d386cf0812471417982c5056e0e9c6df86ad097a113c234848b126a48ea367c23f1e1a1b3c54c497ba6b24b14179889b089a4d64962842903c607c41c7830d189e226c35680150dd64954bff897b2bf526560768d4492f725ec37887c692f71a144bd945504fa538c15d81a9235203cc356497b8ac2010c042899503520d3c3d481a90aba14544bd81f10d5a43042e3497b8352520c1a3834f002610244bd9431067a2d068b69248932b10cc04284090d0a010c73582bb04c6314c00f80af196605a42ae82f32bbe0e34536953b06220dd4a0589950a2a3fec19e863f24752ab6ad5830094630e6451883948aef1bc4375870f09b615dc54d4a3186960c524b4c7e9065605024acc3a92e06009ca5082ef0dd617dcae7494da6b2471231bc63716251b169ee939f0f821bacb8e45778aee14541c9425f8bfe1bbc12f86c491d313043d291fc91a35c74baf4787a70a47e40a6475583f607e4b9e97508e8702fc57046df818e20ea322c0c3018e2b4a305c38922890f5e34d85b305a74324b4d427384e6496c10482d31155092e3d8964684631a743ab403981962e64125860b0c8a032c01c823117320f5c5cd91b90d760ae45a0464587ae46b2305c3d700722dd40658b9917362ab41be860a8073032c5cc83d717360b0c556803916da0dc4305d2bd172500e60658b990496032c5cc83d717360b0c55691d901020e2c3059789059a00e45a08235045e44dc95f922d115a2d4435c884502ea2e445ce8b63020652fc0b993028c17032c5cc83d717360b0c556822f0d3a2e5c3058765147a31e45ce403981962e641eb8b9b05862ab48ec80810d3a1aec01c91bd12b209ac5b685690c1508961c382250b621a7491687972fc1032e065808107ae2e6c3d78b9d172616dc39186df0c8a2e5469a931111d2237c3a1836126311d0e8a286de8c8b1914ba38b808dbf032c0408b93173a1c8c2db83d717362dd434e8968819719145c080cb16ea1f145c9914322665d1c9808b9d0b2214b45ca8b970e7e1d941df859511f1032e1eb8b9b0f5e1a741be80cb155a08b448c885b11be2e745c9872318b61e1a065c37d07ae08dc3228b811736022c15c8b9d16822e4c39196d916da06b406596a5172250945c983d717361a743228b810f5e216442d911711be1f9498c971704d616445cb85e30ab23f02065cb93173a0f5c5cd894d01a2032c4dd896b0d621d0c69a95d7284919161eb8b9b0c8a0b0c15b8aad228a2d0435d80eb237a4abc5b6838b010119161eb8b9b0d3a) (ReplayFast.packedGroup 6 0x4bdc78680432d4903160b58a951cb10096161802480a33f3c9aa4025818a08cc06a8051035e16fc0fd89df00f62ea4677822914ce26bc42c911701de33341c89677004a05946a289d5089e23a2077c861111216fc03d91e923ce35142209274818b01445d48cef045201ec14c8c21135e218442c88b11096496466680ef2f66479c2dd8d55018a421a077c05100f630846778ba9045226bc42c884b24b233340dc877510ba2114a098b871db60b3465d95671ab103166aa8ba91ab6154407a8d1080a301446a88c21033e33bc1bd807b175208a479889af18f21694062886110b250444049117051a072c3f28149089205dc077820c80a33544677823301aa1eac2338363199a26cc8b28051028e0d845d48229135e216488b8ca30f6601ec6ac957113520c94829879904160a2414f4363975208a403d8363242a212c42c913888cf1eac06a82331aa233bc03d808b0046209490584671a8a57dc66647ab99de16442e090f91aa9119e06a8a87093e3f3c23387d50d1e01443d58fc881eb0b0c07a85bf0b765434ab740f581ea22962ac979281eb299c07a82c32ade14b4bc9950c81eb008c119899f01aa277c97e8825043203d425182fb1fb619941e884211f251e6e1f7844f24011af61f6807e821b33bc798810d29322652060c0c1145506863d997092aba4b4439f8615277618ec38e88c30f9e1f2c40a81a1114a1af43cd49e3922e243a4e2d46125c526ee24780de931b31e4b27856528212606820902b060a40e2390d36b0c5e4d9c3904945a85e58ba4a1d1b11d2522464a1835c8e870194a1d4357a82622441ab4721aed207f2380c72107291bce15b8c2e8ddb1bcc37645119426492c71544778c56108c563409782d626e472c407f80fe521c3568f6880ff14441628cdf05760c741638b15045a090c03f8d270e0252f48f697351a561644349942280ff0b1c58a8cdf045a11dc67c80390e0208dc8ae9581297a34c42968d291a561ee404b817b0e7e01fa380c743007114461638b150102485c11082c519be41441ce88610fde535438044778812251423b894519be00e411485111a5e01ec35d9487272d25164a282c31629251601c82b7063a03ac2888d2f2e1e45ca42fd17301d6359a288c2c519be0b1c58a8039044e01e415d831d10ca1fb442f89ae82e705cc288491d86960e42485cc811c9d24267d4891692070c243984557903e4ff2238c499280a46bc4a88039206a11c48858f5f09ee155c7ea48c984864f722abc61f031e155ca2c45b19bca0a4c79642738b6209ca1e7c229079e025a3efd34929c6004c046898d13aa0194bbd470185760c7233fc91d258918262fa86050d063eea1ded41301062f3a1d7c46925750b7e8118a650b8508e64a9948f1d4d062e0c59042836706743b3913483170a4c6ef4167a6924b149ac8166827b086c09e81b281c7017c0308017023a2422069d23105d50336155939081072fa47a68f9480470b0c011808b195e0b1c041937d0872558406680d30c125b54071826916c60ae408b811f1b19038e011808b195e0b1c9ee808326fa10e433f80d5072a2fa406680d304d2045c08f906d267a39a409e8bb0810719fc16390a52daa32bc011808b010e5ddc16182b90472020cab0843909361f7c34180e30aba1f1c28c87a91c52062c7e48be9108d062e60a8a8e810708e4657867f058e4f7430480870c5e210c1e982c30116020c3d589e281070b0c0458b252eee0ef41ca8233010620940c54239811632bc15c82c3164a19fc16386092daa021c1d7862f090e0f4c16f872110861aa4ae794650f56014411c82d92e5608ec38043af811632bc15c82c32eee19fc16393dd2daa008c34995610872126c3ef80e30aba518c3e383ef0a324cbc3d48ce51c52003c00f88252afe2a0c5e8816d0466139c48783ae8cff0b1cb6a8caf0046022c04386930b22122c24884972ac210e4bbb87df058614b415c855d0f8e0fbc28c867f145a38a43d488c90b7e45345418f8291931d7c1638bfd17f21dd45f48f1d2382310c67986d719811f7e045887104762c8a3d5c399299e50ac7884701926a3bf21decb6d2d250bee1e983f32c7d03fe0fe80fe85bf0b1c317937d02fa1244592946681270a14772402380460b1c04986ad05860e6406a8123810e57ea011c2c70116189c42182b9012627ec16f90a50d5a021c011946502464bfc1078217164a0714b3282c304ca242ca9d87011f2a2ec473440238dd20b1c045862710860ae404989fb05be2ef48a390a50d5a19543498023145a1eac1618c690f8e02c4438842d268a3f2424d8a852abe0ef2011c79f0046024c63487df0dd20b1c04582b913f60b7c5de91470d5a429432a86932656232417d8e69169a0b1c5468a952106240cb2f48c981260b1c85289fb05be4cac356808702d603544e28dc88fbf0b1c04989fb05be1ab405895c323de125c6ca42df8c0a454a049c2c727ba1ba416382b90d5a024c24a80d5119220441b08bbd228e195434982df05860e548f387df0f3e47bc5fc852d01660b1c2ae8515128a0ef479887bd19d11f7e1638bbd1192024c40886ad01aa189c3749147092a210c15c82df05860e548f38361214a19543498a2d0f561f1c2ac8a85077b02cc16383bd128a01ec79886bb0fbe239c10f8b78928b468c48747df9ede01ec35d88e72a52)))) (q (q (ReplayFast.packedGroup 6 0x1cfc111418da6f63152047c73105e629d42198b65048620d404784690a2d03d635c80f4829303b435c911123f504c687089b681df4dec2ae93df2839023e53a819302921734213808f25e6063459a808f01de05240c985c308b61cc40c68013086618a41c78265173e068439840ef884e023c0c9818d002618a47dd870b078d023e0a481930c520b7c314937b085a42e49d180ef0866109c20486290e5a524c9ef86f7221a118c88085b1011e44a40ca8e25205a3ff409880c3288906566ea912908f618746eb8e1d1c2619ec098844304ca30ea0a4c0ef031a18a49bd81490d5a10b46228197032906862ae80711fb50656213842d166a037c9798194832f10b40778629029231140c686ad084e3d1c06f80a5124e037439880472fed06567a380a5124e11820a4c667031a004c0a44193919210b4077819511ca065c05281930ab2063421380df27aa2cd449393b925e611820cbc8c9085a03bc7a38195832a23240778427085a18a40cb8349173d065e2869104832b176c464818d246a065415394f32d7d06560c9818d1669064e0c680ef085a450c9d1914529e65b0a0c6c2c3031a008c16380ef0866109c21686290cd60ae4b61901b1ce2176c0c993010afa1cc4396978522aa28ec06a90111d69064e397911e831b008c0778427085a06346059104831b008c213818d21c245e20c6c629032610b40778023031a3d1a0c9c2df031b4f7c8864151a4c615720a4d3df0dd903be07784a5084e10b42048265021b3d247aa90b31d7503d63da86e481df23242198427085a10243148f691b163d247aa80330c3a0f2c077886710de3d6c40f867905223ce43998f1904ca426475d83b305a24ff2077d0b91c1d0306a6383c9027228a205cc4410fb502668de831c811702fc34e92611acd00960458c21004a2c7c04c82731aa902665d4808b18420e1c6ac8025163e02fc5338a7b017233bc798891910ba2184431889911d6202404c8ccd0eea0304039807900ea03bc68881a110e607446a5807f0b221564959932f23ce20f428f84cf08aa0bec08c843e8183009458f8cef123221843f7808b184202fc1108737021a0824060807e81df2ea405c8025163e33bc48c885d11d622644318d5914f601e403a818f1a2206845838d4a8133009458f8cef123221843f788090116308405f8f31070e08840ce8099039201fc0869499031a1cf46a240b981722ea40458c21070e009458f80bf044245141c482b7199a0c740ce876724b203ac360885310121fbc0e4818d0e6d02e604590210e6205ac54a8e9a81172ea401280b919de022c6888b1f23a2356205cc1491ab21ec40458d11004a2c7c2a79321115e1fb442f8ba881172ea405c8cef1ab200940458d55163e089c2048a7b1232217443187fd113223ac07795d90ab2352c0d0807529fd03be0128b1f19de246442d882906fa01fc3569487018645dc14b40b98292022e05c808b1a8a173c0128b1f044e0adc18e950d1ab2540c45488af222e1fb43f29677252e09ac145828d199a15a4abb8d50817333bc1a28d588117009458f82270172022c677807f13b2092a045c08b0173054467785cf0172328c1c7950d056e03d205cc15119de173c15b80b90716543407a40b9863a054467783830b9e03bc05c415182a25ff46a841518b9e16fc8f4879b199a356c75041499aaa280404540f597521ec40128b1f045e173c18e80eb1ab203d42c885bf0baa354445488ab0eca237c4d58ca301de52343ec81a5199a05d48378cbb059a2104ab340f5804a299c07a87310352318207ac2352ff25bdca4687a10ae102e66668767046a009458f822f14ce1b040cb81a51aa216fc3cd844f173a02e40fb40ef975205e40bd8cbb1a96434cb5b83ef1c2e16fc3cd40b9811602e42c885d31ab102e6179829926d2333453380b91aa24bf48f8844f271e4b9c4d290a307a21264a1a94a6817309b42cb8ee881172ea403f82b7004a2c7c18e80c3044e497403f82b7004a2c7c061831d01d6089c03d8d550b2a1f14a4387eb10520a5c1368027199901ee3d885ad251d00961618cef01162ea4114807b01ea009403f8d59135e26f442e8d51113216f498088a50f3a352cae894ba8117355401286bc80f703bc610807b1a9602e407a808b175235642a0873f24be0dfca88885d0caa22647f2843c81732ea403d8d4b02f6308410f852d06f60e744a7885d0ffa23ac0c981511ab21ee408392d1079e5c2430a89fe80f73084012807f00f635542d790f880f7308407a8025114a317c2c885cb1a8a0dfc5d4821f004a01fc92f8861101202e442c911710ba211403d86c30f6629ec3f291b304d609240a48ccd07420dac4fe95412686054437f41499ab22ea45c382cd2ace54ec65d40f5858633bc6888ba91ab203d4a0b8d4a81eb2ea4ab88d59058633bc3d982291a220e9442e87fd108a23ac07a8cbb2e62455c9e3832681eb0b0c67787b3175208a41d28859222e21743fe802500fe34441f68d552ae201eca9d824901ea46cc1058d45032a01ccb529263248a3bea07ac0f50caa0624012807f1a220b0c67783ed1aaa08ec3d98ba904520e9442c911700f609248d982a11a8a1accbb59147293e500c59286ab1df503d61618cef0f662ea411483a510b2445c42e88eb2ae2356403d875b0f32448c15040ef858633ba06ac0f90476) (q (ReplayFast.packedGroup 6 0x12c2968ba5295605a409a946127c247148998b8508464654889816d0bea0f440af80d5215e1f4c23240d5a32a14b45d294ab29624e4416880d52b4105b602594b104821c640b682a32f6620e20b6c65104821dcc1ca4133848214b402581cf2ed24694593842307de05b4a58816927c25184099813522360becab297b906b505b6bb4852d048247fc59384230ca2469402595d92562543c9c8816d05524bba0b6c1ed03e2127c29695d9267a11640b641cf848214b4025862b039e10f45fd83db0a8657640b441cf8c5617d48ff852d009605b4a5594b111c20686ab2917882db14b40d081ed039e05b41c688b32d7d073e09b816303f50686a58816921a623840998135046253bc15b8c16806f14b4025803704ca1cc4a1581fa806f09941868f6b1ece0bcca1c869304c618546c58f650bd65b12002cf4903423aec0e780cb078e0f541ee82691ed614b49da830705e6186402580050dee1bec37e8f2d1e5604e48558037081210441ef8f290be617eca6d851f0a3a27540eb88a2806f0bccb3082890526208476f8de50532047459740058a5a4ed431e841507e6247cb3087cf000a00dc41088b7053209bc33a86970825105631e88db11c6237484c881f0f9e29ac32e8005006e42a440a829904de19d434a84139e1251ac71243f388121cac27a8c371ed23d9424987e687bb0f541ecd4751cbd0f561e381cf0a5a032ca1c93b51af60f5433284e317023d847b2944f1eb50f56a1c8f65060e3c64179862f1ed618f427a86fd28f222fa1e3c0cb1ecd073e1868665261e102402581cf0a5a032c45e83c7084a09a20d0cf4903420f54627930f1bda38e2055c0ab23520a021eacf630196223a0d0cf49009606840f693e101963d8c015937d092612247b28f671d763d847b485f11eb506867a480cb1ec6223c6f68e5e819742dc06582f3061a0c1c7b1934b1ed6143c6c583d500623aec31182471036232c40b87cb0c463c640d08f55269a23d429a90e487ab3aec6c58f1903423d5401893950c46205c47a87cb29f50f1e75d8f631ec23d9478c84df1ea905860b0916c81970f1ca3a83d92d7e0f6401791a10cca42dc0258477019645b484d815929722e92065c47721c2032c45c849e81970f5406592231ced0f660178243216e44f436f916d15190f1e85b8f6287671f0c8bd86f485930e7c42e88eb05910e76342897728690d3e1aa834f06210deea6d959486d70c344834363ae5242bca91435b856e0e521a4c02303510d16a8a920e85bf02ccb5f41cd98ca4b52065c62b07b218ac9b9802f08ee10240658f651ed611f4abc40cb9ec6173c8d28e59039a032c0c78d9109fa01fa0e6cf63244634640e682230c3e39646c58f6b031e2822168c5e10bc61e7caf842a190ee0e520dfc9851ec5042687e96048123416c84f402d805a188c12388190f9e205c3e58095092211a4317852d1cb242dcbb4840908423d547b393651c5e1cfc3a8802d048e207440c87cf0fc2205c3e586931eaa3d9402a96a120164d949e093bb037e04248eb817b0122235a147c41f09990a2e317934f1b1509b649982688497260474b423b882a4872119c319062a0e249ba423184d20ae49c842239ec6396427284fd1ee5055e0ab887483f74ed48b686e6832f48ac1dd8c31051e37149be804916d1064e9bc85e8831b109c87040d18d1e1802034c1f303de0c3a026cb4b157500be13380d114ea01a411d82330c520994047871b0caa3d8c6c5802f2a761cc41868e59031e064c0c6872d22aa01320c6c629005e023c0c68215032b4dec39687070a4d063632a871b00d20344132802f2a76023c7b18d8b04761cc41868e59031e064c0ca8a74809b06341f9847700990656314866b2021064e49c894712be088c4a0402f9b16023c7b180d114ea1024034823b06c2090c38d865507320bcc1868e59031e00bc5dd8b3d175e064c5be402f8e363d8c0c7802f032a03dc08380010fba20640cb94590ead065e59f8b7e832b065434e88e70eae2dfa0cac79704622dfc6b68db481a3034415b8a750cd60b0c00988c90c52090c0fd808f2266068a068c08f0586004c899862926f631540d14069848623ec11d8629048609949bd873104ce0c341c7838d00d25bac0cb40698c52023cbc2823b26f61cb49ef82670e620bcc186838f071a01a423b818d11923d8c6c58e59174a063c2e795d90196330c0e64069919218a4399823304860994047843700d2086403680d12cb207cc22b9793034503461218265011e1954b75819480d310dc38384090a4e03440348f5d03be5e348d3847081a3201c53e96eb01a2013211dc24b0476002c1198243011e18a447d8731173e099c21b91c72345092e11d80491f7a18a45cf906d04664dec047847700162574682854d1ec508ee1218639011e092c89988c9056e08ec7e941fb88620fbc9ef81fa84772324047862908ee4dec46a823a849718a4a49824b0e620bcc121844d11f5092e314872d0e12002c398830f048623ec047847707a606347b1854d02d204d41ad83dc84772e944a942238e82088a119c8c904173da48bc8293014637aa0fdc60f172a1c2438683a929b209f440041d1809203720e5c5e10bc61e7cb1541c9ac0205540ab8bde8343104c7aa4197811e195472c8f631b16063c29784e51ec1065672c8f631cb6362c0c7852e8327) (ReplayFast.packedGroup 6 0x65c3a391d313321b1c10a8211043210a40d8888d168d06c60678d1a832f018c37586f1167205a4388840908d253d4aaa416d87320e448cd834b1362452a0b4c0630216053404480850d461a9416380130dde1bc43758b39058a11a48df816d086a065c307816907320e444888f9882d31c3c9398c6926b605a20cbc16d0d461a9416380130dde0b1408591bf0de21bac59c8063057611a432987a3032e338c0d88c6902d256647a241978dd605b4377810b0e92018c21a82c524f505b635186a5058e004c37782c5021646fc031814d00e61bc43758b390576102423486d9085202c47b1816d0bfe18d453689b112c6357429c88332cd22d448358f1701d61ecc902912b0c2e3baa0b6c4290112021435186a5058e004c37886eb1672018c16282bb08d2183c387901902d249cc93b8ef90ff105a61c88c691d5e3c7a085c6a30d4a0b1c00986ef0de21bac59c8063058a0aec204846904c610e471483f30ca21d1c77c894b1a1a1fe46348f152471018e0b48063032e10bc08583d3092205b479c419780c612542488d7b0d461a941638013016210548f38f39032e0b145f491fd20fa2e743b6963e832f35ec8f38eb5060207f409992db2146065a031c36b00c610bc08582c5092247b41cc82f31af60e548f388710f820f0400284950dd648dc01acbdb0069018e1e984911af60f0435186a5058e004c058841523ce018c0028133010a24247d744158dde1a8c35282c70dd61bc4085842f084a004c13186732a66068a206c3c1000a2f6a085c10b00c712446bd91e7058a018c12fc39517d23ce2031c4911af6479c15d925300c6108437586f10c1a0dd437783d3092a0f0435282c7002647f4973893d0f4615b4268825f05e200a4099840d005a41da085c41502d20aec37886eb00c610841e98495092235ec12186a30d4a0b1c009893d14e610c454e8f971f265c8cb18877722de0e34a53810a886307f483e8f932e4645ba20ac93509223d92031c2431af60f4c35282c700261254351806304d1104e352814d0ca201bc247849707ba15741f9c2bb27221bac378856c87bb529492a82132ed90dae317873306d604ca031c6f10dd6018c21e86510576183c130871121a63be46fc415f8842057a1edd7290c8e09a21e3c8e123290e8e6f6813285172a44576413383520a2c2178979062a04cc05a428b816a06a43778979062a0f1c31786f1021610f41348651058a0aec4708ef90ff22cc45a38a4918d1042e1638d7b0de21bbc6a9842109221254bff82bb058a0a2c1ed8deb04d209240858f6b0dce1eb4acc95971922336463a91b322320e8a1edcae507b6566482f96a120110f6e57285a90b6e2bac8a88abe835302d44bc831503521f04162920722a20a6e7ca83991e7106a605a856112f20c54099c6ef03f502d64bc83150c5e210c356944b092a02d47c182c3299d02d609986ad092a1244317944b108605f44bc8315078e350c8a18f8306c24c7c05a89131dfa320439a86ad0922450c15b86ad092a18bca2584911dfa06a46588cab18da0a6c61941a9a6a6154403c828b2d7102d6356849102fa18bc4218979062a1254a2583c71a863e0c98f9143016a3bf2099c6ad092a1244317944b108605f44bc8315078e06a47c1931f026506a60119143299e06a21ecc6ef04d10f5616394e30a6e39acb5c43c787aa529c17983c728fd0f561e382f328fe3c541e0802d1bd90f1e17986eb0de22ce48b643b78c461de21c2c8f11cd10da628a8a9a86b70d6c6d08d7909fa367a1add1b114dd0c2ea9d84d9258642aa17dc72322b10b468478a3c84df0d841b48e43070907260b58e59039222ea118c31503a6370c51f421d9fbe0a4c4e541d786161cc20e7c4b1228505b601181a9228647b4aa741698c5e05a4396400b92f235ec01180b10c5e012c9be81cf02da002c37781a88017002c9da8269087a018c3288a4d2c62138c79c8a1d226105b631781cf26fa50dc4bc8d7b004602c4005804b269610949da8f3d010a5a4c52d81a912e21a8c9c986f10dd608743c98fad0b0e138c0b641cf92f24df431783111e7a1bbca14416d943a3d920b4c7090e0e0e4c852415f884a09a40318651232a42bc13041398dee1cb209acf49000a025609c8095261e04d47d0877d1bda3e9209cc095261e3e9c09acded0efd0256a1c80952d99041608e8c5281572004a728dfa812b124c6fd40059e9200140168c4f2ed217d402596ef2d9a4c3c04a813500965bbc1c680ab2d7d0256bb485f500965bbca30815f2d7d00b67a48005006e04e4b9980230c5e47fc2108241009600b4332816b25da1d845d381e325de0aa4082402dae664df413291ff085e362ca1c84210812090402582f3060e0254b99937d028e354c6f5802d1eb502567ff90411e5e389c80b80550c7600c4b628095102e0edc3e5902f26c64f842858cec82733d24002803704ca0f6462782f3084210bc02596bf05462e5c87097b3153a04e42fa91a5093e07c49f0858f0b8e17745c981070fce4c4a09cc15f11660e34a304135a3423da47b5877d1ec904ce2738efc806f00147a480371ec5018e031806f087900de8ff80370a5a09949da4037806e1024296824100960f6c2a18b85026652ac09c8bfb1146409c3cf84850bc104ce29681692956150a06ac62b086100de01b82630a5a47fc0998b85164e))) (q (ReplayFast.packedGroup 6 0x32400a83570302042a0a2c2370ab9032616380132eda085c07e835f028a31a4064414586220c547ed83948193533c79c4069818210840a682bb27221b243d4832b2292018c35786832eda085c1af83ef08ba329418d82c527420fc420482c700263bcc064855d00d2037c76d8be90b9635a40c08f15144612e415f406987c64c047f58145102207bc18080690dce31a41c28c9d18ea0f3c5aa4145828a3f6c0f8810b98d23ce2064c0c100c61abc34183ef07e232941ee855c818306c408580c9058e018c37581a7037e05b49d886ef00261bc406093332eda23440b4c3191e7903060df81b101920b1c03186eb034e05b49d093b102d202c4190862d018105b6b9e94de818317640cd81e501822e940b641e5896e07948588b9b144d0c860d880c9034e32941638013037e010c4ce806327424ec40b480b102161abc722868308ba5db462090db1ae241da0dfc0c9034e06c40b4806302161bbc16393b3087e1abc6bd845d2eda273c999943920ed069e0648063276205a40d341b182d2032403193b10362069e8ca840700ca069a0d8c0c900c64ec437580b102161bbc37881b1276610fc16293891c8a35ecbb682170a62489c5f485c88363032403193a1058e037c0b480b102161bbc2ec81b11c8a18b41a581be8363032403181690bb24e84058810b036218b4190834b8b9a03041628a028643018c16380df01621bbc0dfca1f259617340df41b18192018c0b485d90de24ec416380df0dd602c4204810b0dde1b649c486af0d061174bb68217042608641318531075a2fa482c964b2f9e159c56d8ec1181a3e34be18fb482d303241f786ef0162018c08582c727424e7c0b480df0b9a0ff40d882c5168d06c69d082c7286e0b140df8a0317d206c41e490b906b106fe2da92171bf906c65018be921ea0f220b4c0c900c64e84377939f021605a418c83ef01621bac37894370622058c179843f1e92098ca9d82f119fa2cdc2e1916f278a138c9498f6682d3042c064806327421bbc9cf8f3c8193042c37782c70dd61bc406491f902d206c40a680651de6569479e41b181921bac6bd96d303620fe494e41b1819247e41ec416da01a01fa0b4c5f30c5e1e1a064c2bb02160b1c064953b07b201940b485f70d4a18b40b68b512b4a06fa0b4c0c907b2019416392c502d105b616393d32e6e0c84a718fc282d31bac378810b0dde3bcc75a8f3c81931bbc15d86f10dd6042c162826307e65ca49c885732a461a94317862d22921d341c980c901fa0f94bb640c99b3605a43a682c700260324ba892d92afe53145f890f082d30c64b6f8b30821705a40858089084a018c37782c7002600549d0816d036254ec1b58925030629fc1a58f9705762a741c9434ba7421bbc16380df102207b497386eb0de20e4c6f1939f1b820d2c0fd436b82d2042c0448063058e0dac20280de86d7042c031801502d210940588d3f1ef106c60858063276200540b48089084a02c403282c7080e5db41098219138e066e69f8d331ec505b61318168821705a413181692d621bc4085962d245d042e0d882c5058e037c1cc819b02da05a4a578065058e4b1408541b18de205a4a5782c500ca0b1c00986a50d46544c77980bc83371bc40b4806528764a749c28681239a4ec49e1848b0bc20f520b4c2bb03361bbc13491f902d215ca0cdc6ef087e069c031864e82db1bbc134816d0be60f7c28e816d058a4ec42f9839326f602f20cbc713088905b6a9d851d0dde0b1c009826900ca52bca6d86f105760b141c991490e1e5f741ba860f1d8627bc782934929c658bc9628a312c5a37041c88715175a30fc69f41698a3a05a437897290d920b1415d87a9123a548a0b4c169060e434c15d939082d30b1428e82bb07e60e4ca91862d14620d2c53c94b9245d042e903810b029a0aec2b9410ba196481c163934902161bc47938dc10876485a085c64705e6042c9d0939f1825042e3898de8817b1e943ce87a30d4a11a41638013017a45441cc839514620bcc686876f0486042c13186510a2d042e03182c7029a3f5c36340bda45e018e234840900c61bbc37882bb058a05a431a816d0ca226c41fa814d00e610a4058810b153a0b1c36c8f630a7220ccb3480eb0f66066c05980bd10d23baa085c16d00c605a4328814d085202c437889b107ea042c15d86eb032e125c7938ba506223e8c6ed419782da018c0b48651029a10a405886f107ea042c17986eb0d4a11a47798ba5107d05b60b480630dd61bbc21c843504c629b47cc8063021605a42ff86ef0872098c0b681810d4a1a8c16380130d8e1d1c0448eb5104e1dea0c0d39f062105b6162816d072a018c3778439010a022416380131d6e1a8c0b485ff04c61b1c3d1810b03020c1ca308e6b06bd060603186ef058a042c0b485ff0872098c3758a6d02da452c362840900ba4a0c179946d1e9105b60b486ef00c610e413186eb14da3e6421a41698216018c16282bb0de21bac35186a5058e004c30787112e3a0c541888169029a02140448eb702da0e5453b89c506bd05b67ed95df019e494cafd416980c6042c37886eb0d461a9416380130c1e5c7438883110dde0b1415d82631ca210e42098e2916c60fcc2038747132634340c08395298a1d12085c6a30d4a0b1c00986ef0de21bac59c8063058a042c0a6808902d21c441ba8a6d02da) (q (ReplayFast.packedGroup 6 0xb1c05680d9181e03fc33f86eb0de2018c9d18c4d1bd64adc3128f49079a485c43781f1103e0bfc9fe40ff80b6226c06c8c0f015a3d2412180c9058e1b6437886eb058a098c7939339276e11a407f8deb0972485c18c874b00ba15da07fc6f10dd63c9c02d889b1e92032499c946d2672016c13186eb0de20aec44d80d9181e02b412180c9058e1b643a5870f0aee2a0400f958325c6077c7c140d9815a016c163849729be2044051809381263ce2056c05b0486226c7a480c9001a1b6405693a5007f3d9c7aa8f651eb600fc23589d6815b02b402d82c7019247b416280d901fe02240098085133a226c7a48243001a1b6437582631a7a0cf499393eb002a4e8431681fd20fa11e467e8c6924624b2419b40ff913614b403994e3075e33fc67b8b0919a61efc91f40d9a3da018c2b040ad80b60b1c05680df0082036403194e2815b03fc02d889b1e92032400682c70dd60b1408a85f30bee18b408593b7075e361c05780ad264e538c3e883bd08f1045602d82c504c603fc44d8c0f048618947a480c900e60b1c00993eb0ed20cf43d183cb0102219c84c8039028a02240428a4b276e054c0bb8b0519c20e040cf811482ef06440bc81771ece094c75d4145944a37aa07fc05b058e1a8c03194e31cd657ea064c05b001a0324121889b2b290326377800d0ed618bc20483df00b7016c0068243149d01a66008da3082236b202dc0690192018c162805b06c21c84505405b81fe14b403480c900c60b1437882bb0922121c1638693028a06045858b0315b2599c11480f1162226bc8a8886110b22b1442b805b131a2bf48f38b0e830303240318069058a03fc1e08135092a12440c0819b183a2fca0cdc0632ad5060616380c900c601a437882c501fe14b40a28227078204d424a8491135e216488b8c1d2ad6032403182bb04862f045ff93cb236505165558b8316e61ecc076966713ca2e2c8a88b3281ff01a40648063058a1bc41e081350922121c121862f058e1a4c8d785e115562e0c5b986d1171e2e2c528837d01da27949da931516664dec9738b888193354c034c6ef1e92053437886eb00d211a49db82f3120e0306179933922da0bfc09b896880d3003421c82bb058a0534163806901664e9406f853b01823f7490881ed2762255c13089d1065e0ca4b6f87690c5a0c42060c069058e053429d82bb1c82003421c8f49007e01a416380df0c4a1bac16286f1019221bc1e68f270182304c980941b0abd032640f93fd12920bcca2d933881833d241e285611e4e250a034cf491ad23d9c6f5800d0db2362c7aa88c70186275a008c8190f9e4eec7aa400d818200341798011081210847a48069276d02f67a492b728d901a60348011081203042108429029a4cd403193b100de52949d0939f017a003452286eb0de25f7450288b30726465428d82f3058e0aecbd68f4927223acc2378f8328da14142768c151d2102f60088063274203040348427276210a4210814d00de4e7ca529335232a291400682f30ed20e4c15d939111c255fc7d1914d18a20ff4973868b010700547c1401180d25ca41ec806929b617cc060934f2762193403282c72ea600341628393002202f418c401180d23ab4a6d400d818200443178421269e0032008c90700d20304008814d00ca10a437586f1058a100c04193b10ac2454405e8e088023241c03480c10ca201bc5229729232a4cd4a5280630a364e8415d86eb0de20b141c9939111c2051400883011e7231a451b8a05121d00461638fdd289a1d8450283af1ede01fa006c0692e520ffc0a696ef1bda00340088a8b035101a60348263018201a4214889b0abe032406080692a761b2437880830d020b1416380652ea6004c0c0819b2eda2754020849b2ae61abc07f862d1461066e060806904861bc4a9d8cbf0192060428986c901061e8c16282c700ca5d4c00993c311a2243cbb98cd923da28c479c418181821b2403480830d0210a416381812eda538c2bd97cc8303164406085130d9201a404182c5058e0194ba984290026084c4ea80410ebe1a4c79381810fd2529c6ce826f18ea2b9411691c0830356946e08a308193030403482c708524d22041c4290f5214643a14069848609a4060806923f214643289509098a090c36482bb0de20b141f9839322924e44bee85f70d4a18bc3168083019228c4541877726025dca064c08306323ce47a096de81071944a8486c9058e30547ee8f8280d31bc40608421029a0b1415d939100d20324041410b85e60e640b583008107018c36487a32292042c00a858501063ce2085c0630d9203041f7976d0426157492a85cb21d6097a064c06300d203043d186810842053415d939127420fbc064976d04320cd408582d90eee4c042ae410b858e0304364806308420fbc0a682c5057645249c880690f46391431693a116d60324bb682130432042c19a81bd0c2205140c0915b244a52820c0c0c1084205349c88335058a018c9d082c721d62e648968f3903023f746ec8a3683034a0c204946d1cad042e179810b028b2a0c1c8410b8eaa0c049088383108d03263648063274201a43d18b6b1c8a18b40608421029a0aec9c8914907de005425b80c90d021e8c1628f3918d243ac8818f8281930c441948145043501a60608421029a0aec9c886c922920b1403193a1194a1ea419580690c5a) (ReplayFast.packedGroup 6 0x5de0008ac882db0004574415780022ad2009c0010025054e4b29424829b011c3bd4123871641bc013411f8b6616b46a7411d9d0e1d6420584171d11045e34e8086820f0b2c489936881f31584bca40c98e461cfc29993f8818b0a5496b40ad844e2dca043c011009734940438cdb0f7202b46038025171a55c40aa898f018a2b0c72c8d1702f232dcabf90d3198a59c4183944706ca0e840258f3709fe3d12043c0ad0192021c5c640c99a4a0094690854510f502b66928025171a55c43918f630abe1584064914519b608a49f280ad0e820d9c1bc8cb7198a55fc64240c9971a55c47b185610abe34940128361015a336c1c78c850e62073c0ab40ad846e00943918b8d073e08a49f282c910b2216c3ca8cb7222e237c47c81892a7616cc2ce82491a0234740d79499043634248d982a91891021e6928025180e0e1c10f87ad0e4605543ae873b1a3a09c46804033805e09a2016cda50631008e3e391c8800300b46c580870002102415c80231ece09a4b378efb149e1074a91865100de5ca47b180f90066047c0249543088d008e0198087000202b4204802f00460b1c08b811f0192041c234957d022b1a6c7b44107810e00b46c58031048e207443683c11ed61f8c310904725ee3d92056c087000210247a496fb0065021e30c861f0c463d9c7b488c91ed500060008f3905220a147b480871dc900060568ebb058600cc08f8117189e0004083933912920b5486e4107800200b46c58033015a3aec1328f6705720b0c120810721c65a840278f55272212cc1cc4001805a362c01980ad1d7609947b38c4f023e045c018810705e6091cb50881d1eaa1f8400091af023a3d2408a842102a5047672c83c113ba248c7b586a709dd02b60168d8b020e0924b47826900660bcc01fc02f015900ce6f581231ca900b608e8deb052604740918f688047008c15c81071ed200fc6c58033081200b47a4820b1caa45e40a6917b1bd65ecc2fe8291228e047c08b8e711e722ee45cb8c7b1d765cac0c493d6805b00cc2048023007e362c7b482b9020e0f0472a820b22f205346f5827b0bfa0a4408f811700923ce41a3802d172e25244f5968d1d7500ce011803f0066054e7b482b91caa082c8bc814d1bd609ec29e85fd0522047c08b804904d227ac1a68f38807f047472f40339e92008c15c8d8b0066395410591791bd645ecbd9853d228e39c47b38efb04d25ca44eb8f5480470b1c01180871dca57ec1428115023a3ce47a48d8517ea204477d82691eb63d9401f897906c611ac4079554829b082c13f9178828b04744a2411580464daa086c0470959042e0098041217a2242082c3470c0d0406118831881ff36cc27685051d21004600882431ecd004615d801081e3004c52591fd285d032617980ad85fe51d499c4011802200348bc40118caa003477682c7015a004406482631df64da40518655002634ec0e8810b149d0326056946b27be1954056936928d6003405180d901e217d4bd980c904d2074c86d86e7276a0a4479c889d269e1262008c655015a003405183b326d23bb4a3590ed0f8217d4bd980c91f620b1c00880d901e203fc61290db08d20404ac882911e720d1c1c690ff03f614b4217890a81ff032430c82c70db22544a2c915f102e207440c8ecd1c7e360c445886d0f9e21e432f8f490bda07442498ed10efa4f6c76a937b1d9d03c617990ff15590366082826880231954056800d01464da4776946b0bea5ecc7d882c70026098c06c80ff020234ec08590e100ce27e406486190db22544078801128b1042e037866d2721040600682c71e9212649db974301e30bcc07840ffa8d617d42fe936901460744a7280df0a763d240238261276e5734078d33925ba252206cc0ad001a028cbd980c9058e11a40e88f4729e60a446bf406980d2586a064c00d1ed102b60068e5e81070034356406381e259dc418880c80b72dcc5558b8d1706467c33e4015871a2682006c6ef002a016c00697ff00c635ecbcd40638de2005402d800d0d92130c10c92f3058e004c30497ff00c611a435284872b2a3d240418e110bfe4edc17991530181020e6f8825d1295018e031805b001a5ffc36493270de2005426180e525e60b1c00986090d5e35ec9d8862d1e920b1470880c1276e02b40418bf51bd62894980922e81071b2426180fd2ffe020c18897b51b1d02b656f927d18e5020e36484c30426085c163972f0eaa561c06f8a251c41005602d800d25e64524006805b2ffe129400a8469090e5654086401580b602b400686c90986040416397ff00c600546bd814d01064b12056c00d0d925ffc163889502da0532031c00d0812481caca401580b60034bff86c9264e130c1098217015a018c064862d276a37ac99c86f101b207d498080150ac103661638a250972005418c40c9801a016c16380130c121aba056c05b0d92354c3788f49276e0bcc59c933880c70f0c02d800d2ffe1b2499384c30426085c16380130c121b6403185751af627bc6f593390c8a1d2c0fa80151a25018e02d800d0d92130c10982172e5e07dc16392cb0c8a388202dc977015a1bbc0068063086a0b1c05686ef01924ed45898d0b00b601cc06c82c519b90366116891923ba4362031c0ad0dde4ed4064805b00e60b1c16282bb1aa6018c66e8b13189621948ee8918815b016c44d82430192))))) (q (q (q (ReplayFast.packedGroup 6 0x2e9467a81072a1a5bfc6a34251824200341a481ff074e551405882b70aee5df40d141218242103c2e482508bd3108c8d78da88b93003419582632766516c51685b187520d22128c121016209422d7c00d28965b5410a832d260a0ea45164581801a4292207c121001a02c428d8251aa76068a090c083245e09442078763024234dc54990cb25560b9426d440f8bc209462dd963121961d8a04ac00d214a0baa001c003001a42948a980950236098c235856100060034852840f04a20bb4a9d85318a6e5ae2207c2670ac2000c0fd4169929a143a001c00d04ce158400193dd2769000e4bc82f3001a5b5413380950ac2020c2348003026a0f040b4840f09d32dd4924440f81764bca0b4c135078200341658389071e14c4aca80bb80ca143a001c00d04ce158404a8073010605a4274840f00061644248848b182642bc0128d57057e02ec18e440f801a08cc20794d3059513a600696d504ce160416c826302361724a9d83f51bd601149c2838f2b2a12b20b4c00d2daa099c2b08581012a020ca6d85af02d2048416c853707ba046ca2a96b882d3099c0b4805f0b6213a22d7c0030922565499f4169801a099c119840f02d21aa431784e88afb08fc4f941698596098c300409592f20254133856102d102560068561010611a422f837707860254287805f260e16bc17f8543107d143679e8deb276a143425680652b29154e032850c89d3020c23495952aa90c86623832123b22f02264c08309163582224c02517b232848ec83928787471428743b7801a146a142c57d010202fc14243b39a06030c129425192b60adca1640a98b2e478a009c0a9002650d2104c90504124b5a125c00d0d52573c70542038766086a095c3f70892281c0144091aa0622b447588450aa61edc0bc9567200a1324726403da1121c6c0a39339007a1b9c08d8318809f00ac48b96310912479a01ec12b028e013c0e182630079013e095865526960244027412b86ee396201ec03d009e02449a58f668123051c99c80411e921414a36846b04ce565403283dd0051013e1339040807b051c99c8655276a3dac01d90e7103a21b440b909907ba010475d863d08d600a4027806504a23d5414c803d1e92226c015934f1ed2024424485f50512479c9868ee48007000c4c0861900064ce409583b71ec1000e5ed93391d363a5474b8e910c2a13a446d88e31116207c87393fb00060f0c7a482030ae6159474541c39cb24ce4125861902563d841828f64825740bc81e812b037a070c0a28dea8ba73d7422a41078ba60e82000c001020d0436000810c8217000408545d9800226ea145c001051503c600080f080b7000402d404d800201320e6c001039902ae00080aa8ba7000452945cb800218da2e4c0010fbd004e0098608838f00040e345c380025d4a2dac0010cfd144600085108b630004a8c40ef802603ba04bc001012d16be0098b4282cf00040b3413d802604f22d6c0011a6916560008b0c8b0b00046c345838002265a054c001015105be000816e8afb00043224451802611422bdc0011a7515de00095828ae7000457745718002515a2b4c0011481159e00089be8a9f000459a41dd800207721bbc00106ed135e00084d68237000408d454d8026160a033c00100cd117e000845e82ff00040bf453d80023a7229dc00119ad14e600091e08a6b000475242f980020be2298c00120cd12fe00984be81ef000407b452f80263f6a291c013238d046600981188a3f00046c9451b80024fba287c0012589143600095a489fb00045e944f58002583a277c0132839139600094f089bf0004a8b44c580263e4a25cc0132a6512ce00094f68963004c80944ad80025222157c001055d121e00087fa890b0004509447d80263e5a23dc00124f111e60098a4a88ef004c8df447180264e4a053c001014d11be00093f688d700049a4446780023fba232c01313a9118e0008d4088c30004512445d80024a8a22dc01325611166000852288af000429d4455800250ba226c01312b911260099006888f004c6014445800251ea221c00114b910ce00089b888630004a7241138002044a18bc001062d105600989a68827004c4d2441180265d7a205c0131339101600093d487f3004c4cd43f580025baa1f9c013130d0fc6000950087cb0004a7943dd8002538a1ecc01313050f56009896e879b00048b843c58002386a1dec00121790ece009896a875f004c35840dd8002037206fc00101bd0b2e00082ca847f000411f43a180022ac21cfc00115710e4e0008ae4870b000456e438380022b7a1c0c00115cd0de60008aea86eb0004551408d80020232014c01300510dae0008af086cf0004580436580022bf21b1c001154d0d7e009860e86b3000455e435780022b5a1a6c00115a90d2e0008af4867b0004557433780022c0a19ac00115550cbe0008b0a8643000456c42d580022c42163c00116310b160008aca8587000457b42bf80022c8215dc00116350ae60008afe852b0004579428580022c5a13fc00115c509c60008aec84df000457c425f80022b32129c0011625090e0008b1c84830004550423180022b8210fc001157d07d60008ab683cb000455941d380022a920e8c0011575073e0008ad0837f000454f41b180022b020d4c00115a5069e0008ace83370004594419180022bea0c0c0011551) (ReplayFast.packedGroup 6 0xf6413496fd0af9005607e96f5001a5b5485287c7002a05063a78a2d004718bc2ae8250802b03f4041800d002a268419882d91b021c042228bfc80370034b6a90a50f8e020c08186d525e612fc260862708a6006c1fa8f0304d20d3c51382db2391006e04181030daa003485284bf0bea006c97980fd0a36008c1a4877706a20e34518814120010da600684210db50bae689859514c1094631395dc836f0034852884305d61aa207ec25101fa07640db800d2daa429460884112abd03f604181b704a215741b48eab06d2394404a800d2daa0dec3d288430eea189c9d9940107ea422c258838f01fa535a1bdc369001a5b541bd8627276650040448085089e11e21bdc00d2daa573c354868325fa126c9548455080d0da600690a502fa18bc421955e86274ed48d783c484a306dc1288627001a5b5420990a5177a557a128c1b7001a4294128868105d71a0caaf425182ce003400186a90c5e09a48fc808308d23d24aca974a849718bc28b41b98d064bf486141b7801a42940db825122d213644bc8315040906de12581b703720a6e82c80028497157404a829b0106003485290ab0916163c608824a8373157404a829b010616fc00690a50372125c24881b728aa092c017843f0a610a6e2ae80830b7e003485281b928c2515424b828b974a5ae2125c0830b7e125c248824b0aba3cd42b88dea84a3020c2459229003e515424b8ba50aba5ae2125d1811cf906e63ba81b9215613242c54023856e09540114205812a059c00681212c46004a0b3c73102cd078e006804b0f5e5b543498321027e1aec12486e3105a4d1c46b820505aa22c41894167801a02546c296d50106078c128824b2b2a059c6d8856100ca4e1c2e0850f0385059e00680951b0a078c128824b0106059c145424b81060484317849509225da4ab9824a851711a42968f492b2a1f8c27f84ed0ac2157c2e0958882cf4ce48b682ff0dbe059c77d425183c6094499c916d0dbe168a128c1e30106003404a8d852daa0484373829b04a245148a1823d0922125c24595951bd642bca84828b1442196c7754251801a3614001800d04a232c4138827317c109463d680950a5a1a4c32d86e111ae22c41289321168a087a128cdad06f201e45ad41ffa3861bca0f1d7251ed507164fa94a482df324c4c78c9082830e9c0f1823e824305bc3178f49028204840bfc08308d24eda090c62f0c4e17dc2f98121081256541ff8a88828305bc090945b267217dca7a81370c4e32cc090817f28b64ce409b800d04d2146c19582550752192c0a0416f824205fca2d800d0d52573c04190a50d06541c0ff83a9074e07140b79338838b00340bf8121214a07fc1d483a72a0e1aa434180832b9e09440b7d15b29ea07142d7821b056e05ba128c00d02fe0484a2d81ff075228b404195cf012a09442488f4905d603fc23487e285d7050c1b44251801a05fc09081ff075228b43548683012a094428a861a84a304840bf800d0d521a0ca2d81ff10864c7c128914317b61122128d143074e0034852950728b60254296895903ee050caa280b317b603942738025072613ac65041ff824205fca2d800d28961aa434180832b9e0b2c1cc81c52672094424a84912ae64bd40ff803484a304840bf945b012a003404186a90d060e640e29339108656441b0852d0d263d2412885c12c6203fc2318ca112c231d2128c49b016646dc5ed8538838b1b7c0f68dee82ff05fc0068349038a18bc7a48627001a4294b6a817f05fe048412881ff29ea0bb407f80190806565463f4251838a18bc313817f05fe0ffcaca8251228a5b7c79c41c5801a05fca2581d9038a4dac7c141d9801a0d220e2c00d214a0484421944b038a05fc17f83ff1b0a56541c18c7d04a2012c7c180ed228a1ebc0598d6b244231ca0bfd45b0243025409083a30aee0bac00685c90bba05fc2da91a102d607bc2e081d91bd624b49d388c519ce145a0bfc121074617242bb89070bd617cc313817f05d602542ed8121074615dc8a28811010637ac8a884fd06f63bea2f5c2eb012a04841d185c90bb615dc00685eb228a20440418d85145a37ac8a8855f09fa1464aca45eb82420e8c483857702fd17262bb890702423d247b58f6509fe1724a3685a38176191c2d140bbab2a02ec77d45c99e923dac78c8f651cb2229c6f593a5290a3d6a0bfc0950a5a00342af90d3208e05fc63f45778e6245b2175c90702420bac00183da85d7003409083a322da09446c2959484a30254296800d0d26012c1c18c83265a31f2090c08308d2241c204800d069245b49db8f49000a04ca04ac095120e0484041846904a2102413282eb1682032c09942eb801a0944483834885cf241c04a916c84a30484323809504a2020c1d1800308d2241c1f38b4084a304840fdc0b1051d048648381fb012b00340908095214a0bb209fc003142209a204ac00d214a048417582e704a20aa4aa282b704ca04fc09b800d012a08dc1cc8f9528ca18b45984095824209440418095245d0b9e09082510032003417340958032003404a82e7adaa098204ac26304b20adc1548095026e02c49d9801f1b6e04fc0ff82e7260a12fc1b0945b020f00343498f630446009467a8d47020d103e234808284a3094423582690c8e05643b14251a8b602c409b812103fe0034349834906c209441658f630446)) (q (ReplayFast.packedGroup 6 0x24d47b2404b801a18bc35488432b9e12440be96d50b0e06e426883a90a99000e102808312f2000c01ac4950c5e5da484f83a30632003c8ea4003804625e4001852d00160054041800d0d2600d46cc83e30a26017401287af0096307c16291c3221e0c7460c91eb0b8e24d42cc404b801a000c0118979006a00546cc851300ba00940258225048501767a48db125d613b46d3404b9e92008c00a8003006a36642898979001a5b540058693017e08846f585d908aa468c20180ff215e00943d79261063900d60058dbd001a012c011852d01061a4c01a848b092e37ac02e94490d761ae419090af065e09cc5ff405d980a02fc16a4035801636f410282f3010611a491d4023a45e0054011820505e6020c2048035092a0174316862714fe02f202ec083006a12540058015004639448d1800d214a06240c18219040a512cae782b505964f749df4035801a5b5400a80230312061c0c18219042208540418035075e0f4c02e95cf1086416403782cb04c200cc1a483a90a4210da037c083002a008c01a83af07a6003410c818300ba512c3548e510c01017682c93b2806b00348528015004606240c1800b040a518401a862f0c5a189c1a48a7f277e0d84bbe8106806b086410a800d289621ac35440238106008c01a800d27ba0d2402e8205060e10242348b4080bb0f0401b40358046005401a83ef001a4294005820500ba432c29393dd0f4601bc212842b106e10ec264858b04a101be0378023002a0174865803507ee3b2415b826104d201bc011800d00ba4f742f4803480df005402e8023001a4f741a48361006a0fbc083405d806a003401180150a3a01749d98a2d0f8e00344bc85b080bb0054102805d001a098c9ee953b0465017601a8023084a005428e83f707de0034852800b01060b2c11f8263011204f423d80fb0f1a15a409584d119c900d60068023002a002c1028525258214a49ee87a7006a098c1a497450466017416583952a62416201ac023001a0054005820501064ecc3548683086e12441e985290f4e00349ee92c10a4a42941a493e1106e08cc02e94e88047005401182830a521e7c3d38f270006002c07e4023802a008c31681948047191c001800b040a0bcc0418469006a5ca4011862f1b3601bc9c880cd29de47acbf4819680df002c00a93f10a86078a011c6512e5201bc1028015001a512cae780230596098450d856d07560ea418c825b1bb5008e00686a92b9e000c3238015010653bc15b97e90f8e28b428e8975004500d6323800304d1008e006802500165d840a0401b882242ba005c205001a002c1c681ad28ca18b41a4922e80170814006800b05960e3ca46879d0f3e08d4852801501064e7c00d848f092e035c06780f12ff20ebc26d82f90a4d006e00690a5040a002c165939f071e52343cf8235002a0be400d97f920fa0db4a9f401b840a003400582cb071e429404185bf273e00341a48205002a48c407c83108017081400a800b27e20034852939f2461002e00a800d27e2002c852820503d607c400d82a52902467418a401b8106002c248848b03e2125c00a801b0432060c23e81ab05362f1a00dc083001612440ef82a903fa006a010d1830105002e15b8083002a08140798035001a0a2cae796d508b61aa4341802300163ad4102808308120bcc23480212c6204cc9244021802a081404196ff08120bcc234924906c2081400680b50612041a005c00d214a058c1fc816522de24ac865826304ae099421f813f0a5e1254010800a8047003400a820505161aa434196d50106116cb7f897905f20d841c787c7145a1454155840d126e008a155c00d0d26118c7b28f5b0aca3d82145c62f03fb020c204896d040900d6041801b05520aac001820505e611a401a81fd0c4e09d677d9248849756549db41fd80060814179808308d2003435482650d06283c9244035801a0bcc1e0849502fa0e8c09a81fd071e0c241db9375006903ce006944b0c5e03ca009c121001a059c1f78012802b005410241b586e22dc20afc38907520e9c8cc40fd801a4ed403485ca80a71be44604015801a42942ae8014804725e418c840d121d00560af800d0c4e512c0418015092a0a2a00ac053001a005407e84d5273e0bcc0da80fd010611a45d2802282bf4e7c02980fd09aa0054041815f086a10f424a90a1049637ac9da84e30ae1057e9cf805301fa135400a8083001a09d4212817d0922057c13493b509c605d412a8cce84eb005407e800d0496171c1e4825182820092125c00d036b0e3c1a44141926a4e0c61182bf23b2355a09fc269056e1372029c0fd09aa4e7c2ad8003002a020c0298ded09222f6c8d7885480a714dc0018015051e0bcc07e808308d2008c1c783191b364edc09a40238b8e24d40114015801a0054165402387923f8a00ac00d0f8e008c00a90a52daa00bc3168c1100a6512c516874f04aa0b6c97a86d320b253ba011c00d0f8e0bcc04184690006006c8fc90a52daa146c3a7824b1459006e00696d5027d005600d800d2daa42943e3801527ae146c3178d48802b006c00696d5214a1f1c07e8083002a378c0119455036a0b6c0a041b5801a5b54852905904d2189c26686e9145a159c495874f042e0d241e98edb01ae5312011c01b001a5b54852802318ed005600d800d214a005400f81b52a6203ec13a83390f4a) (q (ReplayFast.packedGroup 6 0x2413180b11e063d24a6d824a8013059c179808308d200d413a400783e20a3cab280b1073a0f74a2a834722da0a3c7a4840f24921f8c05d904680034df40009351000e0f044a880050c6220049ff91a301461a34157804e800f001c9be928c800f00ac2448f5b013a00043188733009225245af9351005e4df41da80071b5e36b46d1861f0cf2516431d881f0272204a003c0010c621ccc04e9525081201245af802f005611a424980b3129201640048007024a3d9c30c90e721c6205c40e88190f9621f43f087cf00fa089c04d955120164d949dd84a9094e142c3da93b9224e4f44748844b0aca3a5204dce8502523ca202ccf55076a02cc02a8f6721ce5a8411d8817044e1f2c3e4805926ca026c0bd9280813b0004a92804916be4d4431883c10056124c9be800510020074051914301dd00067b5937d0782000400291a303c207540279069021a2002027d0b7005612240718268800300ac244849300924df4027892f20763a541de80a300020a9414881bd1f4203cc40583171eba40a407883af2cf5013e9be804f0efa3a62027c02b092601249be85031a1e0c0c4b3881710fa0384012877d18c20fc404e81bd019e079c86394a9024a3cb40149069009d02769d4937d207e00ac244901508d2012405981cd077a36bc1368f091ffa4c4c04e94b7047503861828f60803b038400e802f034207c200ec0e1081200741ef8469234607b40f882ff1002559485b924887bf00748d181ed008e0384055401d803a00ac07083df203639c41f290c510010f7e2049554803b07c414c80e1081211a41ef8439225e09946c583b108c639642348a55091a0a4400e8f372482546c4c4401d8a0a007402a8f5887633af47a883b11ead0f7e0f880e1085a0682070c4090d26000c9be81070106123c21c8469092e023c8a18c5d03b204841b08c4f062a136448780e107be243c09082f31cb248ec2d28f532b261f8c7a544638d3a009222dd7c90aae21ba229c69d039d003600a800c88a31a741cf4449a7ea0de20b0cb5102c24ce205bc0b701ce1fc2222c229074a21743fe89cd2e0d06d63cf897a802300440da40af802202ba000c011000100960088024887f00446ba443d802216b221dc0110b0510de0088c88886b004454a406b802201aa0aec01102b9077600881dc8857004444b4425802214f220cc011187110360088534880f004428d4403802251021ffc01109c90ff600884b287ef0044bd743f58022119a1efc01108c50f6600883f48563004415843c98022190a1cfc011073d0eae0088be087470044637437f80222dc21bdc01119a10db60088c3486d300445a44365802232621a8c01117450d3e0088bba86930044613433980222eda138c01104e1073e00881ce866300445ae4321802232a218fc01119610c4e0088bae85f300445b342eb80222cf2173c01118c5066e008819a832300440c842e580222f2a16dc01118350b660088bb485ab00445be42cb802230aa155c01119190aa60088cac8537178c95685e085173d24a3180fe850711b480b425b99f600ea12bc1870ba5047e1fe91fd023d09563a98baa847f00ec20e8f62846719a420e8952814f029c8348d4d22d507f68d180cf0a5d07ee8c38d06806b059c01a808280b705fc0c18581000608dcab981f725ea20da006c083000600341e080b103fa04d4aec81fb0625003600181fb001a0d8409581670106000caec8a0b2b2a154c6cd400d81061604001800d2bb208cca4c871300b508ce041816705e611a409f84e884175ca4b0482b480b70bac609916f203100360958083027e000c00680b3091e125c2f185e12972083c109879d0f4211542c684c108062dd441e805b208a0c7c7b141fda6fa37aa0e1c02f03b20a3a01ec00d000604ac16581fb2ac900ee7a48d8b047e070c0fe80b1007606f4149820b29ae37aa01dcf6304aa0a4c6f58e5926963d9c01d8f6b152e102401e403b852637ac72c803b26963d9c30980b10466091c148917905e625244408f3884ab0a4c6f58e5926963d9c3098f63276a18c49bf8f65052213dc79c87331e322524a54423390321f3c9a58f671d1a5c7c7aa41fd800a4a2a0e1c1c32a0a12243f341c3a6a23dac0718e592696187c0e18e792a0a3d9c7ad8f5512ce0ed433c863b102e205443e86fd1e3258c41318563122e08cc0fe91e6838710bc0e190890fcd070e071842f26a24d2c0e142518606396211fcd8b01623da2071c42f008a16d428784cb01c65bc2119c475283d08162de89e683fb124c6f540d187323e5434e8fa4815f1b54081825525ea42bcbbc83f501a202bc839905903fa19bcab241fd86be0b9423b41f180220b2a0f5cc750e6207a20f1c4191cf5077e0118d728373239435f41ab8862538208fc11f0c7d03ce27880f2832f0da400a40ad845a02b2025c5f500950656006891a83070034a25417f801a573a0bec0650b8505061088a98827f0034b6a413d85e60b9a095d133000502c63178003113602c41ef410790e2000a07ecdc1063103ee1bf878a81f317bca5340f38c462782066c37f10e502d64d1833c80df2fac1b2404b8c0a1142011c2bd0a0a062a00ac0b1000700340018d850006008c102808308d21024216800bae963d22001c00b1e92000c204820505e605fa005c003004600544bc800d0692002c04184910096) (ReplayFast.packedGroup 6 0x22d48838863069a43cc05b40a9800601d404c869d1f4a1eec11787310f06410c89b926d056e566a04ec69d013201d40018fa506fa07ac3738985013a02a43c0856a815301d437389850cb607fa04ec6e700ea08bc1688b6f2b3245d204cc0750132089404c809d00e901be0b5806e813b09cc1384099813201d404e83ab06c20e2c1d1876704e200944e086e6813302e4054836100ea1a7498a80bd23c6164404c8bdd072e47a45384099813a0e2c03a8361017a4af4070809918d5038615b809c817b02e403a83610d3a027410f838b070a1d9c53483928173027403a822f04e2087c058c38b010a0adc1a640a9813a0d8403a80a904e209fc10f86b907160e143b38f6d0b520e4a054c075045e02a405883ab17ae1ae405c8591245902e603a83ab072e1a7405c91e6816301d41b080b1017a4af464840bd80ea02c43dd822f0d7203b410080bd0166038420c8e772cd5038603a81af013a0e9c00185bf03ee0384220869d0fb503862c48665094102f60588075045e1e22058c09d071601d41b083a306ca02c42d4802481631ec40768767045e175c96b920911520a3488b87e5056e0db2054c075045e02741b080b101520e8c1b282a90ece069407687b12652165c98a88a925ae0a3496f40a980ea02f40548c94817b1ae4c0580750f7608bc45884e70bad02c61b0838b075635945ee409d86c201d40f592e110c222c4546885100eb01d404e80b1063e0de435d80eb11da46f495788cd18da2f7c88b948d035a45043ce8c9a81630c7c34e87af06f202c4636838b17be11241109261013902c6058831e816f0adc0f540afa736143a03acb5b017a10240f5831f06f207c414c80af18ce1ffc42e884500ea1b9c4b183270a8202dcaba8a42816f5bfc64b407586f20c7c0f580af0ffe217442287bd016e319c0bc81f1053202f405d807500ee274c56186e7064e559c7f3863d109d02be0f880bd06f24fc44b180af06f2089c0f5831f0ffe21840f893f1194e05ec10687bd016e101c18d8299017a02ec03a807713a6000c56181270f9a208c127869d1d7902be07680ae817b07ac1bc8c8323a21b9a057c0af192d02ee0108d8a816346f404ec2b71865026e1c597888113413c5a78c5f16a502168de838480fb08b41ba406f886a167a02eca630b8a3d2202dd6311cca0c5202cc0b30f11013e398959920c100d674b84fb2065008600480151ed201cc01d8409004200d472c8291052651b414482f305ee37ac78c8f3911023b9201ed4a705e62ab4a044035804200d4039803b08120a4ca36829105e605ac6f581ed1e7100d600480151ed10086039803b078200247b1801504b613e427980211f02394c7be93e300570a4c6fa402180e600ec0048f6309e6096c00a840900420c341798073007637ec9db84691a2a3d92010c0730012096c01d8f6309c20f0400a93571ee23d3c9ab816b03de1b2a00cc2cb017e066a004c009001737ac0038e5480130214044800908d210a421784090016123c052841529ae102c00c80211e924edc8bc94071291008605294d7091a123c0fc8a0d046a00840a186411001008605294d70262098c0f892f325d20ad200cc00b014a535c0448085001211a4217840903fa07b4a1587311e2a4922005c0090016468c0f681ef00325782005c089001211a421784090016125c7a493b722f2110c9458cf0801700242348429085e1024af0800318ba002c090401ba2a2535c6e98d388013020c72f8083008210c48bc4007800e002400cc97903b10026004800300325764041401980360d1400380210c5a0062010c0090019006e00d8009012a000c00391450bc652e42f0820f04221e7c3ce802100560d7401a83b7039500ae0038009012a000ca5c85e10f3e1e743d0802106220c64015801b0d0a00f4266850c806b0c64188923126ea0fdc2718527276a47141e18c591a2500ae09b8003228a0f3422a804703e21604206890c8043002400185e10f3a178c10794b9003604f40039145005e18b40c1835d1f064fb42c2829b027e2fa45ba92388037002404a8003000e0f049be8d7b016204d48d78319005e4d9ca5c829b03820f6c0348b328013001c004937d0c5e00660c18f828013001c0b382f30012070c0419595230500260b3813f0012001c00191450c5a060c0f8858102fe006c1054009800e191c179800906220c6499b8135078202f2004c003000e4514004862f1af6060c0f8813f02fe42bc1054009827e059c00494db07b50026179808308d204fc2c08003000e45140f88f49215e12dc25a908b08220c4418c963102fa01743f1400780061a4c1b0800702560ea41d391430b2220440ca8581010604fc6f58f4908d2122c50085bb00120a3c0b382f30712378c010950902be006428c90af07f61ea432484bb276e086cbf7808d050d0086aca808700de1ebc99d88ff11a61b8c35986b9097a0cbc0fd8bfe803352940e2801700323eda004c0070b02000c04191430b76041c26a8979140206547a488111bd60024179816b01fe15c43928f6a8013000c003914313ee020a003c1f1000e10244bc8009015e065c2c0808302c2460a004c121000e041c0f883610d2600241e0937d0c5e06540028deb0b02016c0db84d517b63d941fa80bf08b1002609082f3000e10240104007851e25e400381f1010604fc0b3846905e6)))) (q (q (ReplayFast.packedGroup 6 0xce411780c307da01ec16a80eb056e0da2027c04d00de030c23480830d420d3c3d6804f05d6037c11085b9243627c41c38e0106fe0b6401285f90e4623fc39d8e3b105610d41848d5f0539013e037834f0d4201340618077009e0b642d0876510aa1c8c7d988fd1202226442b888500fa0c4c241808718be11fc1a8407d8e7e14cc103407780de0d3c350804d086e0b544d7837d10b6237caa3802480eb1ebc2dc83870a56235c48091de80df11a40418114809f11a404191450b7a0e3c0278854809b01bc1cf8181009a01d40ab81bf01f6497a037c451073e1ebc02681bf070e01d40ab85a5259a23fc469806e80eb01d403b85bb22860e7c03a807729320cf435c808480ef01340df803900fa01dc0e880550866562a03ec04d037e00e42dc8451018e0e841c3839f030207c407b89af13b60334430885b067a221446f90af26321104282848080ef01340df80390b72037c2288083018e0e1c7008389056e10f203ac04d037e07d4112839e809b01d402a804d03ea074403583a080df23b415b8240809b01f403b80750e620e8402a81d10e4a1f14037839f0f5e454404180390d3616cc3c290610b7a055c257833d18be079402683be80fb01dc03a873100aa0744392839f02ce450c2e08373007101de1d0807500ed01be3b3836300de01e61c5914480eb01f40c0837d00f201d41d04079873e01e419e86b900fa02160c0837d08a2487a03cc07900fa06041be839f2932055c0e8942510b6237c17d83a080fb07441c7839f08a20adc12086bb228a07d41d085450b525122037c06f074101e603c8085228a00e41d0818106fa01f40378362810b0e341b1838f06c200e41d0807d83020e7c4f4953880f30e7c01c81f50f761a7c1d085a703a21c8c2a2954b0ba21e5c45588df1f6501de0e8806f06c61d9c02a8181073e1a7449d406f80de06041cf869d00ea08dc03b85910b66167401c81570d9e4bf49978079040a3f041c6919700aa04848fb87290e16410a03cc39f00ee16440c0806f00ea08dc34e81d10e460e7c3ab865b066a15642f14077873e1a74037818103a21c8c0a94075991e07d2037c37d030101460f683108027004c2e0805080d7173c747806b0e4e01dc03e88ab115e237c469806f0f1e0baa037c7270a8a01bc179873100f201dc03e88ad00ea58c444984c7010a16a428340858b9e051c28080850b7e40f2042c003007240f48218575050501d6393854500ee01f445688eb200a434c03a407985e61cc403781470a8a1edc2e7872700f201d480288ef116216a42e8407d845e248203ac1d300ea0be203cd317219615840048421084e0a2a037c5450e4e16a4037848711e622b445488b5112623ac44388630a124014263807900fa41740c0407d8b9e41745b082d50e9a062498b90cb07c61584a4a963d16ed01e62a285cf0aba1c9c1798731206d01be03780778b521c9c2a287b7073e174445588af11be234c3c7406f8e4e15142d4822f11e622b4475900500ea01bc17c40758b524afa037c8930a12131c17987311d361d840b585cf207a40dc2b0855d0e9a062498b93072c7a0adc0e3406b8e4e0bcc0de815b02d63b1c74d404f8b66013a02ac05503d601d437387c5000e01bc500930100ee01e45bc8403193e009403587650f6a5d1c64e873f24fe1aec6b340798e461b9a03bc07500aa07ac50087310832410a037c077000e1b9c391806f0e621a74821407780aa07ac373807d004a2f643da8221011501ae02a81eb0dce01f463f802521d2359a02ac39b00aa01ac00380d080d701541d5806b010a1b9a035c6e7066201d4398805500fa2cb48258b552b3e490c87b85b717aa40f42dd8b5880ab01e4204807d00ea02642528c5f0dce0154acf8b5516ae0224b8d405580ea01e404c87b30dce1cc462f84a5037a102403e839b00d601540f48c9c80ab08b41d2885d11d622643fe854102f653fcb8492d1079e4c74160805500ee195c1f587f5219902661be807d045a02641b2809d190e0f5c648409d813201d45a986e700f257642ac816e81330df403e82cf0dce0df403a807900fa08b404c82ab2bb2156401280c9064102661be87b3114201f203cc6e700f201f404c865b07d102665a789c900f21ef403e837d2dce216c46f822d08560fa4b4d83410cb2195c35a871d0ea6204c0548444810b549c0124079810e0cc4012854b00fa01e43d9844480fb0dd403a807d0b220264a5c808500f9026603e8099013a02c4042c085043d02c6058827081331b9c13880990706196c2968fe703d50266296807d0dce01d42ac83930e620e04acc859d0b6e16cc39f816d043e08c4a4c915102421f143c1883b03d502162db839280fb1b9c03e80bd013a09c415b834d0d76021434e94970716233c04c821e817b01f41b0809da28a01d204cc8df0bf20e4a03ec27103d61a741be82d3045201f203ac075013a02640f580bd1f36009205ec09d0661026604e8099066102e6117929f2a0502663738075056e0274138836d01d608bca8188af0fda04440598099016f000c6fd40a9903e5b1204ec69d00ea089404c8003013a3e941be837103d602a410f8385046a02dc05c822b06e902e6aac9819220e59ac456827f069a1e6444c92f302065bfc1f1930302e60e0205bc07506ea151c1c9409d80ea02741c183750d3a1eec11588f70aa2) (q (ReplayFast.packedGroup 6 0x47fc69c409992f228d202dc09900b6027c041c0670546020c8a281f0813f00344bc89031a71026602d80770106003451a4083813a0d1c343942c80b725240278055013a016c04d8263005e25e40068099220a020a04ec2a303e20e243434083ad22003415e810f08b635ca02dc04f00aa04cc02d81f107121a1c16f405b8266016a033c09d01060a8c0f8868707160e241a3805500ce45ec446894880cf019c04e8083054607c43438347078e0e2402a83a9013213048cb90ff0181027600680b680cf000c0068dfb00ce020e001806f801a5afa033c2a321c22a745cb81f108760ac41d480a723c90036006806700f60ea41d3806f0d0e45e2037c0032542020a033c00703e2016e1519178801b003403d947d001a4514037404f861e0bd402a400d801a25e40f882a3100100360068077011207c4151826304ca0ffc1fe91a300ee0784858809d01062002006c26304ca026403381f1084a0ff420383ff04b20a8c02d81ed03e63d7404d813b009e1e740068001013a020c04d86910c6656e44878f4700fd027606b80cf00510036006809f1452027204fc00d0782012401480cf00723b9c1448f811cb23b647b1823f152d016e627809b00ce07c41518259084a099404c8399072a28c4170805b1022147c04f405b8136019c1cc839505c228c404c81f10546101c131826501424df4000805a814307c4151825904ca109404c8007013f1a44319835e80b7117404d809d14520eec024805b254e03c204ec14b1cb2255476c8f63031e0952033c26501320adc044807b07520e9c04d809d042e0864033809f014202a436680b101be13d405288110c6611c41cb40a9815202c61c7808a8153022404d82b707520e9c04e821701420cac3d4875f04ba019c132809f01ca0b3403d83610132092406f845d09ea25a405480b1000618cc20985c7014902c6a4c8025063a3ccc417884d0686332415c918717dd02a6054949900b63672054c0030c66104c02d92b4814301ec9cc833b071e1174bd3409d8112026c1d383a900f60adc04e821b06520cec98d409d8112026c1d39545075201ec15b82150142076c2e984f50376037c058809d0b7615e48b58a5f06561ea43598d9d015102c60ed80df014213d404c80a48153009442a831d0a221a748de966b1995029624c9143000502762bf83f081370c54a53805481330264494809b125245e204dc48f2bf50266494809901be026a04cc099013a1e8421297030e6102760548263013200bc04e80bd07fd027605880a904c60264494809d014a10142b981ed1eba079c062840701921a2c06380cda35e00e2064c02f0106558c1c882f3019200e47738289142a4904a8f946c8193050433880c79f96130a062c0a9013202f61c78730816302a4041892903e65afa054c0831252200204cc09d04ca029406e804701be1014bac892900ee044c0f380a9084a101c1ff804f01321e7402a96fd062a4dd48ce94bb293502a604e80a501ba011c03b80df071e01f204cc0a501ba011c202811301310276494809b81065afa04cc2f3294e0bb48408f86809f03f402a8969294d00e602780388117022403e407980f20226028805528ea022409b87311e290226a378051a346011c03d8235071e5234a8e81d502c61e7c3ce8003056e022410c809f08ca0f544bd852300ce00cc91880510c0a17dc38b84c5174a157411c4089a6d2058c0ea81ef008e086c04483d500520ebc8348ba50aba00cc62d4089800607bc06780a5023e399a042c009028901ee009838900f60e2c22e90de80f701ec009838900fb4ce402a406b80d6157203dc01307121cc2009c013056e06b4013879d06ba51ac3cf812300f6028c0ba818505c6015487f810d007901ee00981ad004e1e741ae82b728d618142fa85fd2f6645140018123046a5cac03d8013056e06b4013879d06ba51ac9ef807680f707bc02380d927fe53d421882450931004e8d18077056e451400180130956200203cc73100ef0c0418c80548027451415b8455005e042c037946b002609a487f879f122a15ba037c0031001004e22a946b04d217f487f95ff04c10046026802500260044175838700de0b643b2819f2e3220241a78901126101be037801105d60e1c02680bf0026013c01c85bb2212218448c914305a901be00882eb009a09cc19c406b889e0fbc02594c32eea12f426784d107e6046482c8fc68023004c0378339002243e416a4011846a01bc19c87b1009a08bc0098025009e00e41a788f300d61c8c45488ab00aa445c46f838f00ee00441d682b70f3a0da4b7e80eb04d60a7c3cb80c51f6501de012834f00d601541c78723009a08bc70287650ece0b641bf85bf0136244c0eb8fb880df013c01c8a01009e004c012804d086e0b544d7837d10c2216c44488df00de0b643b288f9069d01be1be80390b820094026949906a203b41a7870511f20dfc3cb924723cd004e01285b705d616a419c8591009e00e4026834f002657648a18559086e0b54189837d0191004e0278039004a16a419c859d05b252642db82eb010e004c3e280790bca5c0c2af8055136a0572009c025069e1524026804f007216a419c859d05b252641a887230f5a03b42db82eb035e164421b82d506fa488416480b305f246d462b840725920ccc02a8391064a58ec9978013087d013e026806f009e) (ReplayFast.packedGroup 6 0x6c2ac8019004e0094288800d00121eec01882c503520adc1ac8973010201ac12f859308de22b447580290caa498caa481b080530fbca61804b00e232fc21c83d107a60d7c27784d3005100c629684090036156400c8027004a470c1f7850b08121a74003800d1da655d47fe40258a22142c15b80252ab24cc4454888700622f148e181768063114c8e18bcd0a1600348e194952aea556ca9d8bbe804b0b9401282cb05b6073cac288a9222e221c8d9923305ae198a013c2b7004d00662ac852d003200e4026801110aa00c401d8ba100d6461c5d9403b8022013405f84850f1100c602680bf0022470c3dd85ab00a6082484a80e901ce00c40a78409056e24fc52c40198076006c29682b7007e01a40aa8225056e01a42d580190f6245f41c38d88807f14b42ac848500760adc006801b2a76015c02487b700c205542d588f3115a22a445587fd222e201488a8063007e0642031c5ab001a54ec15b8063007e0d5a031c52d23860034a9d8559090a25cc14a807b00c60d2cc0c80a10fc9018e006953b0ab201ac137838726110186006953b004a0c748e182c3012e0e2404840578ab21214285852d06de067403087b7231238d4012831d00ae01fc8e182c3057605e4031806b058d018603481550b560182034c025063a470c15f4061833a0dbca458803100a212c45585d50f221eec8e582e6809301840aa8049187a0dec8e1836680c3009418e91c3057101263db85ab11e622b43fe911506d600fe05f82088077156400d803b1aae00943da82430a76121400682b7063a54ec35d80eb197205e43a081c9007e0e240d98cca807f0e1c18e8de700f64da4b2e8cca8077007c006953b0ab2006c216802f007602dc00382b707520e9c01f816b28c20e24052403f800e026c04f81de80770adc0aa801b000e468c03d93691c91009e59582eb009a470c59d401b8036009c02c401b801a0e2c01d803f003609f413d841f07ba09a201fc38f071600ec1d482350c0e01540068009056e00cc13d8761294d00eeafd8027856e00fc02a8089001a00ec03c8027023500fe03d9369000e0e3c400403b811200340198dc70115009e00480332671007e0048066802f006c7b18017007e02a4003800d04d201cc01d84171c45005e01f80072d7e00fc00b918f04ce006c05480070fce32d200bc027083e00bc1fb8267003602a4006809b068e0a040078017003e0bc4a9d96f918b100fe013803f083e00bc0248be5291e0d1c04d4049807e00bc013800d00c2012412283c90ad201540f6933880c300fc3448267003602a40068061056a085c10989ad07cd018601f868904ce009c00d80a9055a0f9c3fb8257080100fe013811b003602a46cd801b015215cc01f90af010601a40248027054a028c2bd86031eb900fe08d8027803601b4042805900820514046806500c2115c01391f31e721494aec8ba5010d009e013801b007e021402c8041011a115c234806506ee02a4003811d06460a4417e809318e2196c0538fec8127021401f801b015201040138007002202342aa8065052231c2042c0a9003600fc6cd80a9003600fc0369525000e1984003823280db00fc00d8027000e287c148897e807f001c6fd80a90036099c04982a5005e01dc04c83f7021a01b44c894f5048a0f9a00dc007001600fc042801b005e0c648d183f903c2157c86b818712fa2002042c03f0016003462780b1010a00cc059841f2316001c8bc40b3801602c404280668163003401f800b023600cc0f9838d189e0004003809b13c63a0c9ba846301b500fe005803f0036003408d8268807f015401f800a815b001c6f582932a6d006e00d80928153045c0038f688037019c03a80a9015a11ac03a804f06aa0164020973f03560a940568075009e0d4c03b870d08d60f74153801b01624bcca188771110615842ef94ea8163158497987d680374d441ee800720fe02c42b085db003502c60038498815b01d41ee800d05021814054804f08d63a0c17840a9800e0ddc6fd40a797da3ac2052c2a12d7d02861468dea813f0404082406d854a01b41e6409d801a00ca04cc3111e2a0152043c00708e501b60f090d700da25f2041c0071db2052cb5f841b083a3d240008ef4804f009c0038d8b1ed21a740ee4027804e01d608d800a804f009c006805906ee01dc0278075028a212422b853f08d61c3417881ad1786150a03acf6300b221240328267004e0004aca405b800e37dc1498f9080b3001c6fd4027810e016c02c87c500ea009c66382b718965a5436b407580b6094c08b8087181212b403a8221230e1e246818d1f2932342a02cc05b001a07c4041809900b202749798f3907b20194505884919150276003809c80b30264041800700b20276bad8dfa80b3026402d80871e72282c1be8cbd066e335464580ad00b102661b0808303e2016c08b8087000e00341298cdd015a44e433e885b1a1620a4781826b052e02cc1d984ad0b824bcc26f84a28107021c033865504a60fa466e406f84a23e02033c00d04d1016e6898d2304a608bc5238087022e16a45b7922d05a21adc35a86150e3e0662006c007001a1c6c03780830142026a006c05b00ce003451a897900b601bc033c067001a0a8c04181f1228a027402a8731025d016e02d800d0142026404f40a180ce0a8c0f89145013a179a04fc00d0316))) (q (ReplayFast.packedGroup 5 0x92a004c021001200748a2801e803b046c1ee8009003e182c15b827b2bf500260048c3700125d6c00e8059071e007a00ec009003a00241338deb08c25654131800300e60f7401c851100461c6c184889f050a1eb42aa90bb0b9a239404080bf0529008e8ea809a803b000c2e681b88013000c00e80230912007c03d804508d60f7408d82b704f60c640048631088e25ea011c01f003a0adc9b083dd00060c641c4827b0ac2150c909401d88d60f7400e804129ae046c00f807b2e0606d4004401d804611ac13382f308d2000c251849d0ac25eac7a487e3003a4eda011c3dd05e60c6408d801f056e0e2413d846900063d2401187e2803b00d420b8e5c802b01dc1e68800802304641344005804e0f04017801d00aa0044002802c802300a401783c1003a01541228deb085a4d2c1328027006600542118655235e01dc01c804d00220f141b087b50062153c97980b5029203d422088d9093e218c2c896e7284e2dea018c09b00ee0e2442a89170445009e014842d0066108c0178027006201dc04d838f02b2068a018c027005210b41328015011200c2013c03b005210b4132802f002a009c018403b8052108c2a7842d269609940178033002a18ac1e08077013603341e9801d004e01541c689170fe62e942268279097100ce014842d002a108c315934b0b9e00bc01995d92f3a00e49b691a51ade026c1499631077100ce014842d226609940178015004e2f8c018c0cb1bf500a60148003005e009c72f4029805244cc00f40298ac2023c8c7807d01aa023c8c78077002e07c421d87c50c16450c0c985bb07c1009e1e0824500aa007600e82fe804b000400f801b02d5007e00b81f08013002403b401d800a4ce200cc1f10002005a004d6d7009d000600081f10012007c213842d005e4bcc00e80190fce001c89781f1053200341d88e2c8033001c50b40018052009415b801b001a00242049145072e0bcc01980190002468c06f936908d2001c9db9689004d00660068025228a0024014801b006608f415b80192bf609ec7ba960514665184196809a8053009400d807b228a0e2402a873102d6001c07c96be804f01bc92440258aba006600d852d0ab200640138025183e30a40148031056e2f22018c3490f6a262c0d38511001a1aec075953b17ce05e43a0873902e242fc1268f890dba5704096833f0cee1c0c34c93e68053195400f40258a5a006c2ac8019004e00340048409004a00c416581cf00761954014808113860adc172403b8596073c1f7850b001a0024204852d007600a404080df0186270c70a95751ba100ee0e782cb000e0634b7f82e505be02e2018c52d0812) (q (ReplayFast.packedGroup 4 0x158200cc00f00120064012809503e202246fd40198042003c004801903e201440958dfa803307c48a28150801f002403b800301390026004830728ea50ac0078019060e0d1c6ee828080330024183802500aa04f4b5f40098006027400e80190012001c00d80551102396418189548037001c897800305660bcc123881d10da3d241e5907108d20f945144019801200747a48021003201ec000801b01be11741fb84692e960bba00ec02104ca3d24004801d00f6007c04582f3071e1f8c23480de803f245c6ce401d8812007a004c0071e9200742048003000200240148d7700de3d8c0068293243221fc6e5401d803a0bcc0b38e5900de0c0c015401d800e00747a48023004e078c014c00928d9009e60987e28047000c1ad91010fc50076010828f00463d249db946d003a2392011c0550006007c00b96bf07120e9c08480ac8043000c033401da20a5ef402e400994ae0a4c51c4003804200741bb800300aa01d4004401d803a000c057401d803a000c398401d87ba11ac0018055007a57ea004ce5905fa3ce2001c0730176000c004801f02d24512001c01d0012010c00180230782132c01b80aa804701cc05d8003003a099c00482f30a1e135c22f805f00ca565409a93b70b36239200ec0730176099c004850f00ca11a417981350782) (ReplayFast.packedGroup 3 0xc04e800b00020264627809a800300040028020800300040038021005e00246fd947100ed0006010802f001e005c335866f0012003c00b8319026e00341798003003200540b2800105c209dc0084001801e005c0008409000e002406993750c0a004ca478800802b001c00a8dfa8033002400780170812000418c800d05e60b741858c770026053402381e103aa0fe41014013800e007410e946c801f003c09b80090032006c01282e9012a07c40098dfa8037003c00c88270012000c179801b03e201440958d69225e091c40e886d0006254c701866929920076731805a803700240f891450002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37474 : (runProg 6 (evenMask 217) (s37474,get4 s37474 0) p37474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h40 h62 h76 h82 h84 h86 h88 h92 h104 h106 h124 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6465 u28 28) u40 40) u92 92) u104 104)
  have u95 := (R (R (R (R Z6466 u28 28) u40 40) u92 92) u104 104)
  have u47 := (R (R (R (R Z6467 u28 28) u40 40) u92 92) u104 104)
  have u111 := (R (R (R (R Z6468 u28 28) u40 40) u92 92) u104 104)
  have u18 := (R (R (R (R (R Z7231 u28 28) u40 40) u82 82) u92 92) u104 104)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s37474 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3445,Z7782,(R u1 Z3 1)⟩,⟨(R u15 Z726 15),Z4480,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1813,(R Z5150 u106 106),Z1813,Z1813⟩,⟨(R u113 Z2532 113),Z6990,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3665,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1074 u86 86),Z4676,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1949,Z5546,Z1949,Z1949⟩,⟨(R u113 Z2731 113),Z7135,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3878,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1307,(R Z4847 u124 124),Z1307,Z1307⟩,⟨Z2154,Z5758,Z2154,Z2154⟩,⟨(R u49 Z2929 49),(R (R Z7461 u40 40) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4164 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u22 Z1517 22),(R Z5012 u76 76),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2338,Z6747,Z2338,Z2338⟩,⟨(R u62 Z3196 62),(R (R Z7687 u28 28) u92 92),(R u62 Z3196 62),(R u62 Z3196 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,Z7814,(R u65 Z29 65)⟩,⟨(R u15 Z760 15),(R Z4528 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1846,(R Z5175 u106 106),Z1846,Z1846⟩,⟨(R u49 Z2549 49),(R (R Z7018 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3735,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z4736 u76 76),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z1975,(R Z5568 u106 106),Z1975,Z1975⟩,⟨(R u62 (R u22 Z2773 22) 62),Z7160,(R u62 (R u22 Z2773 22) 62),(R u62 (R u22 Z2773 22) 62)⟩⟩,⟨⟨(R u88 Z396 88),Z4008,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1361,(R (R Z4887 u106 106) u124 124),Z1361,Z1361⟩,⟨Z2235,Z5783,Z2235,Z2235⟩,⟨(R u62 Z2976 62),Z7584,(R u62 Z2976 62),(R u62 Z2976 62)⟩⟩,⟨⟨(R u15 Z631 15),Z4332,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1629 u28 28) u31 31),(R Z5032 u76 76),(R (R Z1629 u28 28) u31 31),(R (R Z1629 u28 28) u31 31)⟩,⟨(R u62 Z2356 62),Z6847,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u127 Z3250 127),(R (R Z7714 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R (R Z7831 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4574,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,(R Z5457 u106 106),Z1871,Z1871⟩,⟨(R u49 Z2610 49),Z7062,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z262,Z3774,Z262,Z262⟩,⟨(R u88 Z1218 88),Z4755,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5659,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u63 Z2823 63),Z7349,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4070 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1469 u31 31),(R Z4957 u76 76),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2252,(R Z5818 u106 106),Z2252,Z2252⟩,⟨(R u63 Z3025 63),(R (R Z7640 u28 28) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z688,(R Z4362 u124 124),Z688,Z688⟩,⟨Z1712,Z5092,Z1712,Z1712⟩,⟨Z2389,(R (R Z6894 u40 40) u104 104),Z2389,Z2389⟩,⟨(R u127 Z3298 127),Z7735,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,Z7851,(R u65 Z116 65)⟩,⟨Z969,Z4630,Z969,Z969⟩,⟨Z1919,(R Z5504 u124 124),Z1919,Z1919⟩,⟨(R Z2671 u20 20),(R (R Z7116 u28 28) u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R Z298 u86 86),Z3848,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1268,Z4817,Z1268,Z1268⟩,⟨Z2138,Z5720,Z2138,Z2138⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7423 u28 28) u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z484,(R (R Z4116 u76 76) u124 124),Z484,Z484⟩,⟨Z1500,(R Z4980 u76 76),Z1500,Z1500⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z5869 u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u63 (R u62 Z3125 62) 63),(R (R (R (R Z7667 u28 28) u40 40) u92 92) u104 104),(R u63 (R u62 Z3125 62) 63),(R u63 (R u62 Z3125 62) 63)⟩⟩,⟨⟨Z708,Z4432,Z708,Z708⟩,⟨(R Z1763 u106 106),Z5112,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2501 u104 104) u111 111),(R (R Z6959 u28 28) u92 92),(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,⟨Z3357,Z7758,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,Z7793,(R u1 Z12 1)⟩,⟨(R u15 Z732 15),(R Z4488 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1818,(R Z5155 u124 124),Z1818,Z1818⟩,⟨(R u113 Z2536 113),Z6995,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3686,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R Z4688 u124 124),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z1957,(R Z5552 u106 106),Z1957,Z1957⟩,⟨(R u113 Z2739 113),Z7142,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z354,Z3882,Z354,Z354⟩,⟨Z1321,Z4859,Z1321,Z1321⟩,⟨Z2159,Z5765,Z2159,Z2159⟩,⟨(R u113 Z2943 113),(R (R Z7472 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4174,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1527,(R Z5016 u76 76),Z1527,Z1527⟩,⟨(R Z2343 u111 111),Z6791,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u62 Z3200 62),Z7691,(R u62 Z3200 62),(R u62 Z3200 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,(R (R Z7819 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u15 Z764 15),Z4536,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1853,(R Z5188 u124 124),Z1853,Z1853⟩,⟨(R u113 Z2569 113),Z7022,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1161 88),(R Z4740 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1990,Z5574,Z1990,Z1990⟩,⟨(R (R Z2801 u86 86) u126 126),Z7165,(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4022 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,(R Z4901 u124 124),Z1381,Z1381⟩,⟨(R Z2240 u111 111),(R Z5796 u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u62 Z2984 62),(R (R Z7598 u40 40) u104 104),(R u62 Z2984 62),(R u62 Z2984 62)⟩⟩,⟨⟨(R u79 Z645 79),Z4340,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u88 Z1647 88),(R (R Z5039 u76 76) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u62 Z2360 62),(R (R Z6864 u40 40) u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),Z7718,(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,Z7835,(R u65 Z68 65)⟩,⟨Z917,(R Z4584 u124 124),Z917,Z917⟩,⟨Z1894,Z5470,Z1894,Z1894⟩,⟨(R u113 Z2632 113),(R (R Z7075 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z269,Z3800,Z269,Z269⟩,⟨(R u88 Z1228 88),Z4760,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2084,(R Z5688 u106 106),Z2084,Z2084⟩,⟨(R u127 Z2840 127),Z7361,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z460,(R Z4080 u76 76),Z460,Z460⟩,⟨Z1479,(R Z4963 u76 76),Z1479,Z1479⟩,⟨Z2256,(R Z5839 u106 106),Z2256,Z2256⟩,⟨(R u127 Z3061 127),(R (R (R (R Z7645 u28 28) u40 40) u92 92) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z692,Z4383,Z692,Z692⟩,⟨Z1733,Z5098,Z1733,Z1733⟩,⟨(R Z2398 u126 126),Z6900,(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨Z3317,Z7744,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z4638,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z1924,Z5521,Z1924,Z1924⟩,⟨(R u84 Z2680 84),(R (R Z7121 u40 40) u104 104),(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨(R u15 Z305 15),Z3859,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1282,Z4821,Z1282,Z1282⟩,⟨Z2142,(R Z5725 u106 106),Z2142,Z2142⟩,⟨Z2886,(R (R Z7430 u28 28) u92 92),Z2886,Z2886⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4138,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u22 Z1505 22),(R (R Z4989 u76 76) u124 124),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2313,Z6721,Z2313,Z2313⟩,⟨(R u63 Z3136 63),(R (R (R (R Z7671 u28 28) u40 40) u92 92) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z712,Z4448,Z712,Z712⟩,⟨Z1782,Z5127,Z1782,Z1782⟩,⟨(R (R Z2505 u104 104) u111 111),(R (R Z6972 u28 28) u92 92),(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,⟨Z3392,Z7764,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R (R Z7799 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z743 79),Z4502,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1826,Z5160,Z1826,Z1826⟩,⟨Z2541,Z7000,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z199 1),Z3706,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u22 (R u18 Z1094 18) 22),Z4700,(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z1967,(R Z5559 u106 106),Z1967,Z1967⟩,⟨Z2750,(R (R Z7152 u40 40) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3903,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1336 u82 82) u92 92),Z4864,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R Z2214 u47 47),(R Z5771 u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u113 Z2953 113),Z7485,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z586 u28 28),Z4180,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R (R Z1548 u86 86) u126 126),(R Z5021 u76 76),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨Z2348,(R (R Z6828 u28 28) u92 92),Z2348,Z2348⟩,⟨(R u63 Z3232 63),Z7695,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3540,(R (R Z7823 u40 40) u104 104),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u15 Z768 15),Z4544,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1860,(R Z5424 u106 106),Z1860,Z1860⟩,⟨(R u113 Z2575 113),Z7029,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z244,Z3762,Z244,Z244⟩,⟨Z1168,(R (R Z4744 u76 76) u106 106),Z1168,Z1168⟩,⟨(R (R Z2002 u40 40) u47 47),Z5581,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R (R Z2805 u86 86) u126 126),Z7170,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨(R u1 Z426 1),Z4034,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z4910 u76 76),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2244,(R (R Z5800 u106 106) u124 124),Z2244,Z2244⟩,⟨(R (R (R Z3014 u106 106) u124 124) u126 126),Z7618,(R (R (R Z3014 u106 106) u124 124) u126 126),(R (R (R Z3014 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z656 79),Z4346,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5045 u76 76) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u62 Z2364 62),(R (R Z6868 u40 40) u104 104),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u63 (R u62 Z3267 62) 63),Z7725,(R u63 (R u62 Z3267 62) 63),(R u63 (R u62 Z3267 62) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3594,Z7841,(R u1 Z89 1)⟩,⟨(R (R Z940 u17 17) u20 20),Z4604,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1900,Z5484,Z1900,Z1900⟩,⟨(R u113 Z2636 113),(R (R Z7100 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z284,Z3828,Z284,Z284⟩,⟨Z1239,Z4765,Z1239,Z1239⟩,⟨Z2122,(R Z5705 u124 124),Z2122,Z2122⟩,⟨(R u127 Z2849 127),(R (R Z7379 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z470,(R Z4092 u76 76),Z470,Z470⟩,⟨Z1483,(R Z4970 u76 76),Z1483,Z1483⟩,⟨Z2260,(R Z5844 u106 106),Z2260,Z2260⟩,⟨Z3082,(R (R Z7650 u28 28) u92 92),Z3082,Z3082⟩⟩,⟨⟨Z696,Z4406,Z696,Z696⟩,⟨Z1750,Z5104,Z1750,Z1750⟩,⟨(R (R Z2475 u40 40) u47 47),Z6929,(R (R Z2475 u40 40) u47 47),(R (R Z2475 u40 40) u47 47)⟩,⟨Z3321,(R (R Z7750 u40 40) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z139,Z3642,Z139,Z139⟩,⟨(R u22 Z1031 22),(R Z4654 u106 106),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1932,(R Z5530 u124 124),Z1932,Z1932⟩,⟨(R u84 Z2692 84),Z7127,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R u15 Z320 15),Z3864,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,Z4826,Z1287,Z1287⟩,⟨Z2146,(R (R Z5736 u106 106) u124 124),Z2146,Z2146⟩,⟨(R u88 Z2900 88),Z7436,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4146,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u62 (R u22 Z1509 22) 62),(R Z4999 u76 76),(R u62 (R u22 Z1509 22) 62),(R u62 (R u22 Z1509 22) 62)⟩,⟨(R Z2318 u47 47),Z6727,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3164 127),(R (R Z7676 u28 28) u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z716,Z4456,Z716,Z716⟩,⟨Z1797,(R Z5136 u124 124),Z1797,Z1797⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z6979 u28 28) u92 92),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3399,Z7768,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,Z7803,(R u65 Z25 65)⟩,⟨(R u79 Z751 79),Z4520,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1833,(R Z5165 u106 106),Z1833,Z1833⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7012,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3719,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1129,(R Z4716 u124 124),Z1129,Z1129⟩,⟨(R Z1971 u104 104),Z5563,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u22 Z2766 22),(R (R Z7156 u40 40) u104 104),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u88 Z385 88),Z3990,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z4876 u106 106),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2223,(R Z5777 u124 124),Z2223,Z2223⟩,⟨Z2961,(R (R (R (R Z7571 u28 28) u40 40) u92 92) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z619 15),Z4320,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z5025 u76 76),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨Z2352,Z6839,Z2352,Z2352⟩,⟨(R u63 Z3241 63),Z7702,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3555,(R (R Z7827 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R u79 Z792 79),Z4560,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1867 u104 104),(R Z5436 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2596 49),Z7035,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z256,Z3767,Z256,Z256⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4748 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2019,(R Z5634 u106 106),Z2019,Z2019⟩,⟨(R u63 Z2814 63),(R (R Z7300 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4050 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1393 u95 95),(R (R Z4914 u76 76) u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2248,(R Z5809 u124 124),Z2248,Z2248⟩,⟨Z3018,(R (R (R (R Z7636 u28 28) u40 40) u92 92) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z660 79),Z4354,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5052 u76 76) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u62 Z2368 62),Z6886,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u63 Z3271 63),Z7729,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,Z7846,(R u1 Z101 1)⟩,⟨(R u84 Z950 84),(R Z4616 u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1907,(R Z5491 u106 106),Z1907,Z1907⟩,⟨Z2658,(R (R (R (R Z7111 u28 28) u40 40) u92 92) u104 104),Z2658,Z2658⟩⟩,⟨⟨(R Z294 u86 86),Z3832,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1262,Z4803,Z1262,Z1262⟩,⟨(R Z2133 u106 106),Z5713,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2859,Z7394,Z2859,Z2859⟩⟩,⟨⟨Z476,(R Z4104 u76 76),Z476,Z476⟩,⟨(R Z1495 u95 95),(R Z4974 u76 76),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2273,(R (R Z5850 u106 106) u124 124),Z2273,Z2273⟩,⟨(R Z3094 u28 28),(R (R Z7659 u28 28) u92 92),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z704,Z4422,Z704,Z704⟩,⟨(R Z1759 u106 106),(R Z5108 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2479 u40 40) u47 47),Z6940,(R (R Z2479 u40 40) u47 47),(R (R Z2479 u40 40) u47 47)⟩,⟨Z3327,Z7754,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z159,Z3649,Z159,Z159⟩,⟨Z1065,(R Z4662 u106 106),Z1065,Z1065⟩,⟨Z1942,Z5539,Z1942,Z1942⟩,⟨(R u49 Z2706 49),Z7131,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3874,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u18 Z1297 18),Z4833,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2150,(R Z5754 u106 106),Z2150,Z2150⟩,⟨(R u49 Z2914 49),Z7442,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z518 15),Z4155,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u62 Z1513 62),(R (R Z5005 u76 76) u106 106),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2328,Z6738,Z2328,Z2328⟩,⟨(R u62 Z3183 62),(R (R Z7681 u28 28) u92 92),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z720,Z4470,Z720,Z720⟩,⟨Z1808,Z5144,Z1808,Z1808⟩,⟨(R u113 Z2528 113),(R (R Z6985 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3418,(R (R Z7778 u40 40) u104 104),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,Z7786,(R u1 Z5 1)⟩,⟨(R u15 Z727 15),Z4482,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1814,Z5152,Z1814,Z1814⟩,⟨(R u113 Z2533 113),Z6991,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3670,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1075,Z4678,Z1075,Z1075⟩,⟨(R Z1950 u40 40),Z5547,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2732 113),Z7136,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3879,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u18 Z1308 18),Z4849,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2155,(R Z5759 u124 124),Z2155,Z2155⟩,⟨(R u49 Z2930 49),(R (R Z7469 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z551 79),Z4168,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u62 (R u22 Z1518 22) 62),(R Z5013 u76 76),(R u62 (R u22 Z1518 22) 62),(R u62 (R u22 Z1518 22) 62)⟩,⟨Z2340,(R (R Z6772 u40 40) u104 104),Z2340,Z2340⟩,⟨(R u62 Z3197 62),Z7688,(R u62 Z3197 62),(R u62 Z3197 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,Z7815,(R u65 Z30 65)⟩,⟨(R u15 Z761 15),Z4530,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1847,(R (R Z5176 u106 106) u124 124),Z1847,Z1847⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z7019 u40 40) u104 104),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3737,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1156 88),(R Z4737 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z1976 u104 104),(R Z5569 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2782,Z7162,Z2782,Z2782⟩⟩,⟨⟨(R Z401 u104 104),Z4012,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1363 u28 28) u31 31),Z4890,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2236 u111 111),(R Z5784 u124 124),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u62 Z2977 62),Z7586,(R u62 Z2977 62),(R u62 Z2977 62)⟩⟩,⟨⟨(R u15 Z632 15),Z4334,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1630 u24 24) u31 31),(R Z5033 u76 76),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨Z2357,(R (R Z6849 u40 40) u104 104),Z2357,Z2357⟩,⟨(R u127 Z3253 127),(R (R Z7715 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3574,(R (R Z7832 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4576,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1873,Z5460,Z1873,Z1873⟩,⟨(R u113 Z2621 113),Z7067,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3793,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4757,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5661 u124 124),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u63 Z2826 63),Z7351,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4072 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1470 u31 31),(R (R Z4959 u76 76) u106 106),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2253,(R Z5819 u106 106),Z2253,Z2253⟩,⟨(R u63 Z3037 63),(R (R Z7641 u28 28) u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z689,(R Z4364 u124 124),Z689,Z689⟩,⟨Z1723,Z5093,Z1723,Z1723⟩,⟨(R (R Z2395 u106 106) u126 126),Z6895,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u127 Z3299 127),Z7736,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,Z7852,(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4632,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1920,(R Z5506 u124 124),Z1920,Z1920⟩,⟨(R Z2672 u20 20),(R (R Z7117 u28 28) u92 92),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R Z299 u86 86),Z3849,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1273,Z4818,Z1273,Z1273⟩,⟨Z2139,Z5721,Z2139,Z2139⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7424 u28 28) u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z491,Z4130,Z491,Z491⟩,⟨(R u22 Z1502 22),(R Z4982 u76 76),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2295,Z6713,Z2295,Z2295⟩,⟨(R u63 (R u62 Z3126 62) 63),(R (R (R (R Z7668 u28 28) u40 40) u92 92) u104 104),(R u63 (R u62 Z3126 62) 63),(R u63 (R u62 Z3126 62) 63)⟩⟩,⟨⟨Z709,Z4436,Z709,Z709⟩,⟨Z1765,(R Z5113 u124 124),Z1765,Z1765⟩,⟨(R (R Z2502 u104 104) u111 111),Z6960,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨Z3359,Z7759,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3458,Z7794,(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z735 15),Z4494,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1820,Z5157,Z1820,Z1820⟩,⟨(R u113 Z2537 113),Z6996,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3697,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u22 Z1084 22),Z4694,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1958,Z5555,Z1958,Z1958⟩,⟨(R u113 Z2743 113),(R (R Z7145 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z364,Z3883,Z364,Z364⟩,⟨Z1324,Z4860,Z1324,Z1324⟩,⟨Z2189,(R Z5766 u124 124),Z2189,Z2189⟩,⟨(R u113 Z2946 113),(R (R Z7473 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4175,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1529,(R Z5017 u76 76),Z1529,Z1529⟩,⟨(R Z2344 u111 111),(R (R (R (R Z6822 u28 28) u40 40) u92 92) u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u62 Z3201 62),Z7692,(R u62 Z3201 62),(R u62 Z3201 62)⟩⟩⟩,⟨⟨⟨Z35,Z3531,(R (R Z7820 u40 40) u104 104),Z35⟩,⟨(R u15 Z765 15),Z4538,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1854,(R Z5190 u124 124),Z1854,Z1854⟩,⟨(R u113 Z2570 113),Z7026,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3759,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1162 88),(R Z4741 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1993,Z5577,Z1993,Z1993⟩,⟨(R Z2802 u86 86),Z7166,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4024 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1382,(R Z4906 u76 76),Z1382,Z1382⟩,⟨(R Z2241 u111 111),(R Z5797 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z2989,(R (R Z7612 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z646 79),(R Z4342 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u88 Z1652 88),(R (R (R Z5040 u76 76) u106 106) u124 124),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2361,(R (R Z6865 u40 40) u104 104),Z2361,Z2361⟩,⟨Z3264,Z7722,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,Z7836,(R u65 Z70 65)⟩,⟨Z934,Z4592,Z934,Z934⟩,⟨Z1896,(R Z5471 u124 124),Z1896,Z1896⟩,⟨(R u113 Z2633 113),Z7080,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z275,Z3823,Z275,Z275⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4761 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2107,(R Z5689 u106 106),Z2107,Z2107⟩,⟨(R u127 Z2841 127),(R (R Z7363 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z463,(R Z4084 u76 76),Z463,Z463⟩,⟨Z1480,(R (R Z4964 u76 76) u124 124),Z1480,Z1480⟩,⟨Z2257,(R Z5840 u106 106),Z2257,Z2257⟩,⟨(R u127 Z3062 127),(R (R Z7646 u28 28) u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z693,Z4384,Z693,Z693⟩,⟨Z1735,Z5099,Z1735,Z1735⟩,⟨(R (R Z2399 u106 106) u126 126),(R (R Z6920 u28 28) u92 92),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3318,Z7746,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,Z4640,Z1023,Z1023⟩,⟨Z1929,(R Z5525 u106 106),Z1929,Z1929⟩,⟨(R u84 Z2683 84),Z7122,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u15 Z308 15),Z3860,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1283,Z4822,Z1283,Z1283⟩,⟨Z2143,(R Z5733 u106 106),Z2143,Z2143⟩,⟨(R u88 Z2889 88),(R (R Z7431 u28 28) u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4140,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1506,(R Z4991 u76 76),Z1506,Z1506⟩,⟨Z2314,Z6722,Z2314,Z2314⟩,⟨(R u63 Z3140 63),(R (R (R (R Z7672 u28 28) u40 40) u92 92) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z713,Z4450,Z713,Z713⟩,⟨Z1788,Z5128,Z1788,Z1788⟩,⟨(R u49 Z2509 49),(R (R (R (R Z6975 u28 28) u40 40) u92 92) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3393,Z7765,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R (R Z7800 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z744 79),Z4504,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1827,Z5161,Z1827,Z1827⟩,⟨(R u49 Z2542 49),(R (R Z7002 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3710,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z4704 u124 124),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨Z1968,Z5560,Z1968,Z1968⟩,⟨Z2753,(R (R Z7153 u40 40) u104 104),Z2753,Z2753⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3915,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1337 u92 92),(R Z4866 u124 124),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2217,(R (R Z5772 u106 106) u124 124),Z2217,Z2217⟩,⟨(R u113 Z2955 113),Z7486,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z588 u28 28),(R Z4184 u124 124),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R Z1549 u126 126),(R (R Z5022 u76 76) u106 106),(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨Z2349,Z6829,Z2349,Z2349⟩,⟨(R u63 Z3234 63),Z7696,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,(R (R Z7824 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u79 Z786 79),(R Z4546 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1864,Z5427,Z1864,Z1864⟩,⟨(R Z2593 u82 82),Z7030,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨Z247,Z3763,Z247,Z247⟩,⟨Z1171,(R Z4745 u76 76),Z1171,Z1171⟩,⟨(R Z2003 u47 47),(R Z5582 u124 124),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2806,Z7171,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z434 65),Z4038,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z4911 u76 76),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2245,Z5803,Z2245,Z2245⟩,⟨(R (R Z3015 u106 106) u124 124),Z7626,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z657 79),Z4348,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5047 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u62 Z2365 62),Z6873,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u63 (R u62 Z3268 62) 63),Z7726,(R u63 (R u62 Z3268 62) 63),(R u63 (R u62 Z3268 62) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,Z7842,(R u1 Z91 1)⟩,⟨(R (R Z941 u17 17) u20 20),Z4608,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1901,(R Z5488 u106 106),Z1901,Z1901⟩,⟨Z2645,Z7102,Z2645,Z2645⟩⟩,⟨⟨Z286,Z3829,Z286,Z286⟩,⟨Z1241,(R Z4766 u124 124),Z1241,Z1241⟩,⟨Z2125,Z5708,Z2125,Z2125⟩,⟨(R u127 Z2850 127),(R (R Z7381 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z471,(R (R Z4096 u76 76) u106 106),Z471,Z471⟩,⟨Z1490,(R Z4971 u76 76),Z1490,Z1490⟩,⟨Z2261,(R (R Z5845 u106 106) u124 124),Z2261,Z2261⟩,⟨Z3085,(R (R Z7651 u28 28) u92 92),Z3085,Z3085⟩⟩,⟨⟨Z697,Z4407,Z697,Z697⟩,⟨Z1751,Z5105,Z1751,Z1751⟩,⟨(R (R Z2476 u40 40) u47 47),Z6935,(R (R Z2476 u40 40) u47 47),(R (R Z2476 u40 40) u47 47)⟩,⟨Z3323,(R (R Z7751 u40 40) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z141,Z3644,Z141,Z141⟩,⟨Z1037,(R Z4656 u106 106),Z1037,Z1037⟩,⟨Z1933,Z5532,Z1933,Z1933⟩,⟨(R Z2694 u124 124),Z7128,(R Z2694 u124 124),(R Z2694 u124 124)⟩⟩,⟨⟨(R u79 Z328 79),Z3866,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1288,Z4829,Z1288,Z1288⟩,⟨Z2147,Z5747,Z2147,Z2147⟩,⟨(R u88 Z2903 88),(R (R Z7437 u40 40) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,⟨(R u62 Z1510 62),(R Z5002 u76 76),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2319 u47 47),Z6728,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3165 127),(R (R Z7677 u28 28) u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z717,Z4458,Z717,Z717⟩,⟨Z1798,Z5138,Z1798,Z1798⟩,⟨(R u113 Z2525 113),(R (R Z6980 u28 28) u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3412,(R (R Z7769 u40 40) u104 104),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,Z7807,(R u65 Z26 65)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4522,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1834,Z5169,Z1834,Z1834⟩,⟨(R u49 Z2546 49),Z7014,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3722,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1142,(R Z4722 u124 124),Z1142,Z1142⟩,⟨(R Z1972 u104 104),(R Z5564 u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u62 Z2767 62),(R (R Z7157 u40 40) u104 104),(R u62 Z2767 62),(R u62 Z2767 62)⟩⟩,⟨⟨Z390,Z3994,Z390,Z390⟩,⟨Z1341,(R Z4884 u106 106),Z1341,Z1341⟩,⟨Z2224,Z5779,Z2224,Z2224⟩,⟨Z2965,(R (R Z7574 u28 28) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z620 15),Z4322,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1606,(R Z5026 u76 76),Z1606,Z1606⟩,⟨Z2353,(R (R Z6841 u40 40) u104 104),Z2353,Z2353⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z7705 u40 40) u104 104),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3559,(R (R Z7828 u40 40) u104 104),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u79 Z793 79),(R Z4564 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1868,(R Z5447 u106 106),Z1868,Z1868⟩,⟨(R u49 Z2597 49),Z7036,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z258,Z3769,Z258,Z258⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z4749 u76 76) u124 124),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2022,(R Z5635 u106 106),Z2022,Z2022⟩,⟨(R u63 Z2815 63),(R (R (R (R Z7336 u28 28) u40 40) u92 92) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4052 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,(R Z4917 u76 76),Z1447,Z1447⟩,⟨Z2249,Z5811,Z2249,Z2249⟩,⟨(R u63 Z3019 63),(R (R Z7637 u28 28) u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z669,Z4356,Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5054 u76 76) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2376,(R (R Z6889 u28 28) u92 92),Z2376,Z2376⟩,⟨(R u63 Z3272 63),Z7730,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,Z7847,(R u1 Z102 1)⟩,⟨(R u84 Z951 84),(R Z4622 u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1912,(R (R Z5492 u106 106) u124 124),Z1912,Z1912⟩,⟨Z2664,(R (R Z7112 u28 28) u92 92),Z2664,Z2664⟩⟩,⟨⟨Z295,Z3842,Z295,Z295⟩,⟨Z1264,(R Z4806 u106 106),Z1264,Z1264⟩,⟨(R Z2134 u106 106),Z5714,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2860,(R (R Z7411 u28 28) u92 92),Z2860,Z2860⟩⟩,⟨⟨Z478,(R Z4108 u76 76),Z478,Z478⟩,⟨(R Z1496 u95 95),(R Z4975 u76 76),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5857,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3096 u28 28),(R (R (R (R Z7660 u28 28) u40 40) u92 92) u104 104),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z705,Z4424,Z705,Z705⟩,⟨(R Z1760 u106 106),Z5109,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2492,Z6941,Z2492,Z2492⟩,⟨Z3328,Z7755,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3656,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1070 u86 86),(R Z4663 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1943,(R Z5540 u124 124),Z1943,Z1943⟩,⟨(R u49 Z2707 49),Z7132,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3875,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1298,Z4835,Z1298,Z1298⟩,⟨Z2151,Z5755,Z2151,Z2151⟩,⟨(R u49 Z2920 49),(R (R Z7446 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z519 15),Z4158,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u22 Z1514 22),(R Z5008 u76 76),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2329,(R (R Z6741 u40 40) u104 104),Z2329,Z2329⟩,⟨(R u62 Z3189 62),(R (R Z7683 u28 28) u92 92),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z721,Z4472,Z721,Z721⟩,⟨Z1809,(R Z5146 u124 124),Z1809,Z1809⟩,⟨(R u113 Z2529 113),Z6987,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3420,(R (R Z7779 u40 40) u104 104),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3452,Z7789,(R u1 Z7 1)⟩,⟨(R u15 Z728 15),Z4484,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1815,Z5153,Z1815,Z1815⟩,⟨(R u113 Z2534 113),Z6993,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3677,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u22 (R u18 Z1081 18) 22),Z4680,(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z1955,Z5548,Z1955,Z1955⟩,⟨(R u113 Z2733 113),(R (R Z7138 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z349,Z3880,Z349,Z349⟩,⟨(R Z1311 u28 28),Z4850,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2156,(R Z5761 u106 106),Z2156,Z2156⟩,⟨(R u49 Z2932 49),(R (R Z7470 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z555 79),Z4170,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u62 Z1519 62),(R (R Z5014 u76 76) u106 106),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2341,(R (R Z6781 u28 28) u92 92),Z2341,Z2341⟩,⟨(R u62 Z3198 62),Z7689,(R u62 Z3198 62),(R u62 Z3198 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,Z7817,(R u65 Z31 65)⟩,⟨(R u15 Z762 15),Z4532,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1848,Z5183,Z1848,Z1848⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z7020 u40 40) u104 104),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3739,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1158 88),(R Z4738 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1977,(R (R Z5570 u106 106) u124 124),Z1977,Z1977⟩,⟨Z2791,Z7163,Z2791,Z2791⟩⟩,⟨⟨Z406,Z4014,Z406,Z406⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z4892 u124 124),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2237 u111 111),(R Z5786 u124 124),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u62 Z2978 62),Z7587,(R u62 Z2978 62),(R u62 Z2978 62)⟩⟩,⟨⟨(R u15 Z634 15),Z4336,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R Z5036 u76 76) u106 106),(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R (R Z1631 u24 24) u28 28) u31 31)⟩,⟨(R u62 Z2358 62),(R (R Z6856 u40 40) u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u127 Z3254 127),(R (R Z7716 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,Z7833,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4580,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,(R Z5466 u106 106),Z1885,Z1885⟩,⟨(R u113 Z2622 113),Z7069,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u22 Z264 22),Z3794,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4758,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2029 u111 111),Z5669,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z2834 127),(R (R Z7355 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z455,(R Z4076 u76 76),Z455,Z455⟩,⟨(R Z1471 u31 31),(R Z4960 u76 76),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2254,(R Z5820 u106 106),Z2254,Z2254⟩,⟨(R u127 Z3056 127),(R (R Z7642 u28 28) u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z690,Z4374,Z690,Z690⟩,⟨Z1729,Z5094,Z1729,Z1729⟩,⟨(R Z2396 u106 106),Z6896,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3300 127),(R (R Z7741 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4634,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1922,(R Z5514 u106 106),Z1922,Z1922⟩,⟨(R Z2673 u20 20),Z7118,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨Z1274,(R Z4819 u106 106),Z1274,Z1274⟩,⟨Z2140,Z5722,Z2140,Z2140⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R (R Z7427 u28 28) u40 40) u92 92) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z502,Z4132,Z502,Z502⟩,⟨Z1503,(R Z4985 u76 76),Z1503,Z1503⟩,⟨Z2300,Z6716,Z2300,Z2300⟩,⟨(R u63 (R u62 Z3127 62) 63),(R (R (R (R Z7669 u28 28) u40 40) u92 92) u104 104),(R u63 (R u62 Z3127 62) 63),(R u63 (R u62 Z3127 62) 63)⟩⟩,⟨⟨Z710,Z4440,Z710,Z710⟩,⟨Z1770,Z5118,Z1770,Z1770⟩,⟨(R Z2503 u111 111),(R (R Z6964 u40 40) u104 104),(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3375,Z7761,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R (R Z7797 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4498,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1821,(R Z5158 u106 106),Z1821,Z1821⟩,⟨(R u113 Z2538 113),Z6997,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3703,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u22 Z1086 22),Z4696,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1959,Z5556,Z1959,Z1959⟩,⟨(R u113 Z2744 113),Z7148,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3885,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1333,(R Z4861 u106 106),Z1333,Z1333⟩,⟨Z2191,(R Z5768 u106 106),Z2191,Z2191⟩,⟨(R u113 Z2947 113),Z7481,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z567,Z4176,Z567,Z567⟩,⟨Z1532,(R Z5018 u76 76),Z1532,Z1532⟩,⟨(R Z2345 u111 111),(R (R Z6824 u28 28) u92 92),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u62 Z3202 62),Z7693,(R u62 Z3202 62),(R u62 Z3202 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3536,(R (R Z7821 u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R u15 Z766 15),Z4540,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1858,Z5420,Z1858,Z1858⟩,⟨(R u113 Z2572 113),Z7027,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3760,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1165 88),(R Z4742 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z1999 u40 40) u47 47),Z5578,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R (R Z2803 u86 86) u126 126),Z7168,(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩⟩,⟨⟨(R u1 Z423 1),Z4030,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1383,(R Z4907 u76 76),Z1383,Z1383⟩,⟨Z2242,(R Z5798 u106 106),Z2242,Z2242⟩,⟨(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R Z7616 u40 40) u104 104),(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R (R Z3012 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4343 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1655 u92 92) u95 95),(R Z5043 u76 76),(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,⟨(R u62 Z2362 62),(R (R Z6866 u40 40) u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u63 (R u62 Z3265 62) 63),Z7723,(R u63 (R u62 Z3265 62) 63),(R u63 (R u62 Z3265 62) 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3591,Z7838,(R Z87 u82 82)⟩,⟨Z935,(R Z4596 u106 106),Z935,Z935⟩,⟨Z1897,(R Z5474 u106 106),Z1897,Z1897⟩,⟨(R u113 Z2634 113),Z7081,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z277,Z3826,Z277,Z277⟩,⟨Z1235,Z4763,Z1235,Z1235⟩,⟨Z2108,(R Z5690 u106 106),Z2108,Z2108⟩,⟨(R u127 Z2846 127),(R (R Z7370 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z465,(R Z4086 u76 76),Z465,Z465⟩,⟨Z1481,(R Z4968 u76 76),Z1481,Z1481⟩,⟨Z2258,(R (R Z5841 u106 106) u124 124),Z2258,Z2258⟩,⟨(R u127 Z3063 127),(R (R Z7647 u28 28) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z694,(R Z4396 u106 106),Z694,Z694⟩,⟨Z1736,(R Z5100 u124 124),Z1736,Z1736⟩,⟨(R (R Z2400 u106 106) u126 126),Z6921,(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨Z3319,(R (R Z7748 u40 40) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1025 22),(R Z4644 u124 124),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1930,Z5528,Z1930,Z1930⟩,⟨(R u84 Z2686 84),Z7123,(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R u15 Z309 15),Z3861,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1285,Z4823,Z1285,Z1285⟩,⟨Z2144,(R Z5734 u106 106),Z2144,Z2144⟩,⟨(R u88 Z2892 88),(R (R Z7432 u28 28) u92 92),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4142,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u62 Z1507 62),(R Z4993 u76 76),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2315,Z6723,Z2315,Z2315⟩,⟨(R u127 Z3162 127),(R (R Z7673 u28 28) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z714,Z4452,Z714,Z714⟩,⟨Z1789,Z5129,Z1789,Z1789⟩,⟨(R u49 Z2515 49),(R (R Z6977 u28 28) u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3395,Z7766,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,(R (R Z7801 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z747 79),(R Z4508 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1828,Z5162,Z1828,Z1828⟩,⟨(R u49 Z2543 49),Z7006,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3716,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1096 22),Z4710,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1969,Z5561,Z1969,Z1969⟩,⟨(R u22 Z2757 22),(R (R Z7154 u40 40) u104 104),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3963,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z4869 u106 106),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2218,Z5775,Z2218,Z2218⟩,⟨(R u113 Z2956 113),(R (R Z7567 u28 28) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z590 u28 28),Z4314,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z5023 u76 76),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨Z2350,(R (R Z6832 u40 40) u104 104),Z2350,Z2350⟩,⟨(R u63 Z3237 63),(R (R Z7698 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3543,(R (R Z7825 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R u79 Z787 79),(R Z4548 u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1865 u104 104),Z5428,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2594,Z7032,Z2594,Z2594⟩⟩,⟨⟨Z249,Z3764,Z249,Z249⟩,⟨(R Z1181 u95 95),(R Z4746 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2015,(R Z5584 u124 124),Z2015,Z2015⟩,⟨(R u63 Z2808 63),Z7172,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4042 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z4912 u76 76),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2246,(R Z5805 u124 124),Z2246,Z2246⟩,⟨(R (R Z3016 u106 106) u126 126),Z7629,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z658 79),Z4350,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5048 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2366,Z6877,Z2366,Z2366⟩,⟨(R u63 Z3269 63),Z7727,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3596,Z7844,(R u1 Z92 1)⟩,⟨(R u84 Z948 84),Z4610,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1905,(R Z5489 u106 106),Z1905,Z1905⟩,⟨Z2647,Z7106,Z2647,Z2647⟩⟩,⟨⟨Z288,Z3830,Z288,Z288⟩,⟨(R Z1259 u17 17),Z4799,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2130 u106 106),Z5709,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z2852 127),(R (R Z7382 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z472,(R Z4098 u76 76),Z472,Z472⟩,⟨Z1491,(R (R Z4972 u76 76) u106 106),Z1491,Z1491⟩,⟨Z2262,(R Z5847 u106 106),Z2262,Z2262⟩,⟨Z3092,(R (R (R (R Z7653 u28 28) u40 40) u92 92) u104 104),Z3092,Z3092⟩⟩,⟨⟨Z702,Z4408,Z702,Z702⟩,⟨Z1754,Z5106,Z1754,Z1754⟩,⟨(R Z2477 u47 47),Z6936,(R Z2477 u47 47),(R Z2477 u47 47)⟩,⟨Z3324,(R (R Z7752 u40 40) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z146,Z3645,Z146,Z146⟩,⟨Z1063,(R Z4658 u106 106),Z1063,Z1063⟩,⟨Z1934,(R Z5535 u106 106),Z1934,Z1934⟩,⟨Z2700,Z7129,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z331 79),Z3868,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u18 Z1293 18),Z4830,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2148,(R Z5748 u124 124),Z2148,Z2148⟩,⟨(R Z2906 u104 104),Z7439,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u15 Z513 15),Z4152,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u22 Z1511 22),(R Z5003 u76 76),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2326,Z6729,Z2326,Z2326⟩,⟨(R u127 Z3166 127),(R (R Z7678 u28 28) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z718,Z4460,Z718,Z718⟩,⟨Z1799,Z5139,Z1799,Z1799⟩,⟨(R u113 Z2526 113),(R (R Z6981 u28 28) u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3413,(R (R Z7776 u40 40) u104 104),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,Z7811,(R u65 Z27 65)⟩,⟨Z758,Z4524,Z758,Z758⟩,⟨Z1838,(R Z5173 u106 106),Z1838,Z1838⟩,⟨(R u49 Z2547 49),(R (R Z7016 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3725,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1151 u24 24) u31 31),(R Z4724 u124 124),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R Z1973 u104 104),(R Z5566 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u62 (R u22 Z2768 22) 62),Z7158,(R u62 (R u22 Z2768 22) 62),(R u62 (R u22 Z2768 22) 62)⟩⟩,⟨⟨(R u88 Z391 88),Z4002,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1355,(R Z4885 u106 106),Z1355,Z1355⟩,⟨Z2229,Z5780,Z2229,Z2229⟩,⟨(R u62 Z2966 62),(R (R Z7577 u28 28) u92 92),(R u62 Z2966 62),(R u62 Z2966 62)⟩⟩,⟨⟨(R u15 Z621 15),Z4326,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u31 31),(R (R Z5027 u76 76) u124 124),(R (R (R Z1627 u24 24) u28 28) u31 31),(R (R (R Z1627 u24 24) u28 28) u31 31)⟩,⟨(R u62 Z2354 62),Z6842,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u127 Z3248 127),Z7708,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3561,(R (R Z7829 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u79 Z794 79),Z4568,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1869 u104 104),(R Z5452 u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2598 49),Z7058,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u22 Z259 22),Z3771,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R u88 Z1216 88),Z4753,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5653,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u63 Z2820 63),(R (R Z7341 u28 28) u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4062 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1452,(R Z4918 u76 76),Z1452,Z1452⟩,⟨Z2250,(R Z5812 u124 124),Z2250,Z2250⟩,⟨(R u63 Z3023 63),(R (R Z7638 u28 28) u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z671,Z4358,Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5088,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2378,Z6890,Z2378,Z2378⟩,⟨(R u63 Z3273 63),Z7732,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,Z7848,(R u1 Z104 1)⟩,⟨(R u84 Z952 84),(R Z4624 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1913,Z5495,Z1913,Z1913⟩,⟨(R Z2669 u20 20),(R (R Z7113 u28 28) u92 92),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R Z296 u86 86),Z3843,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1265,Z4814,Z1265,Z1265⟩,⟨Z2135,(R Z5715 u124 124),Z2135,Z2135⟩,⟨(R Z2880 u40 40),Z7412,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z481,(R Z4112 u76 76),Z481,Z481⟩,⟨(R Z1497 u95 95),(R Z4976 u76 76),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z5858 u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R Z3097 u28 28),(R (R Z7663 u28 28) u92 92),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z706,Z4426,Z706,Z706⟩,⟨Z1761,Z5110,Z1761,Z1761⟩,⟨Z2493,Z6943,Z2493,Z2493⟩,⟨Z3352,Z7756,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3661,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1071 u86 86),(R Z4664 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1944,Z5543,Z1944,Z1944⟩,⟨(R u49 Z2719 49),Z7133,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3876,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u18 Z1305 18),Z4839,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2152,Z5756,Z2152,Z2152⟩,⟨(R u49 Z2921 49),Z7451,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z524 15),Z4160,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u62 (R u22 Z1515 22) 62),(R Z5009 u76 76),(R u62 (R u22 Z1515 22) 62),(R u62 (R u22 Z1515 22) 62)⟩,⟨Z2330,Z6742,Z2330,Z2330⟩,⟨(R u62 Z3194 62),(R (R Z7684 u28 28) u92 92),(R u62 Z3194 62),(R u62 Z3194 62)⟩⟩,⟨⟨Z722,Z4476,Z722,Z722⟩,⟨Z1810,Z5148,Z1810,Z1810⟩,⟨(R u113 Z2530 113),Z6988,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3434,(R (R Z7780 u40 40) u104 104),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3455,Z7790,(R u1 Z9 1)⟩,⟨(R u15 Z731 15),(R Z4486 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1817,Z5154,Z1817,Z1817⟩,⟨(R u113 Z2535 113),(R (R Z6994 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3680,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u22 (R u18 Z1082 18) 22),Z4684,(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨Z1956,Z5551,Z1956,Z1956⟩,⟨(R u113 Z2738 113),Z7140,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z353,Z3881,Z353,Z353⟩,⟨Z1320,Z4855,Z1320,Z1320⟩,⟨Z2157,Z5763,Z2157,Z2157⟩,⟨(R u113 Z2940 113),(R (R Z7471 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4172,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u62 (R u22 Z1520 22) 62),(R Z5015 u76 76),(R u62 (R u22 Z1520 22) 62),(R u62 (R u22 Z1520 22) 62)⟩,⟨(R Z2342 u111 111),(R (R Z6786 u40 40) u104 104),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u62 Z3199 62),(R (R Z7690 u40 40) u104 104),(R u62 Z3199 62),(R u62 Z3199 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,(R (R Z7818 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u15 Z763 15),Z4534,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1852,Z5187,Z1852,Z1852⟩,⟨(R u113 Z2568 113),(R (R Z7021 u40 40) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1159 88),(R Z4739 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1989,Z5573,Z1989,Z1989⟩,⟨(R Z2800 u126 126),Z7164,(R Z2800 u126 126),(R Z2800 u126 126)⟩⟩,⟨⟨(R u1 Z411 1),Z4018,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z4899 u124 124),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2238 u111 111),(R Z5789 u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z2981,(R (R Z7590 u40 40) u104 104),Z2981,Z2981⟩⟩,⟨⟨Z643,Z4338,Z643,Z643⟩,⟨(R u88 Z1646 88),(R (R Z5038 u76 76) u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2359,(R (R Z6863 u40 40) u104 104),Z2359,Z2359⟩,⟨(R u127 Z3257 127),(R (R Z7717 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,Z7834,(R u65 Z66 65)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R Z4583 u124 124),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z1886,Z5469,Z1886,Z1886⟩,⟨(R u113 Z2623 113),(R (R Z7070 u28 28) u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3799,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4759,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2083,(R Z5670 u124 124),Z2083,Z2083⟩,⟨(R u127 Z2837 127),Z7356,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z459,(R Z4078 u76 76),Z459,Z459⟩,⟨Z1478,(R Z4962 u76 76),Z1478,Z1478⟩,⟨Z2255,(R (R Z5821 u106 106) u124 124),Z2255,Z2255⟩,⟨(R u127 Z3057 127),(R (R Z7644 u28 28) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z691,Z4378,Z691,Z691⟩,⟨Z1730,(R Z5095 u106 106),Z1730,Z1730⟩,⟨(R (R Z2397 u106 106) u126 126),Z6899,(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7743,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4636,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1923,Z5517,Z1923,Z1923⟩,⟨Z2679,Z7120,Z2679,Z2679⟩⟩,⟨⟨(R u15 Z302 15),Z3858,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1280,Z4820,Z1280,Z1280⟩,⟨Z2141,(R Z5723 u124 124),Z2141,Z2141⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7429 u28 28) u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z506 u76 76),Z4134,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u62 Z1504 62),(R Z4988 u76 76),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2304,Z6720,Z2304,Z2304⟩,⟨(R u63 (R u62 Z3128 62) 63),(R (R (R (R Z7670 u28 28) u40 40) u92 92) u104 104),(R u63 (R u62 Z3128 62) 63),(R u63 (R u62 Z3128 62) 63)⟩⟩,⟨⟨Z711,(R Z4444 u106 106),Z711,Z711⟩,⟨Z1771,Z5123,Z1771,Z1771⟩,⟨(R (R Z2504 u104 104) u111 111),(R (R Z6971 u28 28) u92 92),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨Z3376,Z7762,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,(R (R Z7798 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z742 79),Z4500,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1822,Z5159,Z1822,Z1822⟩,⟨(R u113 Z2540 113),Z6999,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z194,Z3704,Z194,Z194⟩,⟨(R u22 (R u18 Z1093 18) 22),Z4698,(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨Z1960,(R Z5557 u124 124),Z1960,Z1960⟩,⟨(R u113 Z2745 113),Z7150,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3886,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1335 u82 82) u92 92),Z4863,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R Z2212 u47 47),(R Z5770 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u113 Z2952 113),Z7484,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z580,Z4178,Z580,Z580⟩,⟨Z1538,(R (R Z5019 u76 76) u124 124),Z1538,Z1538⟩,⟨(R Z2347 u111 111),(R (R Z6827 u28 28) u92 92),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u62 Z3203 62),Z7694,(R u62 Z3203 62),(R u62 Z3203 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3538,(R (R Z7822 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R u15 Z767 15),Z4542,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1859,Z5421,Z1859,Z1859⟩,⟨(R u113 Z2573 113),Z7028,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3761,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,(R Z4743 u76 76),Z1167,Z1167⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5579 u124 124),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R (R Z2804 u86 86) u126 126),Z7169,(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩⟩,⟨⟨(R u1 Z424 1),Z4032,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1387,(R Z4909 u76 76),Z1387,Z1387⟩,⟨Z2243,(R Z5799 u106 106),Z2243,Z2243⟩,⟨(R (R Z3013 u124 124) u126 126),(R (R Z7617 u40 40) u104 104),(R (R Z3013 u124 124) u126 126),(R (R Z3013 u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4344 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1659,(R Z5044 u76 76),Z1659,Z1659⟩,⟨Z2363,(R (R Z6867 u40 40) u104 104),Z2363,Z2363⟩,⟨(R u63 (R u62 Z3266 62) 63),Z7724,(R u63 (R u62 Z3266 62) 63),(R u63 (R u62 Z3266 62) 63)⟩⟩⟩,⟨⟨⟨Z88,Z3593,Z7839,Z88⟩,⟨(R (R Z938 u17 17) u20 20),Z4600,(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨Z1899,(R Z5481 u106 106),Z1899,Z1899⟩,⟨(R u113 Z2635 113),Z7096,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z282,Z3827,Z282,Z282⟩,⟨Z1236,Z4764,Z1236,Z1236⟩,⟨Z2121,(R (R Z5691 u106 106) u124 124),Z2121,Z2121⟩,⟨(R u127 Z2847 127),(R (R Z7377 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z466,(R Z4088 u76 76),Z466,Z466⟩,⟨Z1482,(R Z4969 u76 76),Z1482,Z1482⟩,⟨Z2259,(R Z5843 u106 106),Z2259,Z2259⟩,⟨(R Z3068 u124 124),(R (R Z7648 u28 28) u92 92),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z695,Z4402,Z695,Z695⟩,⟨Z1737,Z5103,Z1737,Z1737⟩,⟨Z2454,(R (R Z6925 u40 40) u104 104),Z2454,Z2454⟩,⟨Z3320,(R (R Z7749 u40 40) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1027 22),(R Z4652 u106 106),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1931,Z5529,Z1931,Z1931⟩,⟨(R u84 Z2689 84),Z7124,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u15 Z317 15),Z3863,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1286,(R Z4824 u124 124),Z1286,Z1286⟩,⟨Z2145,(R Z5735 u106 106),Z2145,Z2145⟩,⟨(R u88 Z2898 88),(R (R Z7433 u28 28) u92 92),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z510 u106 106),Z4144,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u22 Z1508 22),(R (R Z4995 u76 76) u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R Z2316 u47 47),(R (R Z6724 u40 40) u104 104),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3163 127),(R (R Z7674 u28 28) u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z715,Z4454,Z715,Z715⟩,⟨Z1796,(R Z5131 u106 106),Z1796,Z1796⟩,⟨(R u49 Z2518 49),(R (R Z6978 u28 28) u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3397,Z7767,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R (R Z7802 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u79 Z748 79),Z4516,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1832,(R Z5163 u124 124),Z1832,Z1832⟩,⟨(R u49 Z2544 49),(R (R Z7009 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3718,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4712,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z1970,Z5562,Z1970,Z1970⟩,⟨(R u62 (R u22 Z2762 22) 62),(R (R Z7155 u40 40) u104 104),(R u62 (R u22 Z2762 22) 62),(R u62 (R u22 Z2762 22) 62)⟩⟩,⟨⟨(R u88 Z382 88),Z3978,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1339 u82 82),(R Z4874 u124 124),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2219,Z5776,Z2219,Z2219⟩,⟨(R u113 Z2958 113),(R (R Z7568 u28 28) u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z618,Z4318,Z618,Z618⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z5024 u76 76),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u62 Z2351 62),Z6837,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u63 Z3238 63),Z7700,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3553,(R (R Z7826 u40 40) u104 104),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u79 Z788 79),Z4554,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1866 u104 104),(R Z5429 u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2595 49),Z7034,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u22 Z250 22),Z3765,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4747 u76 76),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2016,Z5614,Z2016,Z2016⟩,⟨(R u63 Z2811 63),Z7296,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4044 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z4913 u76 76),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2247,Z5807,Z2247,Z2247⟩,⟨(R (R (R Z3017 u106 106) u124 124) u126 126),(R (R Z7633 u28 28) u92 92),(R (R (R Z3017 u106 106) u124 124) u126 126),(R (R (R Z3017 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z659 79),Z4352,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5051 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u62 Z2367 62),Z6881,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u63 Z3270 63),Z7728,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,Z7845,(R u1 Z100 1)⟩,⟨(R u84 Z949 84),Z4612,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1906,(R Z5490 u106 106),Z1906,Z1906⟩,⟨Z2652,(R (R Z7108 u28 28) u92 92),Z2652,Z2652⟩⟩,⟨⟨Z291,Z3831,Z291,Z291⟩,⟨(R Z1260 u17 17),Z4800,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2131 u106 106),(R Z5710 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2855,Z7387,Z2855,Z2855⟩⟩,⟨⟨Z475,(R Z4100 u76 76),Z475,Z475⟩,⟨(R Z1494 u95 95),(R Z4973 u76 76),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2264,(R (R Z5848 u106 106) u124 124),Z2264,Z2264⟩,⟨(R Z3093 u28 28),(R (R Z7658 u28 28) u92 92),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z703,Z4410,Z703,Z703⟩,⟨Z1757,Z5107,Z1757,Z1757⟩,⟨(R (R Z2478 u40 40) u47 47),(R (R Z6939 u40 40) u104 104),(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,⟨Z3325,(R (R Z7753 u40 40) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z152,Z3647,Z152,Z152⟩,⟨Z1064,(R Z4660 u106 106),Z1064,Z1064⟩,⟨Z1941,Z5538,Z1941,Z1941⟩,⟨(R u49 Z2705 49),(R (R Z7130 u40 40) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3873,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u18 Z1296 18),(R Z4831 u106 106),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2149,Z5753,Z2149,Z2149⟩,⟨Z2912,Z7440,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z517 15),Z4154,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1512,(R Z5004 u76 76),Z1512,Z1512⟩,⟨Z2327,(R (R Z6736 u28 28) u92 92),Z2327,Z2327⟩,⟨(R Z3175 u126 126),(R (R Z7680 u28 28) u92 92),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z719,(R Z4464 u124 124),Z719,Z719⟩,⟨Z1800,(R Z5141 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2527 113),Z6982,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3417,(R (R Z7777 u40 40) u104 104),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,Z7813,(R u65 Z28 65)⟩,⟨(R u15 Z759 15),(R Z4526 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1843 u40 40),(R Z5174 u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z7017 u40 40) u104 104),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3733,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z4733 u76 76),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R Z1974 u104 104),(R Z5567 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u22 Z2769 22),Z7159,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u88 Z393 88),Z4006,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1356,(R Z4886 u106 106),Z1356,Z1356⟩,⟨Z2230,(R Z5781 u124 124),Z2230,Z2230⟩,⟨(R u62 Z2971 62),(R (R Z7581 u40 40) u104 104),(R u62 Z2971 62),(R u62 Z2971 62)⟩⟩,⟨⟨(R u15 Z622 15),Z4328,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u31 31),(R (R Z5029 u76 76) u106 106),(R (R (R Z1628 u24 24) u28 28) u31 31),(R (R (R Z1628 u24 24) u28 28) u31 31)⟩,⟨Z2355,Z6843,Z2355,Z2355⟩,⟨(R u127 Z3249 127),(R (R Z7713 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3563,(R (R Z7830 u40 40) u104 104),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z810 u76 76),Z4572,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1870 u104 104),Z5456,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2609 49),(R (R Z7061 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3773,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u88 Z1217 88),Z4754,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5656 u106 106),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u63 Z2821 63),Z7343,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4063 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1466,(R (R Z4919 u76 76) u124 124),Z1466,Z1466⟩,⟨Z2251,(R Z5814 u124 124),Z2251,Z2251⟩,⟨(R u63 Z3024 63),(R (R Z7639 u28 28) u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z686,Z4360,Z686,Z686⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5089,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2383,Z6891,Z2383,Z2383⟩,⟨(R u63 Z3274 63),(R (R Z7734 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,Z7850,(R u65 Z115 65)⟩,⟨(R u84 Z953 84),Z4628,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1918,(R Z5497 u124 124),Z1918,Z1918⟩,⟨(R Z2670 u20 20),(R (R Z7114 u28 28) u92 92),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R Z297 u86 86),Z3847,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1267,Z4816,Z1267,Z1267⟩,⟨Z2137,(R Z5718 u106 106),Z2137,Z2137⟩,⟨(R Z2881 u24 24),(R (R Z7416 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z483,(R (R Z4114 u76 76) u124 124),Z483,Z483⟩,⟨(R Z1499 u95 95),(R (R Z4977 u76 76) u124 124),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z5860 u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3124,(R (R Z7665 u28 28) u92 92),Z3124,Z3124⟩⟩,⟨⟨Z707,Z4428,Z707,Z707⟩,⟨(R Z1762 u106 106),Z5111,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2499,Z6945,Z2499,Z2499⟩,⟨Z3353,Z7757,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3663,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1072 u86 86),(R (R Z4668 u106 106) u124 124),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1948 u40 40),(R Z5544 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2727 113),Z7134,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3877,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u18 Z1306 18),(R Z4842 u106 106),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2153,Z5757,Z2153,Z2153⟩,⟨(R u49 Z2927 49),(R (R Z7454 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4162 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u62 Z1516 62),(R (R Z5010 u76 76) u124 124),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2331,Z6743,Z2331,Z2331⟩,⟨(R u62 Z3195 62),(R (R Z7685 u28 28) u92 92),(R u62 Z3195 62),(R u62 Z3195 62)⟩⟩,⟨⟨Z723,Z4478,Z723,Z723⟩,⟨Z1812,Z5149,Z1812,Z1812⟩,⟨(R u113 Z2531 113),Z6989,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3437,(R (R Z7781 u40 40) u104 104),Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37474 ok37474)
