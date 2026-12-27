import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s34020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 122059750096976) (lf 57349)) (node (lf 10625756967207516225564) (lf 900812293779554344) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1035937878814244998) (lf 117660629778496) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 134706081112293) (lf 8117261023746805940236) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 900803497552822404) (lf 3211601) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745419399) (lf 954862086377865268) (lf 11745419399) (lf 11745419399)) (node (lf 121510330785941) (lf 9150368772665060474908) (lf 121510330785941) (lf 121510330785941)) (node (lf 1639378441399468076) (lf 130851414065166) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 10671562903) (lf 10201686040) (lf 10671562903) (lf 10671562903)) (node (lf 131403384971431) (lf 963886881576763476) (lf 131403384971431) (lf 131403384971431)) (node (lf 136904298930329) (lf 9150620980841263448104) (lf 136904298930329) (lf 136904298930329)) (node (lf 16980582645) (lf 127553684439066) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129237069837) (lf 1143997877564981272) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622809) (lf 86871887822876) (lf 16711622809) (lf 16711622809)) (node (lf 53332690018385) (lf 8559982879317617229832) (lf 53332690018385) (lf 53332690018385)) (node (lf 70927023726687) (lf 122056797306916) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1335435) (lf 3195163) (lf 127558247841886) (lf 1335435)) (node (lf 1008911880453079196) (lf 1144021519011135528) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 114912455614601) (lf 139652204838996) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608413863) (lf 7969759128750899150860) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 774704907278172292) (lf 3318163) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 128104447385737) (lf 878307492936286266) (lf 128104447385737) (lf 128104447385737)) (node (lf 122610110882003) (lf 9298113862040845713436) (lf 122610110882003) (lf 122610110882003)) (node (lf 16040943847) (lf 8560009907512451268628) (lf 16040943847) (lf 16040943847))) (node (node (lf 84628054252200188107210772) (lf 12886040640) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 167128854790184) (lf 1035945571368353878) (lf 167128854790184) (lf 167128854790184)) (node (lf 16846119067) (lf 8265006131814288850990) (lf 16846119067) (lf 16846119067)) (node (lf 13872528070710125068344) (lf 90170691190816) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 720662262378037388) (lf 954848892238331932) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362592315) (lf 102265185058846) (lf 4362592315) (lf 4362592315)) (node (lf 106390194929471084095537184) (lf 1114120) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 70927023841377) (lf 118758665027626) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 10000375941) (lf 3195179) (lf 9445705857616602398800) (lf 10000375941)) (node (lf 55528894308389) (lf 1035922481624170540) (lf 55528894308389) (lf 55528894308389)) (node (lf 1925339) (lf 7896161310237346398232) (lf 1925339) (lf 1925339)) (node (lf 66527500738601) (lf 127552744914956) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14161240211) (lf 3539303) (lf 14161240211) (lf 14161240211)) (node (lf 6862972516324592599178) (lf 954870336271843392) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 66526963769431) (lf 7084324430306089467934) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248919785) (lf 120956211920916) (lf 17248919785) (lf 17248919785))) (node (node (lf 119309428072601) (lf 16912572540) (lf 119309428072601) (lf 119309428072601)) (node (lf 516153) (lf 1144037463741677664) (lf 516153) (lf 516153)) (node (lf 139103053717661) (lf 9150611991234194735176) (lf 139103053717661) (lf 139103053717661)) (node (lf 8523849851) (lf 114359947362336) (lf 8523849851) (lf 8523849851))) (node (node (lf 88521357615247) (lf 878296495940796446) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325179) (lf 116559507521576) (lf 17114325179) (lf 17114325179)) (node (lf 141302345474257) (lf 7969885227341442498568) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249067201) (lf 8781623050071129653290) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13356032135) (lf 3473719) (lf 13356032135) (lf 13356032135)) (node (lf 6641602578041397330052) (lf 1008901983371526190) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430150867) (lf 8264898035527627112476) (lf 14430150867) (lf 14430150867)) (node (lf 15638012073) (lf 84671925010446) (lf 15638012073) (lf 15638012073))) (node (node (lf 117108525703317) (lf 3449251) (lf 117108525703317) (lf 117108525703317)) (node (lf 130303739125901) (lf 954873085252239432) (lf 130303739125901) (lf 130303739125901)) (node (lf 136903762043093) (lf 8412616109902717845544) (lf 136903762043093) (lf 136903762043093)) (node (lf 2007251) (lf 8560289130689348747284) (lf 2007251) (lf 2007251))) (node (node (lf 102814874558611) (lf 900803497686532120) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120639541) (lf 1144050657881211000) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862871) (lf 76974940848136) (lf 140202833862871) (lf 140202833862871)) (node (lf 14020102025499227619436) (lf 8191345248612301635616) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 8191210140627843104918) (lf 1035935127282958366) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140750441873568) (lf 139649520484396) (lf 140750441873568) (lf 140750441873568)) (node (lf 15772459235) (lf 7969633027961332547596) (lf 15772459235) (lf 15772459235)) (node (lf 3318163) (lf 127557845188696) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286727) (lf 3244303) (lf 140751448047696) (lf 286727)) (node (lf 106113677910173) (lf 963862688562855976) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933703852103) (lf 139650862661696) (lf 48933703852103) (lf 48933703852103)) (node (lf 1099008067021611234) (lf 7305631306099873546252) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 900812294652502148) (lf 3342673) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1384489) (lf 1008913530995081268) (lf 1384489) (lf 1384489)) (node (lf 1098999269854716114) (lf 8264979100320919928860) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139104127639781) (lf 5903651739295679725588) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14429642899) (lf 10604339230) (lf 14429642899) (lf 14429642899)) (node (lf 131403384938639) (lf 1026937276360065108) (lf 131403384938639) (lf 131403384938639)) (node (lf 9150593986187843240088) (lf 9372080988917983051816) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 16980549861) (lf 122056126218266) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129237020685) (lf 756690508633669660) (lf 51129237020685) (lf 51129237020685)) (node (lf 67623924883483) (lf 102265050841116) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332689952801) (lf 8560009900915381501960) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304358985951) (lf 114360215797796) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1597603) (lf 3490077) (lf 129757942218856) (lf 1597603)) (node (lf 10699552938607316860963) (lf 878300894926897196) (lf 10699552938607316860963) (lf 10699552938607316860963)) (node (lf 128107668971721) (lf 139652339056726) (lf 128107668971721) (lf 128107668971721)) (node (lf 1071984270166999206) (lf 1146892) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 148437157003279) (lf 3490145) (lf 148437157003279) (lf 148437157003279)) (node (lf 1044928033423917192) (lf 963872584167505978) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 122609976631495) (lf 8412724189696705167388) (lf 122609976631495) (lf 122609976631495)) (node (lf 16040911023) (lf 90169885884436) (lf 16040911023) (lf 16040911023))) (node (node (lf 88520954929301) (lf 14228217940) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482805) (lf 1135024766928781398) (lf 1482805) (lf 1482805)) (node (lf 53332555767837) (lf 8412670162993851039802) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905641238745) (lf 93469226123296) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 990878240020267148) (lf 1008892087766876188) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228341807) (lf 117658348077086) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212113) (lf 127552476479496) (lf 123710025212113) (lf 123710025212113)) (node (lf 70927023611969) (lf 114360618450986) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1105927) (lf 3211569) (lf 8560289163674697580624) (lf 1105927)) (node (lf 99517145063587) (lf 1135001673426501676) (lf 99517145063587) (lf 99517145063587)) (node (lf 761937) (lf 8265105198911463276568) (lf 761937) (lf 761937)) (node (lf 15638257893) (lf 7969885229540465754124) (lf 15638257893) (lf 15638257893))) (node (node (lf 29139004497941) (lf 3211631) (lf 29139004497941) (lf 29139004497941)) (node (lf 8633913991695749628042) (lf 1008913531800387648) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 66526426882073) (lf 7822203200455068467230) (lf 66526426882073) (lf 66526426882073)) (node (lf 140753462198504) (lf 118757188632596) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 7969822190145161576596) (lf 878287699444989976) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1396149973103722518) (lf 1117018065000661092) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1135028616763703452) (lf 8412679184486756958292) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980599019) (lf 127554087092256) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606352326807) (lf 878300893987373086) (lf 122606352326807) (lf 122606352326807)) (node (lf 1581121) (lf 126455112319016) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 8560226073697495678984) (lf 123709622460577) (lf 123709622460577)) (node (lf 141304224751809) (lf 1622086) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 9740061028098481635332) (lf 3522875) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8412526040113556504708) (lf 1035935128356700206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430134419) (lf 6420241642551826022428) (lf 14430134419) (lf 14430134419)) (node (lf 15906726115) (lf 8560009904213916385294) (lf 15906726115) (lf 15906726115))) (node (node (lf 117110136348821) (lf 3187075) (lf 117110136348821) (lf 117110136348821)) (node (lf 1062944631225090188) (lf 1008916280780783688) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709622509721) (lf 7896161319033439420456) (lf 123709622509721) (lf 123709622509721)) (node (lf 137455329886418) (lf 7969714100451206758426) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 120409073868947) (lf 963853892469833752) (lf 120409073868947) (lf 120409073868947)) (node (lf 3825541145) (lf 86871619387416) (lf 3825541145) (lf 3825541145)) (node (lf 140202699612319) (lf 78074452492296) (lf 140202699612319) (lf 140202699612319)) (node (lf 139105067180253) (lf 9445723845626832846880) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1318945) (lf 1135014319085289502) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 117659421818926) (lf 1630279) (lf 1630279)) (node (lf 8634112179769926238370) (lf 5903624713299868942348) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3547567) (lf 129757942218856) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 129756868477016) (lf 1204357)) (node (lf 123708011454623) (lf 1026913083346157608) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933166964745) (lf 125357748158536) (lf 48933166964745) (lf 48933166964745)) (node (lf 1099008067021611172) (lf 9445453618654073847820) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1400971) (lf 3359063) (lf 1400971) (lf 1400971)) (node (lf 57727112224777) (lf 1035935128759353396) (lf 57727112224777) (lf 57727112224777)) (node (lf 1098999269854716052) (lf 8265042150715703230492) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16980484269) (lf 8117261028144852451348) (lf 16980484269) (lf 16980484269))) (node (node (lf 7895918115861830975622) (lf 11543863340) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1071952929991475342) (lf 1135023663659057236) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14967087323) (lf 9298023798844391161900) (lf 14967087323) (lf 14967087323)) (node (lf 16443547829) (lf 140747824168986) (lf 16443547829) (lf 16443547829))) (node (node (lf 121506840682651) (lf 878297595318222876) (lf 121506840682651) (lf 121506840682651)) (node (lf 105015911211163) (lf 123155772080156) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555800609) (lf 8117306057544056471560) (lf 53332555800609) (lf 53332555800609)) (node (lf 140203773386943) (lf 127554355527716) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1409359877) (lf 3178785) (lf 140753327095916) (lf 1409359877)) (node (lf 11476983971) (lf 954857688331354156) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874766045382) (lf 138553901154406) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1908841) (lf 127552744914956) (lf 1908841) (lf 1908841))) (node (node (lf 95667109314694) (lf 3391845) (lf 95667109314694) (lf 95667109314694)) (node (lf 32438747504683) (lf 1116994971498381370) (lf 32438747504683) (lf 32438747504683)) (node (lf 972895731106496662) (lf 9150611967044938924060) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 140203773452463) (lf 8191093040436098662420) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88520954912905) (lf 15033524320) (lf 88520954912905) (lf 88520954912905)) (node (lf 1387172460461588500) (lf 1026943873429831776) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 139103322218715) (lf 9298059838636526469184) (lf 139103322218715) (lf 139103322218715)) (node (lf 141303956054201) (lf 9445498665645463912480) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 52229017165851) (lf 1035935127148740636) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523341871) (lf 138549069316126) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490649) (lf 118756383326216) (lf 141302345490649) (lf 141302345490649)) (node (lf 70926620958785) (lf 127554758180906) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 9597689991) (lf 3391797) (lf 8560289168072744091736) (lf 9597689991)) (node (lf 125906229436579) (lf 810743599766863918) (lf 125906229436579) (lf 125906229436579)) (node (lf 761869) (lf 7822131141761518780444) (lf 761869) (lf 761869)) (node (lf 15638257833) (lf 9445705820233207054348) (lf 15638257833) (lf 15638257833))) (node (node (lf 83418980732527781374738436) (lf 3342703) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315234859) (lf 1035935129564659776) (lf 7315234859) (lf 7315234859)) (node (lf 66526426865737) (lf 8412490009113151242280) (lf 66526426865737) (lf 66526426865737)) (node (lf 140753327947984) (lf 129752305074196) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 1269787) (lf 774702708119928856) (lf 1269787) (lf 1269787)) (node (lf 1564839) (lf 1144039662764933220) (lf 1564839) (lf 1564839)) (node (lf 53332690001951) (lf 9371954913417183887446) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816731) (lf 7969885240535582031904) (lf 17114816731) (lf 17114816731))) (node (node (lf 87421577519247) (lf 954849991749959710) (lf 87421577519247) (lf 87421577519247)) (node (lf 11806492703664705568800) (lf 98967589650476) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9445746397716005191840) (lf 8560280116893024223240) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249018081) (lf 1818718) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9740205152083657170950) (lf 3522881) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 6912532515) (lf 1144009972192886830) (lf 6912532515) (lf 6912532515)) (node (lf 51133264076821) (lf 9150359765465805717532) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846282987) (lf 118756785979406) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822230218758660702340) (lf 3416479) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1433647) (lf 1035937878545055816) (lf 1433647) (lf 1433647)) (node (lf 123709622493385) (lf 9150548923247225389096) (lf 123709622493385) (lf 123709622493385)) (node (lf 8121131093) (lf 93468823470106) (lf 8121131093) (lf 8121131093))) (node (node (lf 8043618171440365453450) (lf 1026904287253135384) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416622761) (lf 105563317338136) (lf 12416622761) (lf 12416622761)) (node (lf 1144037465621479582) (lf 6051198663690790535176) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 139104664527069) (lf 9445795903220870905888) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 53328528793625) (lf 878296496611885096) (lf 53328528793625) (lf 53328528793625)) (node (lf 1468229558448218118) (lf 136351119769646) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 107598678076773038304280612) (lf 8117234002149041668108) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227913) (lf 120959567364166) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 127558113624156) (lf 1204359)) (node (lf 123708011454617) (lf 1116999921246863400) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729796874249) (lf 139651399532616) (lf 57729796874249) (lf 57729796874249)) (node (lf 13208337187768711561254) (lf 7305649320498383061004) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 774704907278172292) (lf 3490135) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 128104447402149) (lf 1135014320561684532) (lf 128104447402149) (lf 128104447402149)) (node (lf 12617996333166656897094) (lf 9298059818845317169180) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 69826438291503) (lf 87970862596116) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 48930482233365) (lf 12080734260) (lf 48930482233365) (lf 48930482233365)) (node (lf 3154485289) (lf 1008923973604081750) (lf 3154485289) (lf 3154485289)) (node (lf 14967070931) (lf 9371954890327439704108) (lf 14967070931) (lf 14967070931)) (node (lf 70926621024345) (lf 8117540254620284813338) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 88521223348365) (lf 864776899690758172) (lf 88521223348365) (lf 88521223348365)) (node (lf 137451705688218) (lf 139648446742556) (lf 137451705688218) (lf 137451705688218)) (node (lf 70925010280529) (lf 93467615510536) (lf 70925010280529) (lf 70925010280529)) (node (lf 1153061708313116862) (lf 7969885242734605287460) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 9445732873716808532038) (lf 2483200005)) (node (lf 24741763391523) (lf 1008900883859898412) (lf 24741763391523) (lf 24741763391523)) (node (lf 8560262142083443769480) (lf 6198817661073102192664) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500755017) (lf 114358605185036) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10134659219) (lf 3359079) (lf 10134659219) (lf 10134659219)) (node (lf 129204361732267) (lf 1144021520219095098) (lf 129204361732267) (lf 129204361732267)) (node (lf 53332287348821) (lf 9372062967922403770396) (lf 53332287348821) (lf 53332287348821)) (node (lf 16040960209) (lf 8560054943508725055508) (lf 16040960209) (lf 16040960209))) (node (node (lf 119307280490633) (lf 15436177510) (lf 119307280490633) (lf 119307280490633)) (node (lf 134152768102564) (lf 1117015865977405536) (lf 134152768102564) (lf 134152768102564)) (node (lf 139103053766813) (lf 9372062987713613070400) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153058410180837560) (lf 120957017227296) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 52228882915343) (lf 1144000076588236828) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575583) (lf 98967321215016) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490593) (lf 129751499767816) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304359002305) (lf 7969885246033140170794) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 10134610055) (lf 3522869) (lf 9445732885811436437596) (lf 10134610055)) (node (lf 125906229469349) (lf 954858787842981934) (lf 125906229469349) (lf 125906229469349)) (node (lf 15101206729) (lf 9297870667660967264284) (lf 15101206729) (lf 15101206729)) (node (lf 136904835899593) (lf 5903624714399380570126) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 99516339626131) (lf 3252619) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315234853) (lf 1135014321366990912) (lf 7315234853) (lf 7315234853)) (node (lf 66526963769369) (lf 8265006128515753967656) (lf 66526963769369) (lf 66526963769369)) (node (lf 811091) (lf 8560262109091584475156) (lf 811091) (lf 811091))) (node (node (lf 1270046982769172498) (lf 837753102903230488) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1515577) (lf 1144040758518464614) (lf 1515577) (lf 1515577)) (node (lf 1576312652513853470) (lf 9372081032898448162936) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 9372081034554964132026) (lf 8191327234213792120864) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606218043535) (lf 1008893187278503966) (lf 122606218043535) (lf 122606218043535)) (node (lf 140750441922744) (lf 123156845821996) (lf 140750441922744) (lf 140750441922744)) (node (lf 1859683) (lf 8707908112678497615880) (lf 1859683) (lf 1859683)) (node (lf 3162371) (lf 2097280) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92919001325701) (lf 3260743) (lf 92919001325701) (lf 92919001325701)) (node (lf 11342766215) (lf 864790093830291508) (lf 11342766215) (lf 11342766215)) (node (lf 12544308436063486623764) (lf 7822203199355556839452) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9224444023324234498218) (lf 120955809267726) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 2080579607) (lf 3383707) (lf 2080579607) (lf 2080579607)) (node (lf 25841409253391) (lf 1135017070347386952) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311307448473) (lf 9371954888128416448552) (lf 119311307448473) (lf 119311307448473)) (node (lf 8389566517) (lf 1261594) (lf 8389566517) (lf 8389566517))) (node (node (lf 18143888236557) (lf 1116976279800709144) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526425) (lf 123155503644696) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051161) (lf 8559955857719852957704) (lf 53332690051161) (lf 53332690051161)) (node (lf 1153060609606910172) (lf 1343524) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 53330676293661) (lf 878300894658461736) (lf 53330676293661) (lf 53330676293661)) (node (lf 127007083520135) (lf 138550948364346) (lf 127007083520135) (lf 127007083520135)) (node (lf 13134604257418583777316) (lf 84671790792716) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3178765) (lf 130855172161606) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 127557308317776) (lf 155653)) (node (lf 10625756967207516225560) (lf 900827139132686376) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8486466154191170060422) (lf 123158187999296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307766132901) (lf 8191048000041778364428) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 900812293645844612) (lf 3244369) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 15503581351) (lf 963869285632622644) (lf 15503581351) (lf 15503581351)) (node (lf 134705007239381) (lf 9297942725255005323292) (lf 134705007239381) (lf 134705007239381)) (node (lf 15906726117) (lf 140747018862606) (lf 15906726117) (lf 15906726117))) (node (node (lf 10268893319) (lf 13087473688) (lf 10268893319) (lf 10268893319)) (node (lf 105015105904783) (lf 1008922874092453972) (lf 105015105904783) (lf 105015105904783)) (node (lf 136903761928345) (lf 9371981909726180720680) (lf 136903761928345) (lf 136903761928345)) (node (lf 16712114405) (lf 108861986488346) (lf 16712114405) (lf 16712114405))) (node (node (lf 18143888187405) (lf 1144021517937393688) (lf 18143888187405) (lf 18143888187405)) (node (lf 9150449853405299277976) (lf 92369446043676) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010329689) (lf 87970057289736) (lf 70925010329689) (lf 70925010329689)) (node (lf 14093889002893577404478) (lf 127554355527716) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 1597579) (lf 3244315) (lf 129757271130206) (lf 1597579)) (node (lf 1008911880453079192) (lf 783720902490964012) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128107668906183) (lf 123159664394326) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407143526599) (lf 8117333081340843999244) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1171471) (lf 3342687) (lf 1171471) (lf 1171471)) (node (lf 128105521160329) (lf 900822189384204346) (lf 128105521160329) (lf 128105521160329)) (node (lf 119311441748167) (lf 9371900838335818137628) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114718443) (lf 8781370836397368541204) (lf 17114718443) (lf 17114718443))) (node (node (lf 84628054252196339615170568) (lf 13087801408) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 167130062766124) (lf 1035945575126450262) (lf 167130062766124) (lf 167130062766124)) (node (lf 9224371956933029675162) (lf 8265096203806836424750) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872496542763149099064) (lf 90170691190816) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8117288054694580748428) (lf 954870333855924252) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4362592303) (lf 105563719991326) (lf 4362592303) (lf 4362592303)) (node (lf 106390194929471083827036192) (lf 108860778528776) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 70927023841345) (lf 127554758180906) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11074117765) (lf 3309867) (lf 8191345275000580702288) (lf 11074117765)) (node (lf 55528894341157) (lf 1035935128222482476) (lf 55528894341157) (lf 55528894341157)) (node (lf 1794187) (lf 8265096191712208519192) (lf 1794187) (lf 1794187)) (node (lf 57731139051561) (lf 129751768203276) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 945840594210685075) (lf 3309929) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 8633859947400709554314) (lf 963875882702389312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53332287348761) (lf 7895981169550786134046) (lf 53332287348761) (lf 53332287348761)) (node (lf 15906709713) (lf 127553281785876) (lf 15906709713) (lf 15906709713))) (node (node (lf 119309428007049) (lf 16913031292) (lf 119309428007049) (lf 119309428007049)) (node (lf 466983) (lf 1035953267949748324) (lf 466983) (lf 466983)) (node (lf 1135030266232520916) (lf 9150620998433449492552) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8389615675) (lf 118757993938976) (lf 8389615675) (lf 8389615675))) (node (node (lf 105014166282395) (lf 783713205909569566) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819226783) (lf 117659019165736) (lf 12819226783) (lf 12819226783)) (node (lf 123709890896033) (lf 8191246156226359771144) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304358772929) (lf 8781641064469639168042) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 7305658333200028598407) (lf 3506487) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8412526040113757855906) (lf 1008913530592428078) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14698586323) (lf 8412471988117571960860) (lf 14698586323) (lf 14698586323)) (node (lf 136904835670185) (lf 7969687072256372719630) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 99516071190661) (lf 3473785) (lf 99516071190661) (lf 99516071190661)) (node (lf 130303739076749) (lf 963880280748900424) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311441764505) (lf 8486403086197690269736) (lf 119311441764505) (lf 119311441764505)) (node (lf 2056419) (lf 6272613645666841002010) (lf 2056419) (lf 2056419))) (node (node (lf 120407060603027) (lf 900827138058944536) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362543145) (lf 1144052853146370172) (lf 4362543145) (lf 4362543145)) (node (lf 123710025162911) (lf 8117197971152999383048) (lf 123710025162911) (lf 123710025162911)) (node (lf 14020102025499227619420) (lf 8560280130087163756576) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8191210140627843104910) (lf 1116979578335592478) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630403) (lf 105564793733166) (lf 1630403) (lf 1630403)) (node (lf 15772475619) (lf 8117206980551277395980) (lf 15772475619) (lf 15772475619)) (node (lf 3416479) (lf 140751984918616) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1161947396767268868) (lf 3260687) (lf 120960775323736) (lf 1161947396767268868)) (node (lf 123705863954589) (lf 963877533915988008) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729796874311) (lf 116561655005256) (lf 57729796874311) (lf 57729796874311)) (node (lf 1062977070778040484) (lf 7969714092754625363980) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1155211) (lf 3391829) (lf 1155211) (lf 1155211)) (node (lf 57727112241161) (lf 1026919680415924276) (lf 57727112241161) (lf 57727112241161)) (node (lf 990910679573217428) (lf 8412553052910864777244) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 139104127639725) (lf 6051225691885624573972) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671546503) (lf 13087522846) (lf 10671546503) (lf 10671546503)) (node (lf 131404458745999) (lf 1035944471856726100) (lf 131404458745999) (lf 131404458745999)) (node (lf 9150562459341049888920) (lf 7084333445201925619756) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16980549845) (lf 127553684439066) (lf 16980549845) (lf 16980549845))) (node (node (lf 10478164982626875818004) (lf 774704907143184412) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1414197357364863018) (lf 105563585773596) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 70925010329633) (lf 9445453616455050592264) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358887647) (lf 118758262374436) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 7158066364012550996100) (lf 3522845) (lf 130857453863016) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 864785695783780396) (lf 11208532131) (lf 11208532131)) (node (lf 119311039013001) (lf 136354475212896) (lf 119311039013001) (lf 119311039013001)) (node (lf 1044962122311188646) (lf 108861046964236) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1215997190170861574) (lf 3514795) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1044936279962468488) (lf 963877535123947578) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 122609976533143) (lf 9150593952646429409308) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114718383) (lf 7674584206371291693076) (lf 17114718383) (lf 17114718383))) (node (node (lf 88520954929289) (lf 14228676692) (lf 88520954929289) (lf 88520954929289)) (node (lf 1387172460663054372) (lf 1144031962425442390) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 68725987057693) (lf 8486457139288823463994) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905641238713) (lf 7305676353091263610912) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 990879889489035404) (lf 1008913529384468508) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4228341791) (lf 123155906297886) (lf 4228341791) (lf 4228341791)) (node (lf 141302345490653) (lf 130851011411976) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889590881) (lf 118758665027626) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1006706695) (lf 3244337) (lf 9445732879214366670928) (lf 1006706695)) (node (lf 125905424130211) (lf 1135014320024813612) (lf 125905424130211) (lf 125905424130211)) (node (lf 893009) (lf 9150548914451132366872) (lf 893009) (lf 893009)) (node (lf 136904835916005) (lf 8117459182130410602508) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46731190542357) (lf 3260783) (lf 46731190542357) (lf 46731190542357)) (node (lf 1417261) (lf 1026926277485690944) (lf 1417261) (lf 1417261)) (node (lf 53332287332425) (lf 8265006123018195828766) (lf 53332287332425) (lf 53332287332425)) (node (lf 130857723298000) (lf 120956211920916) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 7969822186296669536392) (lf 711652313336627224) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564857) (lf 1135032459752079460) (lf 1564857) (lf 1564857)) (node (lf 1135030266232471708) (lf 9150548947436481200212) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980599003) (lf 129753110380576) (lf 16980599003) (lf 16980599003))) (node (node (lf 105014166282383) (lf 864777999202385950) (lf 105014166282383) (lf 105014166282383)) (node (lf 8657575999) (lf 136350717116456) (lf 8657575999) (lf 8657575999)) (node (lf 141302345441441) (lf 8560262102494514708488) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249050849) (lf 1704016) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9740205143286557491204) (lf 3350935) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8412526040113757855876) (lf 1116988374428614702) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14698569875) (lf 6862963500321660567580) (lf 14698569875) (lf 14698569875)) (node (lf 16846266603) (lf 90169483231246) (lf 16846266603) (lf 16846266603))) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 129753983303820) (lf 1026930675532202056) (lf 129753983303820) (lf 129753983303820)) (node (lf 136903762043081) (lf 8265096200508301541416) (lf 136903762043081) (lf 136903762043081)) (node (lf 2007157) (lf 8117288053041151606810) (lf 2007157) (lf 2007157))) (node (node (lf 6862900449933387776138) (lf 963877532842246168) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639529) (lf 92369177608216) (lf 8120639529) (lf 8120639529)) (node (lf 140202699579551) (lf 8559928836122088685576) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224719085) (lf 8560289137286418513952) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 18144022470681) (lf 1144001176099864606) (lf 18144022470681) (lf 18144022470681)) (node (lf 56630687899719) (lf 123156980039726) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 130857453863016) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 130856380121176) (lf 1335429)) (node (lf 106113677893785) (lf 1026927928699289640) (lf 106113677893785) (lf 106113677893785)) (node (lf 57729259986953) (lf 126457259802696) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 6272631652368769122316) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3408215) (lf 1155085) (lf 1155085)) (node (lf 7046766601) (lf 1116991672963498036) (lf 7046766601) (lf 7046766601)) (node (lf 1761367) (lf 8412616103305648078876) (lf 1761367) (lf 1761367)) (node (lf 139104127590573) (lf 8191048004439824875540) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1253401) (lf 13087637548) (lf 1253401) (lf 1253401)) (node (lf 1071961176664260750) (lf 1135023667417153620) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832853203) (lf 9371810775139363586092) (lf 14832853203) (lf 14832853203)) (node (lf 16443416757) (lf 8560181047596826542106) (lf 16443416757) (lf 16443416757))) (node (node (lf 86322065875085) (lf 810733704162213916) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001260044443) (lf 125354795368476) (lf 138001260044443) (lf 138001260044443)) (node (lf 70925010313297) (lf 8191093033839028895752) (lf 70925010313297) (lf 70925010313297)) (node (lf 1153061709118554334) (lf 129753378816036) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 2483101701) (lf 3277089) (lf 140753461313646) (lf 2483101701)) (node (lf 15235113123) (lf 954870334929666092) (lf 15235113123) (lf 15235113123)) (node (lf 972891882211819656) (lf 138555109113976) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66527500755045) (lf 129751768203276) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 95668115988618) (lf 3424613) (lf 95668115988618) (lf 95668115988618)) (node (lf 1342097980676988962) (lf 1116999922454822970) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 999917878962077846) (lf 9371972895929856196636) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1144045712696983726) (lf 8560027921910960783380) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 101715631349909) (lf 15033983072) (lf 101715631349909) (lf 101715631349909)) (node (lf 101716973625493) (lf 1035951068926492768) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709890977949) (lf 9298167925027583557696) (lf 123709890977949) (lf 123709890977949)) (node (lf 136904835801273) (lf 1310752) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 52229017165839) (lf 1116978478823964700) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523341855) (lf 139648580960286) (lf 8523341855) (lf 8523341855)) (node (lf 123710025179297) (lf 120955406614536) (lf 123710025179297) (lf 123710025179297)) (node (lf 141304359002361) (lf 129753781469226) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 10134560903) (lf 3424565) (lf 9445732883612413182040) (lf 10134560903)) (node (lf 99517413531813) (lf 878300895061114926) (lf 99517413531813) (lf 99517413531813)) (node (lf 892941) (lf 7895918118056491204636) (lf 892941) (lf 892941)) (node (lf 16712016101) (lf 8191345237617185357836) (lf 16712016101) (lf 16712016101))) (node (node (lf 86321931657363) (lf 3482023) (lf 86321931657363) (lf 86321931657363)) (node (lf 24741897609229) (lf 1116998270033264704) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426865689) (lf 8264925063722461151272) (lf 66526426865689) (lf 66526426865689)) (node (lf 958563) (lf 130851816718356) (lf 958563) (lf 958563))) (node (node (lf 32437673631771) (lf 783709907374686232) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564823) (lf 1117019164512288870) (lf 1564823) (lf 1564823)) (node (lf 69825498701855) (lf 9372063005305799114848) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816699) (lf 8117459193125526880288) (lf 17114816699) (lf 17114816699))) (node (node (lf 105014032031887) (lf 954870333990141982) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197744801) (lf 105564659515436) (lf 141300197744801) (lf 141300197744801)) (node (lf 9445746397716005126304) (lf 8781641045777941495816) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17249018049) (lf 1900648) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9740205152083657170948) (lf 3547567) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 6912598055) (lf 1144021519413788718) (lf 6912598055) (lf 6912598055)) (node (lf 12544308438262711230546) (lf 9297933718055750565916) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16040943787) (lf 108861181181966) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230220957683957892) (lf 3441021) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3154468879) (lf 1117002668079775816) (lf 3154468879) (lf 3154468879)) (node (lf 136904298930389) (lf 8412724196293774934056) (lf 136904298930389) (lf 136904298930389)) (node (lf 8121131061) (lf 93468823470106) (lf 8121131061) (lf 8121131061))) (node (node (lf 8043618172539877081226) (lf 1026927927625547800) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416622745) (lf 109961363914776) (lf 12416622745) (lf 12416622745)) (node (lf 1144037465621446814) (lf 81372987424776) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445872513900345131228) (lf 93469494558756) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 53330676293663) (lf 783718703467708456) (lf 53330676293663) (lf 53330676293663)) (node (lf 1468229559387742214) (lf 116560715481146) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 13134568226422340206628) (lf 8559955859918876213260) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3260681) (lf 122059079008326) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335431) (lf 3490073) (lf 129757136912476) (lf 1335431)) (node (lf 864779649745649816) (lf 1134999474403246120) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 57730333745161) (lf 117661971955796) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108608643271) (lf 8707601870102859120652) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 85771370446980) (lf 3162463) (lf 85771370446980) (lf 85771370446980)) (node (lf 128104447402121) (lf 1144013270727770164) (lf 128104447402121) (lf 128104447402121)) (node (lf 12617996333166656897046) (lf 8265096193911231774748) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 201218077802542) (lf 7969714097152671875092) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 31337759285257) (lf 13087703092) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362461229) (lf 1008923977362178134) (lf 4362461229) (lf 4362461229)) (node (lf 16846151899) (lf 9298276000423524368428) (lf 16846151899) (lf 16846151899)) (node (lf 70926621024313) (lf 8191327230915257237530) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 121506840682645) (lf 878307490923020316) (lf 121506840682645) (lf 121506840682645)) (node (lf 137451504222362) (lf 92369580261406) (lf 137451504222362) (lf 137451504222362)) (node (lf 53332287299617) (lf 8117333079141820743688) (lf 53332287299617) (lf 53332287299617)) (node (lf 1148555359906676926) (lf 7969930278730879074340) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 9463472261) (lf 3375401) (lf 8117540284307098763344) (lf 9463472261)) (node (lf 29140078370853) (lf 1008913530458210348) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044953874766045320) (lf 6346391613663047041048) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 66527500754985) (lf 118756651761676) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10403094675) (lf 3408231) (lf 10403094675) (lf 10403094675)) (node (lf 129205167038635) (lf 900825487919087680) (lf 129205167038635) (lf 129205167038635)) (node (lf 48934106603593) (lf 9372080982320913285148) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248936169) (lf 1212436) (lf 17248936169) (lf 17248936169))) (node (node (lf 119309428007061) (lf 15436636262) (lf 119309428007061) (lf 119309428007061)) (node (lf 134152768102548) (lf 1135030260728823904) (lf 134152768102548) (lf 134152768102548)) (node (lf 139103322218709) (lf 9372081002112122585152) (lf 139103322218709) (lf 139103322218709)) (node (lf 1121530463204868280) (lf 127554087092256) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 86441664369572614550798358) (lf 1144021518205829148) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114341567) (lf 102265856147496) (lf 17114341567) (lf 17114341567)) (node (lf 123709890961617) (lf 130851011411976) (lf 123709890961617) (lf 123709890961617)) (node (lf 17249067257) (lf 8117540263416377835562) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 8781695136252470034526) (lf 11208351879)) (node (lf 125905424130181) (lf 954870335063883822) (lf 125905424130181) (lf 125905424130181)) (node (lf 15034097864) (lf 9371657643955939688476) (lf 15034097864) (lf 15034097864)) (node (lf 136904835899561) (lf 81373390077966) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117108525670547) (lf 3375481) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315234829) (lf 1144019867797536832) (lf 7315234829) (lf 7315234829)) (node (lf 66526426767385) (lf 9150449844055423057960) (lf 66526426767385) (lf 66526426767385)) (node (lf 1666398940121808978) (lf 8781623037976501747732) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 87421711769747) (lf 878304192119652376) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543157) (lf 1144040762276560998) (lf 4362543157) (lf 4362543157)) (node (lf 1576329145255452702) (lf 5460866824533992112136) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 2072701) (lf 8560262115688654241824) (lf 2072701) (lf 2072701))) (node (node (lf 122608365592719) (lf 1008913529518686238) (lf 122608365592719) (lf 122608365592719)) (node (lf 1153027620231119008) (lf 125355869110316) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6913040483) (lf 5682236762817187397644) (lf 6913040483) (lf 6913040483)) (node (lf 3195139) (lf 120959567364166) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110511187370117) (lf 3293511) (lf 110511187370117) (lf 110511187370117)) (node (lf 15503532199) (lf 878307492533633076) (lf 15503532199) (lf 15503532199)) (node (lf 12544308438262711230484) (lf 7895990175650529263644) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1941613) (lf 122055320911886) (lf 1941613) (lf 1941613))) (node (node (lf 5838675991) (lf 3408255) (lf 5838675991) (lf 5838675991)) (node (lf 61026049810447) (lf 1144024265844047944) (lf 61026049810447) (lf 61026049810447)) (node (lf 136903762026649) (lf 8486529186987256873000) (lf 136903762026649) (lf 136903762026649)) (node (lf 7852564565) (lf 118757591285786) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129505521691) (lf 1116999920173121560) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711688377) (lf 136349643374616) (lf 16711688377) (lf 16711688377)) (node (lf 53332690051153) (lf 6272586614173472079880) (lf 53332690051153) (lf 53332690051153)) (node (lf 1139548161054703836) (lf 108862657576996) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 53330676293657) (lf 837761898996252712) (lf 53330676293657) (lf 53330676293657)) (node (lf 127008023044231) (lf 139650460008506) (lf 127008023044231) (lf 127008023044231)) (node (lf 130307766132963) (lf 7305604284502109274124) (lf 130307766132963) (lf 130307766132963)) (node (lf 3195149) (lf 140750776959046) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 286725) (lf 3162383) (lf 129756331606096) (lf 286725)) (node (lf 10625756967207516209176) (lf 954855489308098600) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1035945575395639430) (lf 136352327729216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 134705812644005) (lf 87970325725196) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7379454317793297612932) (lf 3260753) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15503515783) (lf 963877534721294388) (lf 15503515783) (lf 15503515783)) (node (lf 121510599237781) (lf 9371729701549977747484) (lf 121510599237781) (lf 121510599237781)) (node (lf 16980484331) (lf 8560226076996030562318) (lf 16980484331) (lf 16980484331))) (node (node (lf 14429659287) (lf 10470121500) (lf 14429659287) (lf 14429659287)) (node (lf 131404458746027) (lf 1008922877850550356) (lf 131404458746027) (lf 131404458746027)) (node (lf 9150593986187843240136) (lf 9298275998224501112872) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 16712114389) (lf 114359544709146) (lf 16712114389) (lf 16712114389))) (node (node (lf 51129505521685) (lf 711654512359882780) (lf 51129505521685) (lf 51129505521685)) (node (lf 1531963) (lf 94568469331996) (lf 1531963) (lf 1531963)) (node (lf 53332690018337) (lf 87970057289736) (lf 53332690018337) (lf 53332690018337)) (node (lf 14093889002893577273406) (lf 129753378816036) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 1335443) (lf 3277083) (lf 130856782774366) (lf 1335443)) (node (lf 1008911880453062808) (lf 878297596391964716) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 119310502125705) (lf 136353804124246) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407143297191) (lf 8707628891700623392780) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 148436083138566) (lf 3375457) (lf 148436083138566) (lf 148436083138566)) (node (lf 828755251310133384) (lf 954865384912748602) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 122610110881991) (lf 8265105201110486532124) (lf 122610110881991) (lf 122610110881991)) (node (lf 16040943791) (lf 9445453623052120358932) (lf 16040943791) (lf 16040943791))) (node (node (lf 84628054252200188107210760) (lf 13422911560) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 167130062766120) (lf 1117010368419266646) (lf 167130062766120) (lf 167130062766120)) (node (lf 1810525) (lf 9371900848231422787630) (lf 1810525) (lf 1810525)) (node (lf 13872528070709319761976) (lf 8117306070738196004896) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 990879889489084564) (lf 963856091493089308) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362592287) (lf 109961766567966) (lf 4362592287) (lf 4362592287)) (node (lf 106390194929469984315408416) (lf 118756383326216) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 70927023808609) (lf 130853293113386) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11074183301) (lf 3326251) (lf 8560280156475442823248) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 1116987274916986924) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1925259) (lf 8412670144302153367576) (lf 1925259) (lf 1925259)) (node (lf 66527500509225) (lf 130851279847436) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1220629) (lf 3195245) (lf 1220629) (lf 1220629)) (node (lf 8633913991695816810634) (lf 963877535526600768) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 66526426882121) (lf 8264916051025648255006) (lf 66526426882121) (lf 66526426882121)) (node (lf 17248919761) (lf 108861583835156) (lf 17248919761) (lf 17248919761))) (node (node (lf 6789122479188201341064) (lf 17046790270) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 516135) (lf 1035953271707844708) (lf 516135) (lf 516135)) (node (lf 1008927827197329564) (lf 9298276015816687157320) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8523833403) (lf 120957017227296) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606352326811) (lf 878297595452440606) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114325167) (lf 123156577386536) (lf 17114325167) (lf 17114325167)) (node (lf 141302345474209) (lf 8560181037701221892104) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249050873) (lf 8781695107665167712298) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1122313) (lf 3359035) (lf 1122313) (lf 1122313)) (node (lf 8412490009117514285188) (lf 1026927929101942830) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14295916691) (lf 8486258964412544385052) (lf 14295916691) (lf 14295916691)) (node (lf 9150634525732254580904) (lf 87970459942926) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 117108257235077) (lf 3506553) (lf 117108257235077) (lf 117108257235077)) (node (lf 95119165653132) (lf 963880284506996808) (lf 95119165653132) (lf 95119165653132)) (node (lf 123709622509769) (lf 9150485872852442087464) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056403) (lf 87971265249306) (lf 2056403) (lf 2056403))) (node (node (lf 120409073885339) (lf 954846693215076376) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362543129) (lf 1144052856904466556) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862815) (lf 8559919828922833928200) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224768237) (lf 8707854082677108604960) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 8191210140627843072142) (lf 1116999920575774750) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1728707) (lf 109962840309806) (lf 1728707) (lf 1728707)) (node (lf 15504007331) (lf 8559928838321111941132) (lf 15504007331) (lf 15504007331)) (node (lf 3449251) (lf 127558113624156) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 3293455) (lf 122060286967896) (lf 1106053)) (node (lf 106113677910169) (lf 1008898684836642856) (lf 106113677910169) (lf 106113677910169)) (node (lf 44535120453641) (lf 117661166649416) (lf 44535120453641) (lf 44535120453641)) (node (lf 1099005867797004452) (lf 8117288045344570212364) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1171595) (lf 3473749) (lf 1171595) (lf 1171595)) (node (lf 2751766537) (lf 1026927929504596020) (lf 2751766537) (lf 2751766537)) (node (lf 1098997070630109332) (lf 9150422815860589019164) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16980484325) (lf 84672327663636) (lf 16980484325) (lf 16980484325))) (node (node (lf 14429708439) (lf 11275427880) (lf 14429708439) (lf 14429708439)) (node (lf 855780147877691534) (lf 1035944475614822484) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9150593986187843141784) (lf 8265006130714777223212) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16980549813) (lf 129752707727386) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521223397525) (lf 878296495806578716) (lf 88521223397525) (lf 88521223397525)) (node (lf 1414197357364863002) (lf 109961632350236) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 53332555800657) (lf 90169080578056) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304358756543) (lf 120957285662756) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1089541) (lf 3359007) (lf 140753058660456) (lf 1089541)) (node (lf 11476967587) (lf 878307491996762156) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035209) (lf 138553498501216) (lf 128107132035209) (lf 128107132035209)) (node (lf 1071984270166769830) (lf 118756651761676) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 96217938911367) (lf 3539297) (lf 96217938911367) (lf 96217938911367)) (node (lf 1044936279962452104) (lf 1008908580441292858) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 999917878962176198) (lf 9298167905236374257692) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 131407411994799) (lf 7969732111551181389844) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 119307817394327) (lf 14362435670) (lf 119307817394327) (lf 119307817394327)) (node (lf 1387172460663054356) (lf 1144031966183538774) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 68725718556701) (lf 9150539925943575281722) (lf 68725718556701) (lf 68725718556701)) (node (lf 136905641107641) (lf 8117333092335960277024) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1302559) (lf 1026927927893983260) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 125354929586206) (lf 8523341883) (lf 8523341883)) (node (lf 123710025212065) (lf 108860778528776) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926889590849) (lf 120957688315946) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4764803079) (lf 3309873) (lf 8191345279398627213400) (lf 4764803079)) (node (lf 99517413499043) (lf 1144008872681259052) (lf 99517413499043) (lf 99517413499043)) (node (lf 663565) (lf 9150593950447406153752) (lf 663565) (lf 663565)) (node (lf 16712016103) (lf 8117540246923703418892) (lf 16712016103) (lf 16712016103))) (node (node (lf 46732801155093) (lf 3285391) (lf 46732801155093) (lf 46732801155093)) (node (lf 3020251173) (lf 1026927930309902400) (lf 3020251173) (lf 3020251173)) (node (lf 66526963769429) (lf 9150539910550412492830) (lf 66526963769429) (lf 66526963769429)) (node (lf 140753462198480) (lf 122055723565076) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 7969822190145161576584) (lf 756688309610414104) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515687) (lf 1135032463510175844) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 9150593983432754987092) (lf 1826911) (lf 1826911)) (node (lf 16980598971) (lf 130852622024736) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606352326799) (lf 878307491057238046) (lf 122606352326799) (lf 122606352326799)) (node (lf 70922862583841) (lf 138549740404776) (lf 70922862583841) (lf 70922862583841)) (node (lf 141302345375905) (lf 8781623031379431981064) (lf 141302345375905) (lf 141302345375905)) (node (lf 17249050817) (lf 1769560) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9740205152082650513412) (lf 3408193) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3154452519) (lf 1116999921649516590) (lf 3154452519) (lf 3154452519)) (node (lf 8043744303020015894674) (lf 7822194192156302082076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 15906726059) (lf 93468018163726) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822122132367603810436) (lf 3375485) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1062944631225090188) (lf 1026930679290298440) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441666201) (lf 9150539916047970631720) (lf 119311441666201) (lf 119311441666201)) (node (lf 8389599349) (lf 90170288537626) (lf 8389599349) (lf 8389599349))) (node (node (lf 8043492070650799079562) (lf 1008889888743620632) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120639513) (lf 94568200896536) (lf 8120639513) (lf 8120639513)) (node (lf 1144037465621479638) (lf 5682263782215928414216) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224719069) (lf 8707908125872637149216) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 35736342749213) (lf 1144021518340046878) (lf 35736342749213) (lf 35736342749213)) (node (lf 1468229559387750471) (lf 125356003328046) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 59930430971941) (lf 81373255860236) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178761) (lf 114362497499206) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 140751984918616) (lf 1597573)) (node (lf 123705863938201) (lf 1035920282600914984) (lf 123705863938201) (lf 123705863938201)) (node (lf 57730333810761) (lf 136352864600136) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029942616135) (lf 90169349013516) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3020136461) (lf 3424599) (lf 3020136461) (lf 3020136461)) (node (lf 89464347826474012186542088) (lf 1116999922052169780) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 52232775721031) (lf 8486403079600620503068) (lf 52232775721031) (lf 52232775721031)) (node (lf 1135037413930598572) (lf 8559982885914686996500) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 18143619768329) (lf 11678081070) (lf 18143619768329) (lf 18143619768329)) (node (lf 1071961176664227982) (lf 1144030862913814612) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16846135515) (lf 8265105209906579554348) (lf 16846135515) (lf 16846135515)) (node (lf 9298276040562678857908) (lf 8707755000186771390490) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 121506572230805) (lf 878300893853155356) (lf 121506572230805) (lf 121506572230805)) (node (lf 104466155389082) (lf 136349911810076) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332555735073) (lf 8560027915313891016712) (lf 53332555735073) (lf 53332555735073)) (node (lf 1153061709118554302) (lf 130852890460196) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1409392645) (lf 3326241) (lf 7969930297422576746566) (lf 1409392645)) (node (lf 1017906985415508131) (lf 963864887586111532) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1044949476249747592) (lf 139654620758136) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 57731273498697) (lf 130851279847436) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 783713206178758790) (lf 3457381) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 96218878664867) (lf 1135014320964337722) (lf 96218878664867) (lf 96218878664867)) (node (lf 999917328870719638) (lf 9150620974244193681436) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16040960233) (lf 93468420816916) (lf 16040960233) (lf 16040960233))) (node (node (lf 119307817394325) (lf 15301959780) (lf 119307817394325) (lf 119307817394325)) (node (lf 134702322458773) (lf 1035951072684589152) (lf 134702322458773) (lf 134702322458773)) (node (lf 139103053766869) (lf 9371954901322555981888) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058410180968664) (lf 108862389141536) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 52228882915351) (lf 1116999920441557020) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953575611) (lf 94569274638376) (lf 12953575611) (lf 12953575611)) (node (lf 141302345490641) (lf 122054918258696) (lf 141302345490641) (lf 141302345490641)) (node (lf 17249067261) (lf 130853293113386) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 11208302727) (lf 3473717) (lf 8707908156658962727000) (lf 11208302727)) (node (lf 125905692598437) (lf 878307492130979886) (lf 125905692598437) (lf 125905692598437)) (node (lf 1712209) (lf 8264852999531353325596) (lf 1712209) (lf 1712209)) (node (lf 15638241481) (lf 8560280119092047478796) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516071190675) (lf 3359091) (lf 99516071190675) (lf 99516071190675)) (node (lf 59926403964941) (lf 1116999922857476160) (lf 59926403964941) (lf 59926403964941)) (node (lf 66526963769417) (lf 7822257249148155150376) (lf 66526963769417) (lf 66526963769417)) (node (lf 958547) (lf 140747421515796) (lf 958547) (lf 958547))) (node (node (lf 10404224882845128286226) (lf 878297595049787416) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1368215) (lf 1135033559263707238) (lf 1368215) (lf 1368215)) (node (lf 69825364418591) (lf 9372081019704308629600) (lf 69825364418591) (lf 69825364418591)) (node (lf 16846250171) (lf 8560181050895361425440) (lf 16846250171) (lf 16846250171))) (node (node (lf 122606218076303) (lf 963857191004717086) (lf 122606218076303) (lf 122606218076303)) (node (lf 141300197695649) (lf 109962706092076) (lf 141300197695649) (lf 141300197695649)) (node (lf 9445746397715736690848) (lf 9445723832432693313544) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 17248821441) (lf 1933420) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 92919001325703) (lf 3162439) (lf 92919001325703) (lf 92919001325703)) (node (lf 11342766243) (lf 837768496066019380) (lf 11342766243) (lf 11342766243)) (node (lf 12544200349672429731860) (lf 9371720694350722990108) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 15772442795) (lf 114358739402766) (lf 15772442795) (lf 15772442795))) (node (node (lf 7822230220957885309060) (lf 3539325) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449468971) (lf 1117002671837872200) (lf 7449468971) (lf 7449468971)) (node (lf 123709622493337) (lf 9150593959243499175976) (lf 123709622493337) (lf 123709622493337)) (node (lf 8389566565) (lf 7305676349792728727578) (lf 8389566565) (lf 8389566565))) (node (node (lf 1286173) (lf 1035911486507892760) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 116558433779736) (lf 16711622837) (lf 16711622837)) (node (lf 1144036915530088606) (lf 8117233999950018412552) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 1153060609606975724) (lf 93469494558756) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 35736342732825) (lf 878297596123529256) (lf 35736342732825) (lf 35736342732825)) (node (lf 127008023060679) (lf 123157785346106) (lf 127008023060679) (lf 127008023060679)) (node (lf 13134604255219359170596) (lf 5903651734897633214476) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3293449) (lf 127556637229126) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3522841) (lf 130856648556636) (lf 1597575)) (node (lf 1008894837821505688) (lf 1135014319756378152) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 119311039013063) (lf 123159530176596) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407277777095) (lf 93467883945996) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 94567463469188) (lf 3211615) (lf 94567463469188) (lf 94567463469188)) (node (lf 101716168319113) (lf 1144021519816441908) (lf 101716168319113) (lf 101716168319113)) (node (lf 12617969311018801217558) (lf 8412670146501176623132) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 201219084509230) (lf 8117288049742616723476) (lf 201219084509230) (lf 201219084509230))) (node (node (lf 48929945329673) (lf 12483387450) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362461225) (lf 1026938372113596502) (lf 4362461225) (lf 4362461225)) (node (lf 14967070875) (lf 9372062976718496792620) (lf 14967070875) (lf 14967070875)) (node (lf 13872528070710125199448) (lf 9445705827929788448794) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 121506840682637) (lf 900805696709787676) (lf 121506840682637) (lf 121506840682637)) (node (lf 1126004372998013082) (lf 94568603549726) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 70925010280481) (lf 8191120055436793167880) (lf 70925010280481) (lf 70925010280481)) (node (lf 2105473) (lf 8560280132286187012132) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000343173) (lf 3457321) (lf 8191327260602071187536) (lf 10000343173)) (node (lf 24741763391493) (lf 1026915282369413164) (lf 24741763391493) (lf 24741763391493)) (node (lf 1794243) (lf 7379409281792660979736) (lf 1794243) (lf 1794243)) (node (lf 57731273269289) (lf 120955675049996) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 14161191059) (lf 3424615) (lf 14161191059) (lf 14161191059)) (node (lf 129204361715875) (lf 900827140743299136) (lf 129204361715875) (lf 129204361715875)) (node (lf 66526426882133) (lf 7822176178857304195102) (lf 66526426882133) (lf 66526426882133)) (node (lf 16040927441) (lf 108861583835156) (lf 16040927441) (lf 16040927441))) (node (node (lf 101715631349897) (lf 16644137080) (lf 101715631349897) (lf 101715631349897)) (node (lf 1098979476296204436) (lf 1135030264486920288) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709890928797) (lf 9371909869724328706120) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153058409375531192) (lf 130852622024736) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 86441664369572614550765582) (lf 756691608145297438) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325103) (lf 105564391079976) (lf 12819325103) (lf 12819325103)) (node (lf 141302345474265) (lf 140746616209416) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358969537) (lf 8191327239711350259754) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13355835527) (lf 3408183) (lf 9445777922907221852254) (lf 13355835527)) (node (lf 125906229502117) (lf 963865987097739310) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728595) (lf 7379454319987958022172) (lf 1728595) (lf 1728595)) (node (lf 16712016073) (lf 7969660050658608447502) (lf 16712016073) (lf 16712016073))) (node (node (lf 86321931657349) (lf 3408249) (lf 86321931657349) (lf 86321931657349)) (node (lf 95119232770189) (lf 1144021520621748288) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709622509781) (lf 9298023796645367906344) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056437) (lf 9445705824631253565460) (lf 2056437) (lf 2056437))) (node (node (lf 102815008792731) (lf 864774700667502616) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639465) (lf 1135043458626453624) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862875) (lf 5682227753418909384712) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889607277) (lf 8781623044573571514400) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 7010483411371519295630) (lf 1026907585788018718) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 140750441922720) (lf 136350985551916) (lf 140750441922720) (lf 140750441922720)) (node (lf 6913024035) (lf 78074720927756) (lf 6913024035) (lf 6913024035)) (node (lf 3219847) (lf 127556637229126) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110512261243017) (lf 3342663) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745419427) (lf 900818890849321012) (lf 11745419427) (lf 11745419427)) (node (lf 121510599237843) (lf 8264925057125391384604) (lf 121510599237843) (lf 121510599237843)) (node (lf 8389501029) (lf 127552879132686) (lf 8389501029) (lf 8389501029))) (node (node (lf 5838725143) (lf 3441023) (lf 5838725143) (lf 5838725143)) (node (lf 61026049777679) (lf 1144024269602144328) (lf 61026049777679) (lf 61026049777679)) (node (lf 136904298930377) (lf 9150611973642008690728) (lf 136904298930377) (lf 136904298930377)) (node (lf 7852564533) (lf 120956614574106) (lf 7852564533) (lf 7852564533))) (node (node (lf 15944730714125) (lf 1134990678310223896) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416524441) (lf 138548666662936) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329693) (lf 84671522357256) (lf 70925010329693) (lf 70925010329693)) (node (lf 1153060609204256988) (lf 118758262374436) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10625612834976808796184) (lf 864783496760524840) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1035945575462789314) (lf 109964048269376) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108474425509) (lf 7674539165976971395084) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244301) (lf 118761215164496) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155655) (lf 3211535) (lf 130855843250256) (lf 155655)) (node (lf 88521357631641) (lf 954870334661230632) (lf 88521357631641) (lf 88521357631641)) (node (lf 1646665) (lf 138551351017536) (lf 1646665) (lf 1646665)) (node (lf 134706081079461) (lf 87970325725196) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 900812294652502150) (lf 3293521) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8486285992611741450374) (lf 1008905281906409524) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 134705007206549) (lf 7822257242551085383708) (lf 134705007206549) (lf 134705007206549)) (node (lf 15906726061) (lf 8191327224318187470862) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671546515) (lf 13087506460) (lf 10671546515) (lf 10671546515)) (node (lf 131403384971407) (lf 1026937272601968724) (lf 131403384971407) (lf 131403384971407)) (node (lf 8265118743802991411352) (lf 9372062974519473537064) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 16712114357) (lf 120956614574106) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129505521677) (lf 878288799225069596) (lf 51129505521677) (lf 51129505521677)) (node (lf 34638576050203) (lf 98966515908636) (lf 34638576050203) (lf 34638576050203)) (node (lf 70925010329681) (lf 7305631303900850290696) (lf 70925010329681) (lf 70925010329681)) (node (lf 14093889002892771967038) (lf 108862657576996) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 1597587) (lf 3326235) (lf 140752387571806) (lf 1597587)) (node (lf 2885984291) (lf 810742500255236140) (lf 2885984291) (lf 2885984291)) (node (lf 128106595147913) (lf 138552827412566) (lf 128106595147913) (lf 128106595147913)) (node (lf 1071984270166999238) (lf 9445498654650347634700) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 148437156880390) (lf 3440993) (lf 148437156880390) (lf 148437156880390)) (node (lf 1044936279962468516) (lf 954870335869190202) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 122610110881943) (lf 9371909845535072895004) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114718439) (lf 90169885884436) (lf 17114718439) (lf 17114718439))) (node (node (lf 84628054252200188107194376) (lf 13423370312) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 167130062749736) (lf 1135024763170685014) (lf 167130062749736) (lf 167130062749736)) (node (lf 68725987057749) (lf 9150593962542034059310) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303956283609) (lf 8707601881097975398432) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 990879889489084556) (lf 963877533110681628) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8523358271) (lf 116558836432926) (lf 8523358271) (lf 8523358271)) (node (lf 123710025212121) (lf 120955406614536) (lf 123710025212121) (lf 123710025212121)) (node (lf 70927023808577) (lf 108863060230186) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 738671712145571973) (lf 3178801) (lf 9445723872015111913552) (lf 738671712145571973)) (node (lf 95119098552483) (lf 1116999921515298860) (lf 95119098552483) (lf 95119098552483)) (node (lf 128657491771530) (lf 9150539907251877609496) (lf 128657491771530) (lf 128657491771530)) (node (lf 13282196222757367775272) (lf 140746884644876) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 15944596496403) (lf 3162479) (lf 15944596496403) (lf 15944596496403)) (node (lf 8633913990596238000266) (lf 1008911878976176192) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48934106505241) (lf 9371720695450234617886) (lf 48934106505241) (lf 48934106505241)) (node (lf 17248886993) (lf 114359142055956) (lf 17248886993) (lf 17248886993))) (node (node (lf 7969714099905612644488) (lf 17047249022) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 516119) (lf 1117018061242564708) (lf 516119) (lf 516119)) (node (lf 1135030266232520860) (lf 8265105231896812109908) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17114833147) (lf 122056528871456) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357582479) (lf 810734803673841694) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325151) (lf 125355600674856) (lf 17114325151) (lf 17114325151)) (node (lf 141302345441489) (lf 7969930263337716285448) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304224751841) (lf 9445777894319919530026) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 40134926082057) (lf 3391803) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526037914533249156) (lf 1035923581135798318) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698602707) (lf 9150341751067296202780) (lf 14698602707) (lf 14698602707)) (node (lf 16040960235) (lf 7969714093854136991758) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136316053) (lf 3539321) (lf 117110136316053) (lf 117110136316053)) (node (lf 129753983303844) (lf 1008916277022687304) (lf 129753983303844) (lf 129753983303844)) (node (lf 136904298930391) (lf 9371846801737359360040) (lf 136904298930391) (lf 136904298930391)) (node (lf 1859795) (lf 87971265249306) (lf 1859795) (lf 1859795))) (node (node (lf 120409073901723) (lf 954870333587488792) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120705081) (lf 85772107743256) (lf 8120705081) (lf 8120705081)) (node (lf 122610245099679) (lf 5460875831733246869512) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224768221) (lf 8781641058972081029152) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 8191210140077751713934) (lf 1134993976845107230) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1859779) (lf 116559910174766) (lf 1859779) (lf 1859779)) (node (lf 15772442787) (lf 5682263784414951669772) (lf 15772442787) (lf 15772442787)) (node (lf 3514795) (lf 130856648556636) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3326223) (lf 127557845188696) (lf 1138821)) (node (lf 123705863954585) (lf 1008913530189774888) (lf 123705863954585) (lf 123705863954585)) (node (lf 57730333745223) (lf 123158724870216) (lf 57730333745223) (lf 57730333745223)) (node (lf 1099008066820260004) (lf 8560009903114404757516) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1269899) (lf 3490133) (lf 1269899) (lf 1269899)) (node (lf 7046766629) (lf 1035926879670681652) (lf 7046766629) (lf 7046766629)) (node (lf 1098999269653364884) (lf 9371783744745506291740) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 15906676909) (lf 7969687075554907602964) (lf 15906676909) (lf 15906676909))) (node (node (lf 14429642887) (lf 13087604776) (lf 14429642887) (lf 14429642887)) (node (lf 1071961176664260774) (lf 1117009268907638868) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9150593986187708924056) (lf 9150449846254446313516) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16443547861) (lf 130852219371546) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521223397517) (lf 783712106397941788) (lf 88521223397517) (lf 88521223397517)) (node (lf 11585104751532957843482) (lf 116558702215196) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 70925010313305) (lf 90169080578056) (lf 70925010313305) (lf 70925010313305)) (node (lf 140204578824415) (lf 122056797306916) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 872488965) (lf 3440927) (lf 130857722298476) (lf 872488965)) (node (lf 15235063971) (lf 900814492802809900) (lf 15235063971) (lf 15235063971)) (node (lf 128107668906121) (lf 139653010145376) (lf 128107668906121) (lf 128107668906121)) (node (lf 1071983720075411622) (lf 120955675049996) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 86871016292486) (lf 3375461) (lf 86871016292486) (lf 86871016292486)) (node (lf 1400875) (lf 1035930178205564986) (lf 1400875) (lf 1400875)) (node (lf 999917878962176150) (lf 9371954881531346681884) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140203773485231) (lf 8117306064141126238228) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 119307280507017) (lf 14362894422) (lf 119307280507017) (lf 119307280507017)) (node (lf 11363716797751741415444) (lf 1026943869671735392) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 123709890978005) (lf 9150485886046581620800) (lf 123709890978005) (lf 123709890978005)) (node (lf 141303956185305) (lf 8781415878990712094752) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 18144022454287) (lf 1035913685531148316) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228243487) (lf 136350046027806) (lf 4228243487) (lf 4228243487)) (node (lf 123710025179345) (lf 114358336749576) (lf 123710025179345) (lf 123710025179345)) (node (lf 70926889394241) (lf 122057199960106) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4764852231) (lf 3375413) (lf 9445723876413158424664) (lf 4764852231)) (node (lf 125905692565667) (lf 1144021519279570988) (lf 125905692565667) (lf 125905692565667)) (node (lf 893021) (lf 6420178592157042720796) (lf 893021) (lf 893021)) (node (lf 15638257865) (lf 8560262104693537964044) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801187861) (lf 3309935) (lf 46732801187861) (lf 46732801187861)) (node (lf 3020251149) (lf 1035933476740448320) (lf 3020251149) (lf 3020251149)) (node (lf 53332287332377) (lf 8412724190796216795166) (lf 53332287332377) (lf 53332287332377)) (node (lf 140753462165712) (lf 127553281785876) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 7969822190145161560200) (lf 878294296514854936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1515671) (lf 1144039659006836836) (lf 1515671) (lf 1515671)) (node (lf 69825498701911) (lf 9150593984532266614870) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816747) (lf 140748226822176) (lf 17114816747) (lf 17114816747))) (node (node (lf 122608365609119) (lf 900806796221415454) (lf 122608365609119) (lf 122608365609119)) (node (lf 8657575969) (lf 139649252048936) (lf 8657575969) (lf 8657575969)) (node (lf 9445746397716005191888) (lf 8191345235418162102280) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141304224555201) (lf 1802332) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 79791760605869319544422404) (lf 3440961) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6912548903) (lf 1135014320159031342) (lf 6912548903) (lf 6912548903)) (node (lf 1744981) (lf 8264916049926136627228) (lf 1744981) (lf 1744981)) (node (lf 16040943843) (lf 1163278) (lf 16040943843) (lf 16040943843))) (node (node (lf 7822230220957885309074) (lf 3391869) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 129753983254668) (lf 1035937874786959432) (lf 129753983254668) (lf 129753983254668)) (node (lf 136903762043033) (lf 8265105207707556298792) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121131109) (lf 90170288537626) (lf 8121131109) (lf 8121131109))) (node (node (lf 8043618172539944263818) (lf 1008913529116033048) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526453) (lf 95667712540696) (lf 12953526453) (lf 12953526453)) (node (lf 1008928926708973726) (lf 5903624711100845686792) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304224653533) (lf 9445777888822361391136) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 35736342749209) (lf 774711504212951080) (lf 35736342749209) (lf 35736342749209)) (node (lf 1468220762355195910) (lf 126455514972206) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 13134604257418583777378) (lf 81373255860236) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3211529) (lf 118760544075846) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 122060555403356) (lf 1138823)) (node (lf 123708011454621) (lf 1035935127954047016) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933703852041) (lf 138551887888456) (lf 48933703852041) (lf 48933703852041)) (node (lf 13208364209916567371814) (lf 90169349013516) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 1206988891270258692) (lf 3473751) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 92919941079177) (lf 1135006071473012788) (lf 92919941079177) (lf 92919941079177)) (node (lf 52232641470535) (lf 9150485866255372320796) (lf 52232641470535) (lf 52232641470535)) (node (lf 1957999) (lf 87970862596116) (lf 1957999) (lf 1957999))) (node (node (lf 18143619751945) (lf 13087653934) (lf 18143619751945) (lf 18143619751945)) (node (lf 8781505959233624260750) (lf 1144030866671910996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832853147) (lf 9371909854331165917228) (lf 14832853147) (lf 14832853147)) (node (lf 2039929) (lf 7969930273233320935450) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230797) (lf 837755301926486044) (lf 121506572230797) (lf 121506572230797)) (node (lf 137451705688234) (lf 138548935098396) (lf 137451705688234) (lf 137451705688234)) (node (lf 70925010313249) (lf 8707601867903835865096) (lf 70925010313249) (lf 70925010313249)) (node (lf 1153061709118423230) (lf 140748495257636) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 2483134469) (lf 3457315) (lf 8560262136579375169606) (lf 2483134469)) (node (lf 1351717) (lf 963877534184423468) (lf 1351717) (lf 1351717)) (node (lf 1044953874296258696) (lf 139654889193596) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 57731273498665) (lf 108861046964236) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812111379) (lf 3539301) (lf 1812111379) (lf 1812111379)) (node (lf 102816082665643) (lf 1144016569262653498) (lf 102816082665643) (lf 102816082665643)) (node (lf 1777753) (lf 9298275991627431346204) (lf 1777753) (lf 1777753)) (node (lf 17248936173) (lf 8117333085738890510356) (lf 17248936173) (lf 17248936173))) (node (node (lf 101715094446217) (lf 15302418532) (lf 101715094446217) (lf 101715094446217)) (node (lf 101167217803412) (lf 1117015862219309152) (lf 101167217803412) (lf 101167217803412)) (node (lf 121510733455517) (lf 9298276011418640646208) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153058410180968632) (lf 118757993938976) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 34636696870927) (lf 1135014318951071772) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953575599) (lf 95668786282536) (lf 12953575599) (lf 12953575599)) (node (lf 123710025113761) (lf 127552476479496) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304359002337) (lf 140748897910826) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13355786375) (lf 3506485) (lf 8560289170271767347292) (lf 13355786375)) (node (lf 99517145063557) (lf 900815592314437678) (lf 99517145063557) (lf 99517145063557)) (node (lf 184724396580936) (lf 8412426952121298173980) (lf 184724396580936) (lf 184724396580936)) (node (lf 15638241449) (lf 9445732841830971326476) (lf 15638241449) (lf 15638241449))) (node (node (lf 117108257235091) (lf 3391859) (lf 117108257235091) (lf 117108257235091)) (node (lf 3020201997) (lf 1135012668542779456) (lf 3020201997) (lf 3020201997)) (node (lf 53332287234073) (lf 7379562412976084877352) (lf 53332287234073) (lf 53332287234073)) (node (lf 1007699) (lf 8560226080294565445652) (lf 1007699) (lf 1007699))) (node (node (lf 1270031589472165906) (lf 810731505138958360) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 104465954029718) (lf 1135033563021803622) (lf 104465954029718) (lf 104465954029718)) (node (lf 1576329145255452758) (lf 9150621013826612281444) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 16846119099) (lf 8117540257918819696672) (lf 16846119099) (lf 16846119099))) (node (node (lf 122608365592731) (lf 963877533244899358) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115624272032) (lf 117659287601196) (lf 106115624272032) (lf 106115624272032)) (node (lf 9445746396616225063072) (lf 8560289124092278980616) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 9482770506747171569856) (lf 1949806) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 110511187370119) (lf 3227975) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745435815) (lf 878304193998700596) (lf 11745435815) (lf 11745435815)) (node (lf 102762974726248130400632852) (lf 6862972507520915324956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846250155) (lf 118756785979406) (lf 16846250155) (lf 16846250155))) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (node (lf 7449468943) (lf 1135017066589290568) (lf 7449468943) (lf 7449468943)) (node (lf 136903762026697) (lf 9298167911833444024360) (lf 136903762026697) (lf 136903762026697)) (node (lf 8389566549) (lf 8560054946807259938842) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143888236565) (lf 1035935126880305176) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526441) (lf 117657945423896) (lf 12953526441) (lf 12953526441)) (node (lf 1843297) (lf 8191020976244990836744) (lf 1843297) (lf 1843297)) (node (lf 1153060609606975708) (lf 8707628904894762926116) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 53328528777241) (lf 810740301231980584) (lf 53328528777241) (lf 53328528777241)) (node (lf 118210990497927) (lf 136351925076026) (lf 118210990497927) (lf 118210990497927)) (node (lf 13134604257418382426148) (lf 84671790792716) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3326217) (lf 129755660517446) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204363) (lf 3162395) (lf 140752253354076) (lf 1204363)) (node (lf 8265006124671624773784) (lf 1144006673658003496) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 128107132035271) (lf 138552693194836) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407277777063) (lf 93467883945996) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 94568470126730) (lf 3277151) (lf 94568470126730) (lf 94568470126730)) (node (lf 128105521160357) (lf 864793392365174842) (lf 128105521160357) (lf 128105521160357)) (node (lf 12617996333166656798742) (lf 9150539909450900865052) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 1648386740300070958) (lf 8191075026037589147668) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 48930482233353) (lf 13087752250) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362444841) (lf 1026938375871692886) (lf 4362444841) (lf 4362444841)) (node (lf 14698569883) (lf 9372080991117006307372) (lf 14698569883) (lf 14698569883)) (node (lf 13872528070710125199416) (lf 8560289133987883630618) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 121506572181645) (lf 900827138327379996) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564735) (lf 95668115193886) (lf 1564735) (lf 1564735)) (node (lf 70925010214945) (lf 9445498652451324379144) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023841401) (lf 1392682) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11074084997) (lf 3162411) (lf 8560262142076933308496) (lf 11074084997)) (node (lf 55528357437477) (lf 1026927928967725100) (lf 55528357437477) (lf 55528357437477)) (node (lf 1925315) (lf 8265042148516679974936) (lf 1925315) (lf 1925315)) (node (lf 66527500738633) (lf 122055186694156) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403111059) (lf 3457383) (lf 10403111059) (lf 10403111059)) (node (lf 129205167055019) (lf 954868683447631936) (lf 129205167055019) (lf 129205167055019)) (node (lf 48934106603545) (lf 8264898036627138740254) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248936145) (lf 118757188632596) (lf 17248936145) (lf 17248936145))) (node (node (lf 119307817394313) (lf 16644595832) (lf 119307817394313) (lf 119307817394313)) (node (lf 134152566636692) (lf 1144037459983581280) (lf 134152566636692) (lf 134152566636692)) (node (lf 139103322218653) (lf 8486529204579442917448) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056315) (lf 108862389141536) (lf 2056315) (lf 2056315))) (node (node (lf 88521357615255) (lf 878294296917508126) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325087) (lf 109962437656616) (lf 12819325087) (lf 12819325087)) (node (lf 123709890961569) (lf 7674737322161552801800) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249067233) (lf 8560262121186212380714) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13355901063) (lf 3424567) (lf 13355901063) (lf 13355901063)) (node (lf 125906229436549) (lf 963877534318641198) (lf 125906229436549) (lf 125906229436549)) (node (lf 5839167571) (lf 7822176177757792567324) (lf 5839167571) (lf 5839167571)) (node (lf 16712016041) (lf 8559955861018387841038) (lf 16712016041) (lf 16712016041))) (node (node (lf 99516339658901) (lf 3424633) (lf 99516339658901) (lf 99516339658901)) (node (lf 130303739125925) (lf 954873081494143048) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311441764553) (lf 9371810772940340330536) (lf 119311441764553) (lf 119311441764553)) (node (lf 2007267) (lf 8560280123490093989908) (lf 2007267) (lf 2007267))) (node (node (lf 120407194837147) (lf 878307490654584856) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825639449) (lf 1144050654123114616) (lf 3825639449) (lf 3825639449)) (node (lf 123710025195679) (lf 76974940848136) (lf 123710025195679) (lf 123710025195679)) (node (lf 70926889492573) (lf 9445705831228323332128) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8191075032088930599054) (lf 1035914785042776094) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1153027620231119008) (lf 138550008840236) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15504023779) (lf 78074720927756) (lf 15504023779) (lf 15504023779)) (node (lf 3227907) (lf 120960775323736) (lf 3227907) (lf 3227907)))) (node (node (node (lf 756688309476966532) (lf 3178833) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15503515811) (lf 900827139937992756) (lf 15503515811) (lf 15503515811)) (node (lf 119311307530389) (lf 8412499009715336232988) (lf 119311307530389) (lf 119311307530389)) (node (lf 68726792429613) (lf 129751902421006) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10268893331) (lf 3506559) (lf 10268893331) (lf 10268893331)) (node (lf 96218744414351) (lf 963886877818667092) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709622395033) (lf 9371972902526925963304) (lf 123709622395033) (lf 123709622395033)) (node (lf 7852433461) (lf 122056126218266) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129237069845) (lf 1135014318682636312) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622825) (lf 139648178307096) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051105) (lf 8117261021547782684680) (lf 53332690051105) (lf 53332690051105)) (node (lf 2089087) (lf 120957285662756) (lf 2089087) (lf 2089087))) (node (node (lf 10625756950164884652056) (lf 878307491728326696) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 963880284776317062) (lf 116561118134336) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 130307497681061) (lf 7969687071156861091852) (lf 130307497681061) (lf 130307497681061)) (node (lf 3260685) (lf 120960238452816) (lf 3260685) (lf 3260685)))))))
set_option maxRecDepth 524288 in
private def p34020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12dc4ab8a79150613ac2738a7d150e019c3d787a903f62a5c54d81250e8e205c1ce87950fd629d4355885b07422944551c26d069118461bd834d069624341b48091011a44445518ac322321844136912114b92a8e1b4890d22222a8c88d80cd003e003c1ba838101e21cb41bd8021002e13ac04291151576019c6bc86431596445e2ef860d0c121a3c1305115801e005c1c084eb010a139c1b4890d22222a8c88d80cd0dfe007c1ba80f106b20d3c1a6834b011e023401184b722461b8c31588c303ce447c573911513b14446551801f001e0dd41c080f1069e0d2c047808d2222079c88b512386960244047839d09ce0da44868aa32236033437f8359069a023425b911f155a18441368a6122431aa418b511f83f6048488ec81b065a1f9c42b511b87020dec1a5895d12ea25a4273910f92da43e43d489810e8e1a9c3ca4aa3803e003c1ba838101e20dec1a58091011e09bc8878611154644661a58091011e2aa41ce87530e9a2cac3d18b26a22f005c00789751642277c06684eb010a2bbc88ac0671acd444600f800f06ea0e040788017222225d459080cd09d60214577911380ce35ca888c01f001e0dd41c080f106f60d2c048808f04de443c30891111547139c551895921f21d341ce4aa3819a2a8a888c34f0696110c048808f011a2aa41ce87530ada15d42d981dc95470e041a58091011e005c00784eb09ce02148868ae715461ea41ce875315f5443e1c0837b002e003c561895d09d603340428abb221b019c31e8d788c231bfc1c0872d06f60d641d0834910b61fac427832d0656033411b823b048225a44a8897109ce43e43498610a2170a0c354862ca2131c0439b4ef187761d1c55bcd6d0f2d29c6048808f137227ac5388a4d1aee2ada6f8c9291202007c007890501da37c406585b30422359c4844d7782a60ac477848c1a0be1fa44604111803e005c25381c9022135b6221808f011a008c0108017001e15bc624820d03b9359e047808d1ace35dc0dc8d6ca20f10bc09f8084862725b45978a8715ce0904189510581923a9a881c7470eed37c60658d5a9bd30a1c1ab4de79d12061c6f34d6f9ade37a40bd8df09adf06040bc8e9c9ab7023c0458d6d1ade05e46ad51018fce206a87fc56b03cd43f63a986e8a1f743ec11f823b151543ee51e8241144d20ee565823f14550da61b4883aa1f325b44be87af12b943de0338900a1eb0ea415890eb8e860e2a41dd0eb107543ce2178082907720ec8798091011a005c007807f122a35a41798d98a1e7005c007893d0cba13bc20090f2907702440468017127a243448a864d0cba24e4200892500ce2404277892d07d639cc1798fa686d343a434b86b50d521aac1b4890d107624f4480865d00ce249241dc939128a110c00b883b080224f427785010ada249449689310a9e0fac7f9483b8cba24f21b4c93d0c62194c32e90f5121a24d449c826f20be22e43f5883b21ee0da448050f78116024414a8237047e0ba448850f5802e100400784ef21e7020c4928939125a43c61f58daca1df22e447c8816a1db114c6dc50eb8c9a24f2874c091011a0c42873c8f9112143963a387948627019c6c7431186220d4418950e38cda4372870c5bf026a437e0cd8224a1bb024411682c2a1b708ac14350d988c2123286bc51702d91df63be86dd0ef143563a6839aa1a71184257460b8e161dea1f0c27f0bca18a20a7c60b0dbe18420a3c14f069e051a1eec3e106960f7266dccdf19b21e9466d50d18e1e18223e1c7c307761e5a867c37d0555433602190ae83330664865c08b0082026a461c4a507fd1f863f088c2813b022c1718043013943261bb82ab218f0d441ec50c58082067c04d50c386f61cf2200c3e3080141c61bf873c95a72d7c59b87a915a512461bb837d0445122e24586e1092133c636e86e5091131361be80ff20e10ab613d862c85530aa41a682ac98970dfc39d4c49820203fc2b784430055311e6248c47189612e46264cef81ce1232676c3810e7933ae1c0873a99d333a46788cf5097233b2674cce919de12f46754ce9898213346744c499882312425e8c42988313042668c40a183023405850bf8bbe18a285ec7030e6942ee500863b15dd42e6520863b13dd42de3fd88eb109142d604680af0162020c040810d07860df483850b38826425a858c08b07c601741ff802b08b6026c05880af020e056c1e1856304160782857c08b01392106474883e8fbb1f7442082b2a15b06bc855c04f014942a638486e8a14f114482748438fc2210a852c667088d428e4758840a143012c053509f809e427617b80a6a137029c83ad0751081426628e8446a12f0134036509585ea0aca849c7010e714246010801305c20272847c37d054d42361bc83dea11723c446b487591d221d2844c349109e23e442d5087822e07fa842c04f014d420e150808281bb0f1c3a380dca1031fe483fc8e9100941f60958356a0f71fb483cc8e9103d41de410907591d6201a839c5270dee1d8a454c8ab11511ede22f849a81bb15943db879681a7034c06e802aa0e309ec1ab506f87821d4c1cc424b8496096c015506d86f2084c0a446b18d6241ae141862ea0d309ec3144c45896e133426c84c11889419e2769062a0cb12b425a81050a1d35261ad8243065531166228d4920c70414257506180be101282fc5db0c2d) (ReplayFast.packedGroup 6 0x3acc0908123079a0a2a4f3c72d06ba12dc3d78de9169609044f390f90a062bdc52ec6431f21279e07d80cd03f60cbc87b812091ab23c440c472d8886150c55f8ac715962b5c12083898a4e3e321c3c90d06ba0ca4189849306d2110c047808d003e003c25b834b069e0dec396838113ce13f427b80f114ba0e2455f8ac712ba1bfc06680fb11aa2a7c5518adb070e1d1c3cb854d0ade1edc0ee889103d21fac40b8120870f2afc37f8ac708860244047854315ae149c76f8e911d6e0e1c1454aa38926110c3bf854f075a15b41458ee091ab0244047839d0e9a1d4c56b87a115b50e262498023003e110c236800f065203c41a7834b154603ec6b88b0308be1bfc06683890dc62354556874d21fa2cec3d18b3e91ab1bfc1ae808f011a0e84145832d1cbe3a5442787eb11221edc2a681b903ce27621c4c35d0122023c1ce86e9155a17641d0828b065a3ae474a884f07121fac46a86da9ae303ec1ae84930f5236547588d7116293ac607d8eb0a21f22443db4d958f5236548878de90e8e2c52887c35d1d613656011801f088611b422280210dd217a43d78aff12812a8e011801f088611b4222802121f225b4887911094bb0c4c2498023003e110c4f384f708da13f41c0872d06f624341ae8369088a008400b84b7154610146ca8a5d21f225b4888c7a913021d1c37485e915ff1a343ba4a5d86960d74048808f01f644445818a5d15fe37a43d48125162a205c3a387eb073a216c55283a10691444607d86ff019a44740914d95957e2b1c4ae845f0dfe033407d8123102e20643f587e31122222c3db857d08ed2a8e4f384f709fa0e04396837b069e0d341a5890d06ba0ca418983690042003c25b8d6b04ce2a8c2128d95157e257456586ff019a03ec1208123065e43de88988189b2b007c007832901e20d742498443011e023488780fb224e15b40f38d950f522c54758c6ff019a447a6cac443092615b45818b2f167e276406682410aaa3ac26b5c021001e445a551c493003e003c19480f1069e0d2c01082671546443c6b58d718d4e0d341a587950dc618a26b5c443011e02342b681e71ae21ea45818d6b13b135c658a89eb1ad703346b34aa3803e003c19480f1157e257456580cd048235c24f3c38106f60d341a583290626124c48683690046008400b800f096e02141ff89e709e643dc07d912300ce44945518acf1b02099c8888aca9547019c00b802307fe0d3c1a6834b0886023c0468aa30ada079c6b58d8116661ea45ac4d818bbe18aa6b5c3290042003c1338d6b0c862d3c3d48b2e9ad7023c0468d6b1b02375c6ca81b904822772888c24122212a8e1a6834b06ba02440479127166607ec3d7812516aa205c3a387eb073a1e5442d8aaf0d560e845518a66a24f1a9c31651258c7a0fac6e2512395762b9c3d787a915ee2bec3a387950d560c7452b50f78926005c01183ff12ba43e44b689610f5226043a387950d4e25d431e83eb21ee37124f3c3130926005c0078381010a0dec486832906d2007c078850713ce2402890c86d222723c44285089869e0d2c047808d03ba16cc0f349e78046124c00b83ff06960d7425b80fb13ce2b7c55f806714ba2bfc09288170fd6216c1a483a707420e9458a8aa513a215946bac7530f2d2bfe1a7834b011e02340f481ef03ba274252ec26f04da2c2c8858a5893cf0334889892485170d74148828b21120cba308c7eb10b60d22189c90d06d2007c00b800f06261cdc1c083750c2213cc27384fd01e22bfc541896915c6021488d461186d20c4c39b837b0696243430884eb14b918461b483130e6e18441c0837b0696243400b800f010a279c2708a5c93cf1cdc1ba8381003e003c07889e7150e2c0c4b6911b15cd279e39b83810a0e0dd41bd834f0696023c04689e71aea29e44ab87a901f22a6c87f89c69aeb003c00f873706ea0e04078837b1aea2afc4ae8abb223703348894d75801e007c39b8375070203c41a7834b011e02343d4911b01f235d44e890ff1629446e3d48381069626043a387950d56446618e8952a21b23e445c4d7581f203346ba911315f535d63a387950f2e15ac4e7910d0d4e277a4f3c01f001e03c4221808f011a43e42a180f9163237a40668d7515ae279c3d481e70ad62d8a6bac7af0a4e35d455d4de996221ebc55f4b19952e1ebc53c4313921a0da42218017001e1c0c38087050e0e0c4c5408a8315162a5c27584e709de021453e8a870a86255c03386430a4e3742189c0210e0e003c38182670e0a1c0448683690886007c00b8b1909d6139c27780850a8603c41898de9222b25945838adf0482019c888c6431b2937a66f4824112e22d2c57580cd0a4e35d60338d749bd337a44b8897d12c2149c3218f9c9bd303347578d710a4e019c57b4b2793021e844be44a78042005c3ca87970d561a9c2538de896330084383800f0e06099c38287010dba24341b4844315fe2c74593824122222c642a187af0f42149c5618b2b1f3a0eec31b87950d4e2c82888c703163a09043828aff00421c1c0078267003e005c28084fd01e225a40428ae3019a019c6b84611921a0d2c1bd861109c213cc52ecac316321ebc3d48b2716561d1c3ca86ab063a2972308c90d22220dec1a5861115fe2afc2738b030f5e1ea45888b150e8e1e54355831d14b144461ba838106f60d641a58091011e)) (q (ReplayFast.packedGroup 6 0x994508870d131227dc1218ac693b324c43d587a513b22d2c1dd8d6d12812b1e047808b158d35b61658021001e1df43a3868d0eee1e54132870d0d4e1ad487d8f830c7619045a14b4b8596023c0458021001e26e45b1877d0d1a09945a7823f158f3dfc77681811c2927664a2808b011e06a44a088c1803e003c3a387770e161c34078472d8e121dda1b4c9d91aee29820fbc1110e2e110c00f800f03ee15142a185090e5a066c078870d11820da41b783db077625f649887a512890da61658021001e2a5c4be87b113fa257456d874706d21dd44e5868d03e2099441d8f2092fb2a5c1658021001e28344b68ac7167e1d1c1b4877513b21a340f78265165e08fc79048c18886150c38683dd152e25f451c88c1167d1cb6088871703ee142422185430a8a023c045872d034235b4488809101160bac3b88b55169535b654b897d167e0da4111497d8122022c010800f0f622b5c515870d0e121dc413382ec8e5b04440fb84b70e5a1e9449849578e1a2d52396c4430a861cb44984951a2022392396c2cb0042003c3d8872d0dba1d1c50f898115b62d54130897c8e5b0b2c010800f12a21dc44ab868d04ca0cfc3964957859600840078b5504c2255c6b689f7140a1a346b84d6d96aa25f64be8ea71252033448c4957929a255c593868d0c8225c24a8c7750e1a1c246b6894d12ae25444b84d6d8596008400782611ada27dc5028d71942203341218ea69adb24d448c89518c822c9a396c2cb0042003c1308abf13fa257453c883b0e5907de08884b7090a120c4a881f6952f1e943d38ac694931aac18849518042003c4a882cb14922d541308d6d0f561e9454b8a1b13ee287c2a0874713121dd46b7868d0486284254bc2cb0042003c130809101162a5c4be8f73059e385240cc091011e20624bec2cb047625f487d4d6f811e022c7538eed02fa38526b6c2cb0042003c1308a0d12da2a1c11d8ea7152e03242a089a894932c0c2a0821f14920b2c010800f0f4a1ec456d89fd0e8e0f1c3ba87950d1a1ad4132883b159619047c14a49941a0c7c56349519262110c3d587a515ae2d5452481750a8e00840078a4d0e8e1dd45a589ef12a2289c13080c90d1a43ec7534b4b8122022c010800f05ca1a4c1334a4d8122022c5a58a4c96ab0dbc19d4ad796aa2b5a524c091011629242a0898b16971a441754a498122022c010800f14920b94175868f04cd07de221808f011606842a381f7169635b41ee8b549adb023c04581a1150e25b44d480c91ad73a5c6f681791d192d2e047809121aa022c0d0808d06760d2c1a7836f03ba2d2c5aac7a50f622b6c51588c18e8e1a443ba41f7811e0244221808b0342151c86a808d0042003c16581f7067e0cec132834b069e0dbc0ee8b550f4a1ec44608ada96ab023c5a5c96d13522ab456389d903ea2cce0a98ee483ef0b2c047808b03420084007826103ee2834543896d135208ec88241f7811e022c0d087b107ba29e44ae899903ee032474b4af785623b8a54bca9715ee2c9a54bca870f562a5a593c36b0de608ec58cc72306562c4688988dc96072b5c59d87ad158d2b5e3d587b115ad2bde318863b0c822bdc3d58b2f1ad62cca57bcb4b1ad62d5254fc01f001e121407941e3877207720efc1df06a6078a52eca5d031205fc6fa4a8b811e022c54f8a8a95cf1c2434686090dc61dca1b4c3c706d12ade386877695471fa44384a8b811e022c5454a9f9ade379a545cd6f1d212976047808b1c1a3a740be8eea93cf16ec2a148978bbe182240cc3b507290da6047808d021a43fa189c36f0e26008400783128223044449e431386720cec242877d0d1a1a441324111921a0da40118017001e0c4c24981110652206427b84fb0e0a13cc1ff8a7d12ae021439b8a8700ce0d341bd912514f22a3c3d4862d0d4e2a6a40cc36906520444189890d10322a1c44b87030e6e0dec53c8b190f5225f654d88c18d1a22fe3a38774912f0ca45438a810926008c00f844308da111401084b715162304281895701f6225c39b834b06f629e458c87a915361d1c37487950d4e17a244bc6dd0e022c6454b87a115360eec3ca87970d2e1a9c2a68a8f0f6e09bc31b905f112e234c45f48c186522a2c5438a810886141c53e83810c861cdc3808a970a86149c80c48198652124c0118017001e140427e808507fe255c53e8067224a2a3c1e6838715150f363818d81069a1cda1c3c6431b6d0ca638383750e6d044648683690042007c00b800f06520e1c39b87030e0a099c088850109fa03c40429115079a25c488d8aea879b090452e872d12c104460108329001e0da41c387370e06099c38287010dd61b74486835d06260f3440c811116222c1c3d08241162a0eec3ca86970d4e2c2c195826f0c6e230442c411186d2243418983870e6e1bac38187010e0a0084194800f04ce20641e686dd0926005c4be8b4b0f422d3c1dd87950f2e1a9c3558d6d050e0d5c08883de92fb110c2a18493096e090452e897d0a062bdc3d08afb07762ada4bec24106ba0ca400f800f01e2279c4be8b270a4e0eec3ca8f9d0c6e1a9c4ba49e781f603341978eaf109e15f43f5910e9033003c194801f16062cbc1208a5d15ce140c078896d0e5b033475443cd801e0d74194801f096e1cb44f38b03165e090419588510fc6206452e8ae70a0603c487c80fb019a) (ReplayFast.packedGroup 6 0xf7410b807f1be10bf60f582fc8c931f0c0fb882d0c92216c4a5c53f10c5216e00f8017001e03b44d089571502032403f8d5a8c9320b41c381110f8606ec0fb853b10c60db442d89b90c920c4c50d8a9a90b714ec42d8863811e022c0d3485b862613c440d87e711ca0db425b885b1326267437986450e45216e26e84f10a76206c3f388e5102e1fac448836d011e023400f800f096e0c4c0758a1b150629f407d86450e461b5442d849b0a9a077a1c3c7c303ee023c045801f001e281429d8313034e0e1a416c90d03ee1f0c0dd8111002e003c03f8211042e16cc2df881b0fce239440b87eb11220db400f84b7105a218c3918645125213c41898a7d139e267407580c91acd218e1088217003e003c36a86eb0de6216c0768b551501216e25b84dd062623044e38a830aaa126a416cb15105a0c4c3798a9a905b12dc40d87e711ca1c8c31886410fcb2b9c5a747c3924206ec08887798f4e2512324c0c5096e13c426e8afb1656191403380fb0246205c40d87eb0fce224447287230daa1bbc24e8b4f07d62b9c3248b588bb3023c045801f001e069c07642f98116023c0d187a7130226e40fa82f8837707dc08881bb0bb10e7606582fc870f26244fb80eb14350be652e8a8a83df2a046b6899283771d1c010801f001e12dc0dd85bf0b661e5c3c9839f07820f1c1e286970d4e07bc1ce82f9070e1c3438489bd13a2271c07889dd04ce03341208ea6873b25344a9896512ea0dac13686f10c761c8c46d87eb1172417c4b8868d0ef90e1e2df81ef0d2e07a400f800f096e0db407c82f90e1a1c24078838713e6281450a8a1113ee033413985db0c6604848778616870f0084386800f0e12099c375836d14a21de4384870d0dd6023c045869121f606a41ce80c913b10be60f784450886008c010801f002e003c3b9868d0d6a17a4374846d09ca0214492890d126a019c1c341ef8046005c007870b09e213743b9808507fe1ad4492892d121a240449c8067224906ee3a387c303761bac37786f10de61ddc56387470122023c00f800f0b4e14fc29d879701da2c1c55f896513a22684540834b07820f140f7833d154a296412e815315ee28c20ddc7c3158e1d1c00f800f096e06ec2d3853f0a761e5c3c980ed073e0f041e286a705f21f9488c895c8fcb1f944e5831d13851f963f281ef03d626623f2c2fd0fca265c0658aa48fcb03e40478b33073b0dac4c789af04da365217ec08f011a396474f81b91d110be600f800f01da023c4a689fd13f626f44c48a0503de054c0658e8883771f0c56387470e2e024425b81bb073e0f1442f87930a9a16bc2b087e5129a27f44f989bd06da23040f782f90fd6236c1ce872285f320b442d81bd06920be417e8f2e8fcb1d1c38b81bb10be1e4c2b085af078a0e7c56384b706d60e7439188db0fd6216c3f2894b12a625a413680fd06911f963a387930ac22b1c46087e490bf0d4c3a380170f221a9c2e984590d7210043b986e10e1612d428547e586d60f141cf8747096e1e4c2d7839d0e46236c3f5885b069209b448a439d8c621b3a0ddc7c3158e1d1c25b839d0f2a1e5c34b86a70d5615342b0895906da2304431808f011627f44fd89f3137a28541d081ef04e60d2442d885f0fd61f9440b882f024206ec0628153034624123e1cac70e8e1f0c2d38d71121a1f0c2b084b714920eec1ce854d0f2a1a9c4ac88c106da1a5c431c4b714ea299c5578b2104da0ea41a4885b10c61fac3f388db11321c8c3db8645161613c485d4a758c7609bc39188db0fd6216c44888b90692185c36c849b15520eac4ea4a5194a22a3c53a826d0752365631d83490e46216c6bbc8f911b535c6375877692b325344a5895312ea25644b4836b04da0ea431d80fd0692216c43187eb0fce236c44c87230daa126a2ecc5d902222d2e4a087ad124120f6469883c8bb317644888b4b149224525a5c11112022d2c0fb4d6d81962a2a5a5c3bb073a0db425b890d1282247413686ed0e860ac41d4838b10ca219c3f587e311b6217439183490c8a03ec49284e512592b1e047808d0aca077a1cec091011e1d4c1ce4a1b81922a2a2ecc3bb0bb227be1b783d8918303ec07c89d48bb3024404582eb0122022c010800f0d1e099c17241f7926217640fb81110f561e944f788c1149a2b1a4f7ca1b13de289e348877c918304443d589410e8e07dc088871711822d8c28448c191820eec3a387950d4e17640fb81111696289c5b1c70b0eed2d2e1dd836f094d289e047808b0042007c00780f10efa06a4348868d0d6a28c44c590b904c2289c87d80cf1d652b6e067852902a63a42460c1110f621e942ec81f7160628ac56d86910e8e1de22ecc11111822a5c2ec8b3f95b61ec459f45d98222230458181f7096e1d1c2ec8a0d169618c43208ae7165d2d2e5938ab7150d237e437883b91c2237a2ecc11116061d1c16584b70f6227f42ec8a79164e18c431d8641159e2b2c35385df0c520d443ca45d986d61d1c22184b70e1a1dcc33d868d10762b2c32086ef0e4623743f188b10be217642ed86e9159e1a9c3ca8793078e12842b748c183ee23040884b3b958e2cfc3cf8b3a958f1eac3d28b62949302440468a48943f26a43d289b893b3023c0458eaf1d1606046f548c18596023c0458021001e24c43d587a513b2286c50f877d0e8e230434687770352))) (q (q (ReplayFast.packedGroup 6 0x12dc38584f50a7613c426e846f03d217244cb845c893b18e431f8b4288bb24f4492892d120224d41b680fb0c7e1bbc39188db11ca1fac3f388911036049409080c5091e117424e83eb081a24e4328900288df049c29d870b0222271c2e9846f118224f44a287a713a30f7449049c7824e14ec38591030222049c26e88c1088615d484489c68ef324843bc893c938f24f44a287a710b624824dec27b0c55265e34686570da1264e00f800f026a03b24c0c2ed120925f62aa8ff28bf717ec374497581fa117c24e497196220cb24b2c08f0116169c2d985d912c925a61bf910892cb0bb40d189b292bb08540d3465b8cb61cda4acc42b08b52546374868d0bd1253621582aa928311f4374436986c22c6218bc017001e04fc04041ef878a1aac13b8316824f044409381ef0517197c19441ef822207bc093811106e21c3419c82530676023c04890d508860a2c1ee83d9026a0d4c1dc83b70ae20da4074819b12822166372877686d3110c2b88091011e29c44a68859143e1e941b4494d95621e945564859811e2cdc4f188591365250628785090cc212d421290c8824f044409388c186fe1c044a047e98e122bfa093c127022207be431893d0fd224c2093c1ef02220084007828b06ee0f741ec8351024e084c287866121920a9c21586d10d1a1a4413441278516023c04890d50886007c007854501e62304093877c85170a2c56941ef8222023c0458021002e003c38581ef0a821ddc3be81a9034e1d1c0708951129a0a2c1bb868d0d2209a41ec8351054e0a94330808092a3252c088494d888600840078b3715262d7c569820913c615c434686910aa62d1c522826904863e020f7c70b022207bc49e894b86fe250632f873691830ddc221808f166e2ac44d98b5f07b20ee44f1857110b3154c0a98efe83df1c2c00f800f03de2164075813507b9216638588590eee1df43a3812690b3044438581ef06ee023c04890d5011621643a38769143e230455683d905d60ee41db836986d228e2460c3770122022c3d283d905d60ee41db8a7090b31c2c0f787751182049e50f8127150e1e9454d41278042003c42c87a50d1a1a445268269024e2d3a42cc021001e2162460c11110c70ddc25341ef85161d1c3bb8a9f03de2a1c3d88a7883df0a2c3a387750042003c0f789a910b31a343488269165e049c51c41ef8042003c3d88ad713320b2c3468acb04d2049e1218d6e8223044409387e903dd049e09383dc90a31bc43db8723105b35dc4484127824e07be0f78930824f044409387e98f622482145ca97167d049e093820d042605043f481ef0222110c4168a1f1de20eec3a384e3051615143bb482d824e1fa40f78111105a3bc44be482d9032049c10682130fd204d44ab81ef0886138c2a2877d105a023c5068a0513ee26f456d89fa905b0084007868d0d22099c87d8d6e8fd307bc0888b3b024e2c0c1bc84a787760f62176c1bb15150a2e22186dd0f2e129c2b741ef824e04440f782150516022c04781a08517023c10a808d0fd2077c27484ff09ea12dc06280df02720a2c37886f315010a2e145808f05da28145008a09137a117c07e882d0fc6224c46e87b7093a1c8c2098d7d03623612416c08f0116222c23b8525034d0bb61458919105a023c04581a70a4a0bb4197885110ae1f8c3f388dd111e1c8c23b864508be2b8a176c091011608dc11d824110b2117c23b888b0fc623743918645145e0bb457548598122022c51a82ed163920b6048808b15be191439188dd0fc621441978237047609045188b0705db1a3c17647e9842a023c04585a7034d1f0e3f4885885170dac1b089f683df07bc09384e909fe13d414581108c931d1c3c9446f8e8e1e4c35c8772851712dc496828b12190e1e0f6892085172494494836b08be1bc4322828a862705e4749428b8e4623743f1888b08f107de478888a83df049c48281ef0376169c04781f70516060c773428b811e02340ef808b1bea380c6ed81b3121107de045817702fa381a0f7c02309fe13a400b83ff011616fc2e4813f03de07dc14582fd82fa38f2145c08f1e0d07de047808b02fe06246fd8dfd081a24920f7c08f011607bc6b1817f1ab907be0c4817d1afd06ee062808f01162974047808b1059049e0dd81271289078e4a88122824f0444093879f1281049e48081f70f8607ac0dd8111096e0db409381e312ae07bc0f4821112321bcc4868905128a242406483b301f20a2c09089510e4507be3e181e312ae07dc0f5808f011a24140f785a703be246406482fd121107be0fb87c303d624140f189570626286c0f743138f86078c4ab812703ee07ac23784f1070e019c53e8a1b1339078e0fb87c303d6007c00781e301d507ae29f821710c5078e3e181f7003e003c0f5821703c507ae3e181f7003e003c4a581e3862603b2093c11106da1f0c0fb801f001e12dc32481271296078c06280eb01da048c1b784dd07b60ee446041e383ee1f0c25b811106da1924093894b011e02344ab81eb024603dc07c894d03c626124a6c08f011a005c0078a8b1ab6169c04281df09ca23020f5c1f70f8612dc088836d0c92049c4a581eb2112216e1dc83da905b060c0bb81851c0107ae1b684b7120a03244e380f903d60492093c1e9042e08440938125018a03e44ab89850192271a324c7c303ee005c007864908de) (ReplayFast.packedGroup 6 0x2b7e0b68019015d2b6e3a8879695af341467b87a51a112b4e85b8322959f0c0c1ab4acb80a22b1e01e807e947b023451e4ac386f22a3c0a24abf877e0e6255dc9f1145a0c745124ab18dc619c431586b2955f302460187a518092ab623084df096128f605780b3003a28f23f5c56d07861faa0fec83303f92aa633b86e8953f088410e837907b12a6e2d384850a89235e46b86da952f006c1324a9382022602409c45917f91fc6475881280e723643f8807180e600040384a8f86a60f5a545c56d021a12c240ac8d910292a1e41d88a6912b238444a4a83811a15bc057846109be01642584a81845a099a53ec3e70cea111a53cc6770cea1ba253ac1fd103f207c474883094e3014486048c58a222312533c0510076020a41ac86b10692936338866f0dd1235620c8a4c911723544454a5d83361512528c5c308b52936149806c949308cc1644a458f2215c2520c6df0dc61dea51ec6a5088d0286045804305ba028251cc74d072d28d61f386e8946319cc2234a2f845a0982511c37907ad287e19980f0943704c40404a15880e116a508c2dd21992836021822d05ba0982401c86b100520ce4668832907f20fc4748846917b22f447088fc941302344f1800d015d28162888570940314443c585ab0ae127f6385877493e7022c4f949fb811e02ec86b49f7811a27ce02880ae93d719cc16449e3811a277e0ce809a93bb00bc0364825919a20924ecc22d05dd2756703859b1c752746805859b1e89272e2f68f8a938f08b413249b987a60f541ab484d8d561f5a2ccc8a1109916362cc89b90b02163482c49b98b32411c2bc904a8b33160c2cc858f2085269600f80110141266615181370109265e33684469303020c040837d029125d60e381cb06ad2596220856e8abb1d443df855d0f252576351844692a304242574945878235d249cc74d0ee924b61bf82aa924b037c490c37306752466052891580d6201640288e90fd923e61a7834b03cd23de5a5893c918b16b42a348b9877e0e521c3c4fd070d224646c87f090e30dec32e873c9037110c2b8881b0ad921966bb88f690bf23ac4624853a2420cb2428c3812125206e047808d07721fae08681dc8fcf0ee41eb47e5804600840078017020a312230bc153071917661a7834b03b9174e47c88f6893b0dfc39b44998372055a22ec35307bd0e7610b83dc870f198c8384317821a0be623084b085db0d540ee42ad90ee236440441eb90e221cc47a41bb827202020d1c8e110a5049e47c8864822306ec492845d0046007c221812709ca11b40888661034617242d985bf0042003c36786d10d1a1a440f587470d4e1e5c24c834b06a209a415341eb8346049c088845d0376185c2e48021001e07ac1bb899312ae249433086d10d1a1a4413490c7054d068e0dd81270346116449241a38376117408888c1024e0f7415682ed034613fc49242ed811e02340ef85d30a7e0c6a0d1c08f0116169c17685d9035a068c18d42ad822206ec22e88c1024e008c00b84b7062e15342d382ed05f22aec5798adf118612743d3836715d62bec2b082ad15c62bbc07e863310a10be62d3808f011613fc2ec81a313010bb62d3808f01160be427f85d903460bb217ccabb15e6273c3d380dd15f50bb62d385d912ca0bb44cc898501ba0be218bc08d011e077c48481270ba614fc0dd845d003e003c4828929124a13fc076839d120106ee093808f011a06ec2df85a70a7e077c1ee831b062e242218dc905070e242218bc31b1e8d06ee08888c1127a049c0dd836d06ce0c5c4e8449d8cae2b9a18bc921043224020ddc40708ba049c088801f002e003c25b81bb09d2127418b81eb01da255c1ee81e90422020449489191212241437880c901f2048440d87e711ca1c8c31890c8862f049c0dd84e908ba0444460808f01160c5c2ec82ed0346266417c87470ac21e5c42f8648862f049c0dd8111062e185a3f1c6511379185e4608778862f16cc20380170e8e1e5c324834b06a20d4c3538401096a1b843b986b5062e0aaa24ec127037613a44804499888a008c010870d12a21dca237c091011e43520ddc40708ba0444460850b024e023c045895d03750c6e047808d1cca07be0dc8ee68377044422e88c1080e142c09381bb04320f720ddc407002e008c1ff845d022223042858127096e06ec5618999157e1bc40f7849d159e1c8c1f588e50fce226422f808f011a25d424c89cb0a9a083c0ef41ef811e022c328827b1b02185c56541bb880e005c01183ff08ba0444460850b024e12dc3d387e511b623743f587e31172222c23781ef162a2cac4dc89eb0de2117c10781bb08f107be203801700460ffc00f844308da0244046874703de037415689c3130a275424e831b13be1dcc1f582730e1218642ed89dc88df2244203801700460ffc25b846f134226944dc8975055a0fac4d747e58fca1d1c156849d0e461bac37786f10ee61a34583449d8c622b9c24e47e5962a1bc439186310c7e1f92237c08f011612dc448846f162a2cac4ba83eb16b219445738b4f0c2f18fc80c8f0b03023902237c891080e005c01183ff096e0ab4494892d12720fac4ba431b8e8e003c01184450042007c34686910bd2127418d86490b660bb4374870d01e50c6e34b831b148228f451185db04e6185a18dc31b12290ab632886a70559117608888c1024e)) (q (ReplayFast.packedGroup 6 0x1134714517b8dce19e28bcc227001545de4078888a2eb11247ed4d6d816e35b28b9c089111145c6288856ca2df1dbc2a1516d8062224485c516b864202a48b4d07f108d18863108356a2cf19cc84c516582ea432a894d129088d457e388915e9ab710446ad41d983b202ba8b1c51b0cee111a54dc511033e2a6a8b0c80f21f5457e12e8338a2bb27cc1e18a70a2b7076c4f9515985ee02a2159c2d10565235e02b840111ae0ffa8abc05707c61094461515586c21c7a8a9c5470a8a1c2c3a486e8a2a30f8c21188c2a23f02dc88f514f8ea60f043ca514d877e05c284dc2fb213621b28a5c197013545260ea89f2a28f226c3b0514580c218a41fe5111836615fc8885143835e02a48a0c69b227f2284406513d8062012c85c87ed20fe43fa44ec82111392a4e5498080a27706bc4ec5139a20a02a2411c861104535b602781af001635b289bc5a70a850a8e08684b285370a6c1515135828604bc1ab513389023e02898c22d05be0992567c2ff159d44be0ec81db06ad44b623484b0a257065405d81709ab71b6c02684951ab544a60b88755072d449e2888542a24b094401551238696078288fc1b102ad287e2de8542827704ec50f511d80b2016c1ab4b1983a62c6224dc45f093611dc0fb8892a2370f043a98396a233207c0ff4d71835e35c40ab51178036099a87cc47121f13c8617d8f2120ea02a288ac3e32149444687d910f83fe4416419880a91e30654478510380c20d5a87fc1af014943ee0d980a4a1f3046406850ef817600f4242813901d9438e250846ca1af1dc42438548a193199c84cc08f2131431611985e8a1770a4485950b9822e01aa85bc277061d42d616182c704ee422e1de8314a1130bcc05350818076026a83ec2e30086026240ac8151045418638383750e710fb624a83eca0b30ddc153504b837202a2823c0eb0e2603b2821c74d157d3e760e689f69f0717142a343ed8c2a0fb27c0c66b0cd21ba27b9c0eb01da1c4c19c4f39816e05f424c4f2f84c20994303833a9e430b4c4364eff8b320c82778c49507dd21b6113886c9ddb2c54374866b088d3bae31f8c669dcb1a543b786ce9dc714841c981709d7333bc75bc80500d13ace012826496572cac19d40f5855a4212077c0f5002203ba758c5150a2e0e62749c6070bfe3a4a753c51f0dd12bde3b88769162a2bdc3744e93962a151c2a2876912811fde3fb887c9d2306e4052489d913a1562002c2f31cb2201c3fd90a3000a025a746c3711d131c4c19d4e5fa102025a300c3c10ea61e6a2fdc6010bf5396617990849c1b02bc02c8356827b04f483e4dfd845a0b1a6fdc3bd073137d62ac889f10f137c6074833a9bdb21d43f64deb88ca030a6f4c0570101001600282b28f171e2c2b64b0b8b962c2a6f3c0b702fe055a6edc757157d36561ab8d77820e042c0154d75a0fe02926b8c825101602926b7c0b702ad35b640380a49acf089c1594d638c3a0ff26aec4a507f9356e3f6887507dd352600680ae9a0b2c8403f4cef80964272624c18d158d310637284b090db0bec159486790ce21b25afc22b00552cce0228b3296b318541f84b4f8d362d2e450887a958f02ec0b64a7d82622b1a4ecc04b014904a6094813306ad26660f5876291e302ec076461f8c3e0a1a477c67313d6276416248eb85420212474c1b90932001c05248e1801202aa46cc05d015d233e048805707c6233a46bc05121690da6379836891a702444cb48c7807a2662459c71319dd22ae26c8c4090e7024453e486990e621a2415c87310552076439881c90d72384459484590d62112413c86b104d203e435880e801723ac005483991d620e244cc8ab1131223e455888e905322ac414422991a608a245ac8d3116922c647888d6913723c4477487791e222c2433c8f110cd1f7e46c87de90c3236443b47d991d21f6241bc8e9118d1f6e474889a869321841a44229906e08a2005c7db00151f7e3ef800a8fb31f640054b47811e02340ef4951831e026a438c7d310e1196e23489508c970dfc32d43cd8c960f32431c7c110c52d0e04790d682df023c0b7416b811e05aa0b8c08f02e105ce0478172858f024416342c181220b02202c3e308090ff61f183fc816b023405a4b3f87c64182162c09105890b2604882c885870244161416d811e05b2236c3e508d9027e045809e8133022c04c4b3b8dfa3522201c3e308050ffe1f183fe8bd30f9c2f440b3811a02ca057c08d015d026e045809a9493024452448c18f8a2302088c79d02212cde16f90e2919b022c86248cb8d3a156c465889f919a227a599c35702660ccc0754b158a2a2c52467c03f045a00aa450c8a1119d2cbe3c0869c965701141324b2180a601541ab49eb812227aa4efc08b13bd2bce018811d00d52176045819d0076026a3fbc06b011321ac3fb4087810e003404446db809a2bca14fc3490db6422c42e426b853e0d5a131c26b0026098a058c08d00b60c240584b1d8e121dea231c4630a452c660e88356962b144c37442a385460d5a585c72f0a1d20864758820960f0ddc1eb4a498cea292256fc08d0a3a075456f4b03960638146fb817b1c5d2c0e5818179030e3bf2581cf3903023b9257fc29300e11fee47587fa95f709541544af787ca111a579c11f082201aa577cfcf0ebe3f62575cac915ba1e9456a4ae78a221512571c3770449) (q (ReplayFast.packedGroup 6 0x3d62952c08b1c594a860d08215254206a2951c08b254638b278bc44d1e2d4a8e2268fca800b0b3c00252a181be110c1b9833b1a821c4c2a14e8988860dcc744854492630f8c1f292228f7b24cc498802a894f0dec3de84a6a53f166c22b4a93980621c4615410b87860204041810b152604dc13b8356a53b0f745f141bb807a06ea94dc2830629073e3c681cf0ae14a6684f804f055a2d6294bc42b23594a562159250a527203c45152918372126483b80aaa51f33b403f5169815245a4191528d885e40a2945c19701314a26040866100fd4a1e1139094a50b138486c52818a224a02941d06f0ae549ee08e927aa453165c1e79228a50316a42b8527f8326432a93ec11f24f7106c038527999de0bdc93952778086277a93ac2f3211249ce8b48320a4e310fc359526f8086026a8f2c3e323c9421e0c2908687e3185417a83f0a00b401480d526d8b6e116a6b7c1771add28260e68a08866f0dcc19b47dd844e0c843ee88488ab701742ad525ba4b6029a8b8c4a522e149ae02b8082a4d3013c5ac5267808242ba932c47117cd498e32a814ea4c31254611525f8272021a92ec707124940162249004952f003454b525b901a228434e50bb80360f842004b4f806642ea1f8cb4f07e1234634d8845908a234292cc42124af015c200525588b230aa929c6e10dca1dd2928c5c908b5493e2038a50a49b00ec85750b3809a104c8598ded16b1492e0cb9080a493112480d5139835e44e410041bf817e06fc0b6524786e20cda922c29704560982465c6070bfe1ba23edc0af218206b417888ca8ab7221c43f88a10fb6156c2ab81ad092602d420282f10c261a7a8f3c361065d18662ed86189bfb0b7c6fe5161a3b2013c8b0887ca35b16bc22d4875885600ec8d691d6814b21d483f804f07de029424991e6a48716ec920c41d08b50fc602683f0a47f16a422d523d879e167410242c1845a0b0291dc0af0446016402d89b8930302041ff8105130148e60898224a46f030423652358b36105c08f9227a44e115a36ac1cd11b111ee28888d288eb11ec36a84749a7f0d7c69f523381fa1eda918c3610e41440e02f9102a31f065c8c74a8185d62a04177449b8aaa126a917c45f08ed48b68b98456a4570f8c2235229822e081214fc26f0bb60a7a913d17300e1489602e83fea44704142584ef1809a3bc2910c87711b9445e0069116a43f0ae4223521d96220cba90dcb95099a2e4290cc02504cd485e88b807ea42b1984154521389260fba5c3cb67170e03345c75211816e1262907c1b913b148360ce809ea417134c3788720a41314ec38587729fd3140442840e58aca0f1c3cc40d781ca035c015443980fa198421c4f85896e12bc4554d75809635d403642d59f460b547f44e339f0a38ca903c41708223fb2902cfef081a3ff248ac4111fe903fe08180ff00550c160258915014d0c06180830506ad41e630482df0c193e1616d8f8491d341e483f88e8910b20944425203851e0a346bc4d47a096351c40380030ff6025a900c109005547fe31184049f0b0b5c7c24e339c2a38ca8fecbd917ae13045ee51fb87860efc4f551f98a9e1eda8fbc5d3114947d635f8430a3e71f3411251f1a3e2112c721c44d1c8547c680284531c7102ae02780aaa3df47bc6d784131fd947be20584191b59385616d82d91c2945563799154a3db1f0c47a51eb824e23b26a6cd4d19c140d6025806c9b8f017c2004dc1808a03aa6dfc4531bdd353e2298df89a9b35346a7840f0826371a6a7cd4d206a106c6df4d4d8816106420a8dc09a970c8c8b490849a8f412c623d077093122ae62388ab1a8e130c25f8d4c9a8f352c2678d4e9157134c45584c91a8d47a65908084a3cf06b42b751e580ba230a8f1c03b0101238602783f085670b4417983231092211c851907f11c20aca518c0911461450e17b9142a3c311040b382c8a26b0e441c987948217042c0808080a11f02040418277211d2a4e0408083152609dc89a51df82e2464c0b651dd8f02156a401c80311a1476e0c88b42a3b312541f7c04f07dd475e210845aa3ab073c11151d38f0232ba8e8c1c1015d473e0e089f689e313c42184811822e05dc05b80d1102241fc89d51cd801a00640458517032e111c0b88b430132151c1df82bb1471472e13786370529472613082650ca60ca2625c66309ee312a8e3c6ef0e39471635482830c5122b609285a3103a22b28e1c51d02dd4706015827d06ad1d263a4874b088d1e0e1d88782a37f18cc82f51bd801a006c13451bb8616072c05951b9833a15128dbc6f30e4546d61da8398a3671bdc2968762a363017486051af8e821e0a8d6c05707fe13a40404f6f9eda3dbc3af8f62a3571ed41e286ab21c946a63d191a7874e0f428d2c3a507a1468e4ae87949a8713343904d418e1a249269fc0cd0241338e0ae8abe99c334fc6728ce30c66338269fcd410c8218ec69f4d419a8618dc6a051a1874a237e3d683670e42237c1e8519f8a22111a717c449089a38ba8cec74d058d466e1e3879aa2df16f48b75199832e027a8cbc9650ada0f1c3ca5195907a21528a6d14d158d464e1df8a38a32306448c7c5170a8946362208544a31716ac3c551898082067c04c50b9806242e28c3c51702e104b60a0812d06ad35d66ba87eca30b06340e28ac6a30711347155181839a02ba8bfcfcb22fb) (ReplayFast.packedGroup 6 0x2f4871532ba65610ea997c22f0bd14cb6250878aa657129420249c780860b744e3532988461002475c03f085e23aa993c35306aa0c3a992c6e70c114c8e1d088dea64302fc015531f879e167c101531d89fe13e42a1524784a6491a98dc03b26330b9c8575317853a0a5c1ab5315860e4302989c49525f94c460808356a61f00ac05c8ace918f0c1c8d84621884e231c3108400a61b0ef4187530b8ad61f5a97fc03f053a4bfa984c02504c14c1e1e283b70fad4c161838a70a5d307549748172a6070f3c2c5820084d70a6413553018a2e152297fc33304c14bf60d88558a5ef16f497b52dd8a3a4b7295ec8d9257a46c297dc2f50d3520de34d8837108d4be697b876d16294bde2a3854b09062c52895c51722554bd6028805d086d449612f91249d67004475952f3a0d6107c31441d980b20762978c3e3086a249a74bc1891d2d1386270846109114bbe7b181891d414bb60ea80aea5d706440e08b4325d3006405752e7845a4b8a972c5af0ae13a9e2908ea6a5c70b1c6fd82c29667110434a41c383862d7c59952e1839a02ca96fc0150052098296ec0bb02e54b6e3888338a5b31b74371860c9c1b25d470652d7821a0d5a903c101029135c60bd8d709507236454141eb8f5a07aa8d0c6ed23412c461b08b10839f16e40e75205a40e481248ac41b122947e625c91f8902300c44084d438de2350a7f1c4b91fc5382e1b08e0aa48b00fc9224911874e24423fcc3ad0ff1479e37991e6a36f0d848db50e38a32438a7f4c1db078a02d26fec66d1bf91f1e3e38fe8a18b19d4862464b8e06192a96acc3518121eb461b47d98fb21fb40364b2b9656098a969c517245543be0ca90eea5a3145c0c88546a59f0f3c19152cd876e0c523efc7df10114b2e2be91dc91870f8c46152c9884229428b1c09122c54b1e01d8098a58b105c57949fb832a27ea961c5bb08b544de2889136a583161424a8558943700f450d52bf93ee29c495ec3c3061d4aee3018264a57304fc21852b78b364ad608c81fe930300ec02b842110ea2602959c2e101314ac606a802a8a6314c422352af809643ea8a8c05d22a14ab62238a3587ca28d2858d0af083a01748d890b111b2100413e83c3056a1aa418741d3832e145c045809b013e004400a8b4302e2111c0e982bb2251447e0bb911ea5570b8c34a52a98e0a1cd28c2c51d2309376e33682c282cf059c6ed52a7851a012c01992a580da1fb483f9088a54711842564b5988262d62950c2d7012d4a4605b9290a46313a4831520b856e0ef451c4b119c162c448aa4d499a92026a0b5c0bb02d52d7e1f1806116bd44e63578446a1d71d0c3b14fe38aa248ca073c71301ce248240dc443103608342b84fa18dde190478ec36b0e3d3c6e1b6920a9e2f121419d45c5875a171274dc6ed0e413a3e24285429d1304340f34e71824e43aa733c127109d312e3828c4a87a31be419641eb86ce1bb43a183d103d61d82710c65f20e1382e379832a9bff0dbc6f04b5581be06824d7c6f3246126163a1838c923b0f143cc49118f4624263a08784920b05ec89c48f78c7626ba007c08b001e38ea46fc6ed11bd1fe63a287848fcb06cc78d47798e26436219ec3710e22096419e45c58e8a154c3c240218e0e0082237c375067500861ba873a803f0dd43838338801f0234738800f01223e82007c021003e0b3c488846f04a6003c00b807f1b4a00bc04b87f920fe0bcc850446f8122022c16782e512210c6e38980e916a9007e0478efb0fca023c00f8efb02f23cda00fc01f0e2605d4010808f011a0c6c112821b0a7616b42e288f90e7223dc7f1431b82ea024418d846f059e3e82237c02106de110c2a3821d0772022c048891107b21dbc175431b9032084448492a0803f05d40108443011e003c00f80ed0a921c344ab831b08de05e40be8e9a88df3a3c0c18ee8863705d422185490a8a007c00780ed011e023410d85ad0b8a037447c8739063605f43bc8f1c86371de476e4021a54a0c6c06f802108de2412010c021011e3c5a237c181130a008418d80df01ce110c6ff85450a9211bc79b820f121324740a989089bff113481d4de18e1a0ce24c2ce890042023c95281791e2d008618d80df01ce023c045808d254600846ff898503be3ba49538f19030e2412010d2a30636037c073808b0042003c00b801f1bc23a247108e0b1cce083c72689290a521ef2710ce891bc24a8c18d80df01ce06047108e671fbd3886047808d03be4a9c7ab4de1a546023c046810103d2077418d80df0786039c0ef92a71bc205e44824de1811602440468e211bc239340bd82f3131d4a9e22185a90a894a8e0458e2d25464a8418d80df011a4aa473852a3930a3cda950c08f1df526160478efb011626147164e898636037c48249858636039c06f8e670636037c4c24e67888639762e18544930b24143f2c1811fbd0c6e72e808f0fca3a3c18d92a1254a4a8c4c28f190312241272ec08f0fca3a3c18d92a1254a083c48281891d123c624c2c4430b86151c4ab82208fcb4a943f2817d1d7d1f96950890486374a84952837302920404953831b25523a6c0be890486374a8c95292a106e605241a98101254e023472e8e6702fa0c6c4c28e870fca16d41ed52a982f206bc4c252a7811e3a3c774818312094a86047808b25413a1e9538e6703623a1a953c1b9035e))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc2a2dc40f2531194692c803b0ca2464aa2cc1171231515e28891b8837710940dd545584a603aa8ddc0b12376383288cd11f0b1205dc08b9118a8a7113c7ea54518b6a3f42310c0570c414b762e49240a3cb10748f241d783ae0e4496e544f80024222a26c0572105512e019828d00d9512611786230f15511e04582e10cda42bc223801302ce0b1aa22d3870d29091616c8244a8871b1c7ec5441879e3f62a1fc08d262a19cc183801b003a111c059816713d550f61169386a8770a4c6ba4b4388524b0a3f0c7e1100d07f60fe880a817f017c05f83ff021a2d0aa1cc21d04420de40a54f7785b63ddaa1bc37112e90ab615683ee969749a45a5939e9beb15e40dc8df4a86b1aac1e2879486bf0d741af543380220064041543185b63f52a17ce3d08e237baa16c311077a0b1aa15c6e720c550a61e192d69a671e7c3d28d32a84f0ddc99c52b59c6e013c6ef5273a4e6029a8e6c585256944460c2911081830f8c04581970a2e16ec0608447239a454c2f18400923306cc48c4ded882201347788ded15e54ade24285bb256d04a605780b3001a0a04094821b1c194ade28b81950a891ab6356828327c1207e0d892b7103e447a7c1c76f1f0550962049160a6671dbc9995423831e4202a10c4b50a11507e870819b20ea37fc9b0541d8a3a023c915541b8b320c8a976d2ed03aa4ba4986c05b261a02caa0cc2b70165476e0e291daa82f1c1439d541583aa15c2a09d0af00264b8a159c3cf056550460178096a61f0234116930e9beb12546fa83ee90530cb40c5882910ad503e3e986530e6d50362809060a32b1eb4588435f8656465414a432f86be0334197540b8c9a1cd439e86df069a18a2a04c6532179501e16b8f78a08311c47e741038202040c057503b9bba0bdc71a457ba076413c2bd9040a0a71e7c603503da6e630ba81dc57d0b0e40ea6f5c58d20a640f42c9904c8f1719a42f440db820e056c06d8dea862f14443c583171401501684e92efa2ee115a76fd0c1078602ba72ace5525de383a72ad4051caa060c76f5405830a061c6f953218e8a0e2a6b8c03f04ca0dc498b8b212641000e02581af1ae2000c48c53598b2e4d62a01c4690212030aa00c3b50eb14ffe02e8400a0eb066c09a848501dd359e83a8d66a54b012c95253fd8cce467a9fdc2a700fd4fe684a82f5107f20fc19053f7822e2daa9f8c04f27e14ade0bb92b6a7eb103485c52e98a3a4ba29f9c6f921d54fc605b8d70a7df03b41b980f2a7db0d341edc35107b54fae6d884151b6d4fa620c8417201d4f9e0bc8ef8906320c40ff53e58dca45ea9f1c10d095d4f862f186288947061471e40c1894603029efc8b50be94f762248e3c8db7166c91686daa7b711247a253d988923b2a23ec00b044e3e7a060c0c108f94cf61b9933c8943169c250919696b301345ac53d79b5e4f562268d60a7a71254778878110f321e444f8556a7a3075496e53cd80664f329e7c4511ffd4f3614890b2a797113c7a253c988a64f1e2278e3ca78b114c6b053c3889e3ffa9e0c44f20154efe2278ecaa77b113c7c653bb88e22dd29dcc44d1c891f864108d6e8c8f1f8432353b788a640ba413c827223d4ed6227902ea493112c92453b388963f529d8c89f25814ebe8c18feca75b113470b52fd889e4062413d2fd104e228a9d5c07f069a481a1f6c40f07d94ea670b844d1f1123464688d66a74f359c30a88d0a74b114c71d4a299452090451f53a388a638a29d0c10509650b4e7bc82d31f3d4e7e30a869aa73b06942d481e09ee704047b9539b88564b0a42cc6e110b145be242916ea73304040f053858b124e129cbc6df0cf14e560b981a8a727012c85c41c38336070a23ec47d08d94e4602b842107fd4e3e1aa834d02914e36060848ca71747041408356a713015c2108a1aa70f467497153858b3e414a6a8c4950b061e046a85383888215229c0c23105912b9e2d48ae6a6ff109c1ff51dd837247729bec1b321554dee1c0850102914de683087390e06099a92fc42f24bd4dde1df81e4a4d710ac92f5193884249aa554c9fb2256464c5545375820205129b9c77f155e1e9c3d48c2aa57301fc95c8082a6e3148c223440380ae100a9b7c4d30e454db62e185469233012c48c5337a27e2cba697c1350336121499b936098931e8c3cf8d2e8387145c0df819b008a023c28b8c490176070a9b5c70509f633aa86fc13121bd4da630285fd0dd14d9e2a1894189062502980c17903624c0a085c05114e2042c4fb4e8f8b763a3a554c195260129261648a491551449e2d49126a62716149895365884a235a9b1c3bd056e0c3a9b0c5bf090a152a9afc19b0a954d7609a85bf0336152c10f8dff01dd04ee022813aa6b70a4c8595359879e08129abc3e7045e00aa9aac58b079e080a9a9c4b50a094d46384860ea3ef1e148fb85a0a69f04e4242850ea69b19dc161534b8242222c917534986de0d5a9a3c59f08ad420e01f90829eef0b5c1678f76a68b0174200829ba3620a0c95e417f85362542068c11d02fe034205ec0bd09114d0e173920c853700348e8421b815e0064075836f043504f609e829b00fd4d0617782c2a67f1ee4872533d81ce0cec386854aa67709dc1535339876e0f6299bcde101dd29d60d88a75223d4cd63ea83dca66716f42a350e387761e6223fc47f21c54cc63aa839aa1c7) (ReplayFast.packedGroup 6 0x319262ecc5d0c763252633c46d0eb21ba262dc3bb2691314e03b83f90166018a626cc9718ce18f465a4c418426037c0a24c1181be06aa607cb150a89302e3cf8cf8958f1e847ec48e98ae623a24b2cc5d0c82325a13fc27f19c1206619d86e101851fde3cf8fd884ff09fc31a86430c7e340213fc27f0c7218f467e427f99f619146ab4231991232343d28c8e82d309fc3fb414b86e620641da814b06721b749a491b5072e08c40b48631066e0dcc4b280df003e4b6c1eb8219041a04d40988ac7055210f47168285086e116c6a6416990320ed40a5833706e60ce49a486dd072e08c44b291b50dc2037c06a80e3003e4b6c07383d707b207a410c820d026a04c48c2879d12a22b1c911843d088238b4702828105860bbc35b86010d8a1b0421a9471181e30646088c0b177e303460a854f1f4213340b4496586e60f8c8818e2c8fef0a14716430180b643020a5c3b506e60f5c10c820d0296038c06a81350fee0c02474ca391fa11fde1da88191ae23102180c3b5269231343fb80e7043208340a58965026204d406a80e3042607a41b983b5256220645af8c5b236a0e540508301269a2b3c1408e2d11d239347258c531ca50c0605082b7060223a46f18e4d1c96394c70081b9092a2ea2474cdf71fa223a46ee8d5f1c5610446fa4c5b866a2b1c21e87570a3e316c716946d0dd2097414290c4988346146528c41236932968c2928298b710f42208e2d28da0a0486e4c53892a24ba626c14b042608341da947f269128e651c8c4d194a15546574c4d8aa615446534a3998aa314c2a78c5a8fef039c10c820d02962594098813501aa038c10983b5103231347e887f71b4e36949a4857916be51fc9308da28fef0864106814b189a3f440738965026a03540718113005e38d451c8fdf1fb6104402687f71de131368c291b520de1d5c2b84a39989a039c10c820d0296259419a813504260dcc1da92b110324d2443d828114720a1c293852b171d31361b980e7043208340a58965066a084c1da92b126be31341408b91183a14b41438a3994721d3459b877aa78f016c057535f876a4d2271ac3b5103235c65af9348989b035407187bc92cb27ec9af874d236921ee06a80e301ce38b43de892b1262241c4978625897214a47ef461f850e2e442938b8e850f2e5c60f85291859052e1da837306761b741cb814b0432084c16f80a1267a0a1a180c05b01690a1e9e48fd484d70a1c30f8625257105a646d88e521ce22a49198bab170214a42d0414b84260ed41b9833b0dba0e5c0509349236a1c4438386e104320834958881901ce2a7c9e38019004e3acc62681691ae209ac13b814b21ba2cdc3398e35076a0dcc19d86dd072e19cc0a58219041a52542768965060221ec7ea949788a638faa4ac45b0d9538d610680b5043238d47e887c10ae140ee7ea82db1c5138d62a694930a0a10142038fd505b638ac6ee8e351c6240ec5a553c7841a084c1b9833b0e220ed49a486dd236a0e5c05086e112ae086499e816d0882147434a90dd06020a0c1409493292a3f5416d93c6a92b21ec7e85493a0ce100425a547f9032038c06a8b5f096a1b942338ac723694ac6115835686030ed41b7911b0c024d2411883010ce60b0a892d12525b538b607192b09c0b09e4a3f48e99c0a04d471647458e8a049c2e9932105ea1e0a068c03108e20342052c0a50fd922760dc8579113920c60d788e910615246355830ea91f4ecc7e544038926184c201548d8d8a3f52a45c4531fa952262d48511039a4b849408a832356449aa43c1b322b152161298d18a90701f41be86610555520622c8430a8ff09d4015547d8e1a0cea92fc74f0f254296150925e9dd309dc18a4e87811a4292731c78d078615c2259c8d9015e016425947e59d0e3ba43f28e62a28f451c46e547b8cda0b12a3cc75725c5515ea3c94571b2151e6147828d1ba149062e39240a8ef0bec5a5547587c610da4e5c9cb201d51cea398f48a6e3158c15145e78b2e16742c5904c846b00a411a86e70dc6179c9b854739e9617b47915471a01e24546db43fb8cb600ac1fd810f0965179613f85e5046951be32182411f2151b61ca83970176148489442a586a20d2c152546b85e6359e84482cd1acd51a60dc8d749ee3113c7b852ad8ed21a143b892aca8c716dc0e681d9016650a4a3184b0a8cf0104858507787720f6244ec49511393ce679c9077241d227644e8de68907120c89b54658cda4b9aa31c6e50a3250d42b854298ade15cc28d9434a3d71c3c24786e721a145568f5838c9e2f190412091949a330dc46f04d1784ee50a268ad06106ea3c5a663c64d2389214e1ad8853234d330e7ea875f1fbd0e4e1c98a488b1b1bcc4b891548af715342c6857a90f721ec68a8cc50aaa346243dc87b1986153c663487b8aa2154c68b47d9809a10343ec46478c8e21ea84bc033051a425a9f5d3eb28c30a34a2bc2931f214fae6d48d8d851e363288cc1b1223134ce3d38d32a7d34fa49f5535d890a4d72a24c2090fcd4b4e04792d2a5e70a0c97941eb874207aaa07c5ad28ad4a1e1669286a79f17fca24514d86f6503a37fc0bb22990cbe37f832ea6430eb49905361889a4f3a994c19b26c144b602e932889c31c142704109821244b2894c08f2251454e2209152a8bf1d3c223514199de0bdc8a0545d90120a4c0394ef18822)) (q (ReplayFast.packedGroup 6 0xee46f180e70f9a0f7411887e90d1a1d2c3c5c5450ef908c60738135134218c41b981310556318c4b294750876038c1b98de10e1a039c3c58bb2836b0dcc0da870d12ae1f3c1188505124a26e430d80e713532e3c3788b948f9f1f246374231836a1d141188505124a26e430d93490772316c0a580e717220ce65c08b8906722e3a3c5c54508b6145458a8c650eea4d5c1178c530f151d1610c839f8f9e0f72118c61b0a0a24944dc8b94836b039c0a58c5b26920ee430d8505124a26e41b9874522be1fdc6b881b51916315c6598c9d196232a42a98b55182106d66b887f70a0a24944dc861b26920ee462d814b01ce0e7c0da8231188209366538c87195506d6073861b0a0a24944dc8d71073e09340da439f8dde1bec64f424d81ce052c62d93490772186c282892513721fdc6b8824d071f2e245c08b8f172a0ce66088b98849b12dc64d86fb170232220dacd7101ce052c62d8de326920e7c1dc861b0a0a24944dc83730e8a457c3fb838f103211b4524824d02620ce417783dd0dd61b0436282a7036a393c226903e836b152c4d48c4118aa313c6288ca3193e06d462f4c5598aa32ac63081b5195d313e2938f630b364112620ccbb18823282524c505124a26e407387f70a96186c9a4837302920f4c6ee8a48988331646568c11196d29268538e5088db141449289b901ce152c30d934906e605341e98a490c3e413a126c0e7049a26e44d08c210262015c23683dc9493141449289b901ce186c9a48373029a0f4c6ee446d866a09344dc80e7077223f4620857320421b0417582c9149211042364c418772488c9d084670ae123f62a693a114710e3e63c8c4f18ee32146418c7f18fa1bec2a987a11212304447e8c81112a3f8c63d84ef0fa641820dac74304da0dac78e88db024e174c3088909235e06d417a838e8e8b052c6f1861b0a0a24944dc8c5b0e89304626687a519251d160738d71188231cc6368c7518d631a463887430f3e3f643a288ed20e63042620cdf7188237d26fbcfd51c660b046144c41a8f61b046204df59fb237ae5cb8b990f3e2e526b8c3730e0e0cec3e98c6f87ba04d439c4c419c620b3c7d14c118faa31ba5aac6f10dee32da4dcc21316a92496282881901ce022c4dc8c110426350449280df18820f743708707066e41b401f85bd226e287c21e8deb1ae209348574deb80ae01dc9a94c11937223346084cb986d6350a4dcc373137235046f0907d0f9a1df24dcc61b18b6039c4dc83dd0432084c65c8ddd971e12dc830921a99730f7410980e7171e0f74109821919722e5c8308b910a4e329c8274cb9826a3042653c7ab0f4232e24e3c2c905cd26e64dc8ca70a0a271a62ecfcb1b4210347e449c7938e432a62cccad18b2154c65d4c4d98ba31325c9cb93172a19045c14c6398c6190c7754c63996219146314ca78a0a26e44e38c11a4de0cda522c83d0529271e06f81a48a0b4d241dc8c5b0296039c1b98505088205bc0b982131a82249406f8c4100220f740a486dd0dbe1c4419b8a1f182237ac75989c705c650cc33c84ff09da291440d42d585aa38c2282d3490772316c0a580e706e6329c1098d41124a037c62081490dc21b7c3838711066e00fc6fa8d4d182237ac2828ddd2556523a6eec98108563772282cd4d0a0a10ac21784ed0ae62974824844920ad141601f85049beb329c10993349bd7094c85745058a0a50cc041817300ae14748324ddd8c6218ac13f4ca78fee4d241dc861b18b6329c5c0cb911702154c5cc4ca782964d241dc91c31fa1325e04d82ea991332ac6448caf19271c74607c8650ff125964b28c928c37186c3fbc2192669186e0ba93490772052c073861b07ba1fdc0b58c0f1bba2c0a614c2db05a23872610c33501aa038c7169357087a10fc4988c66981f45943fbc61b0fed2ea60ba933d066e470c40c8cfd01320934015843d0ae12e9e04d8cfc8fef0cdc1b98145007e05d404d8d008c37186c3fb481b94ba3f423fbc1750eef4cf419b926f19f9186e0a58c5b1bc64d241dc83d30c3604d4830817502d6039c3bb881b0ae624c43fb8ba717520a1c5d9c749156d0a1e0ba8bf9183e0a1c6198153099a3c625d4c52b1fb23bf43d5815317ed1fde8308c2b185e15c428d8ab70fee30b23bbc13502ea05ac7e88a5d20c61b84372877717522fd460e8bab185a054c2968efc97532e9c2a98c3517f630840a984cd1df52e9e5d38baf1766133429487a5209d29766538c291766153c5d4461b82ea039c1b9854b0e1a378430d822f181d186e07380b30262186c52e4c298aa2154c614461b86e605d4073854b1bc21c3464b918d08861d2c2898b151c5a1dd446585e900c60fe430d862308b61b3a6f1c3b7269137763e6854a9ae30dcc716802b066e00fc0a24d5f841a0ee40f04d57876e0a049a4481986e6035440c4c8d8dc20cea2bdc57b1bd526864d989a1001d321e3cf8cae9353321c64684cd191126864d084cd135131061b98c409a9b145c2a14d0182ea4cf467e4c998456099264bc43d0a890bf6047808b1d820bf477e4c1b89a2131460d4c919922325c3d58c9899fb3f3c714818983123aea67dce33170933862aa9232996b4fa48014ca7985e308c2aa8baa994b38c478081791e752bbe5778fd4992b36dc7fa840d2005323e3e9832898cb152c3f485150a89317662e86390c8a) (q (ReplayFast.packedGroup 6 0x1e9c3d18d1a9367347c68987ad1a3926b61da83b713d526a61b7837704cd268600a90ae8b1b0d842c647658eca1dac51a42c585c219b404583071bb60b1400d8029016a059c4cb48b9859a22e24cfc28d0066223a4cec74913f926661a8834b0555159e2b393e2931b09cc34c905e866f037c19b4105820a524a0c5c4cf0315262e1d188de81a302dc068498985b225961469278927b064c30b4935988e483a474c27711d20aaa389c7131be10ff624983fc925311347a049258a32111a47fcedf061d23f622090d7226523de3d4832491eb0a4c93c48f385ee1e0434f48ed9dbe0782474c34b0629234630a88b985ea234244cc2e11bb520fe41f9286912f0b84926488f809640d4402909c81ff03fc0a4487b882a115a0f8c045261d062e29381f10f42062a434c4bf01f617542e781e90a4a4d2a23bc52b099a033c23b41ed86ce07b48d241f5899207d446f482d8de212f4670882d0e41215e1bd8736905707e42958999235120661e18d948f9f0f0c98847b98df20caa3bbc3750e0e2cac00f474b89ee4aa227dc705070213ec39c4745865e43dc69f412581f604921d9c55507663384484889911fd0fe61c083f888df1c1c237471182ba22e236cc6ef09b61c8a087c10f24011b5e12186fb065e17d445a88548c3f1c142798738824703ec25f81228c371c1494244778dee0cb442b87c3111e23d423b86d70ec5185e02092b28a0b160c28245df883a10022c9c0e10289141620893d28947084405744738b5a0734502446d99b62b5c3d187ad0f5e354a222c1a90439110e216845a87f3140439c43f7a50e210c406909e87eb1a443cf8ad8875f0bdc93943ab8a561d8a1d4c5ed178d0e3e0279272871b012c939434197962f243198bc6867318e45a442fd8ad60f1c08687970dca12d214cc3af01f21842143c5930b2e3d0213ccc2b185a1e7c6174275982e30c41f58c2684af10b40a741b58f3e2f3a0b4c2b107520e2a0a5c7110c1d039e227901681ab035470384a31bdd038e8f78c9480eb0b6403a40d581aa3b2c0c18f4481ab061c74b407991c6237445a81f70bea1b64239407585a2384a031c43f0d29003e1b980e700c60d441eb8219042601d403c800f066e094c12b80991a02187c0a5837300c60d441eb8219042601d413b8079001e0cf419b825304ae026468080d51032038c0b486951bed05a6222843f1c09038e4c5898d1c0903560a5837300c60d441eb8219041a084c03a8079001e0cdc12982570132340419d86e101ce152c13d827907b2470ca4984050f8206d480b400f81ce152c13a827901c6035409a8169050e00ac00787bd127a13344944287804621ea0b4c01f0532008203cc06306e601e203ac37300c601d403cc3510f9a0f6203bc2c905d501d61b9806306a20f643e9814b00ee01e45fc814b17ee01d40a581691775062e3a08553076647da0b4c37300c60d441eb821902962fd40a5837300c60d441ec83d703d208342968ba10f3a133465c88e5115216842a9837300c60d441ec814b0f822fea03cc07706e6018c1a883d7043201d41ec879d041a01e429686f70e8643ac47988ed11ea20ec093882b02d20cec388828705fa062c65f8fa1199d0bf61b9806306a20f5c1068bae850f0eac30b418b9972350c1a0838d02a62e6a0b4c1e9018a062c0a98b9b175632e45d7407986e6018c1a883d7043230b41b9806306a20f5c1068bb100ea052c1b9806306a20f5c10682130432039c2a5807902d604d4143407986e6018c1a883d7042608643bb407781ce307c1b9806306a20f5c109821901ce152c60e807506e6018c1a883d90f3a0f5c109820d0296039c2958077199a34b41d581530e860e3477e886902d623d419d86eb21d501de03a852b06e6018c1a883d90f3a0f5c10682190296039c376807706d601e4320863b02d243ac479828f052620ec7bf8da70e422c8401f813106760bf43708711188a1f045d4416981ce0dcc5538aa51a5234ac3888169067509462a983b3121101e63ce852b0dda3c7446e889b21d62fca03bccbd19aa0eac0a9874322aa43aa03ac37300c60d441eb821301ce2e3c1b9806306a20f5c109821900ee35c403a83d9041a052c3e080788493133438e8a870b4101e603c8b90836b28e42a6837311fa12d409a8c8c80f32e543ad8b5501ce0ce203bcd7100ea018c0a5837306a20f5c10683d9042608640738b970f722e444d4838e80eb0dcc031835107ae18c403a8707004204d419d407580ea0dcc031835107ae084c5c940758c620dcc031835107b20f5c109820d0432039c38892db04be0cec06a8135004226845af87c111fa23a47e884b10a3215c2031c1b50c62323c0da8505124a26e440c861b00c618c41b982a7219e01e403a807d04b2092403b82310c7e26d44d9802a846326b449a802a80ef26744cf802a80c706d428289251372186c5c98505124a26e411880e70fee06d431888190c364d241dc8de318b6052c1b9846d07ea0fe412880770166018c1fb88e884a30dcc388833b25b6097c12880e7224a30849ab843d087e13b463343f9936623dc4c443f58e2236042ef90bf07c60fe41fa86a1224a110c633446d86e61c4419d87f7046206d43188505124a26e430d8c4d112e42fc35b83dd026204d42368c91172a19145c142318e8a255c0da8505124a26e440c861b2692) (ReplayFast.packedGroup 6 0x10d41a8834d0052005400e826b84d60f7a1e6c2890c623f6400a801d07c62d4c5ab86410c8a1eac5a28af1166a116465f8b9286bb0a1c09186311fb224ec1f383e30c4e0f9c1f189bd0d4e286450e879f14410a1e3188fd907ce0f8c1438627137a18ac66386a7079a0d341a891090e7a0d741ec8ad913fe2b3456e86430f422af427e8ac886bb3f64197835d063a29ba1aecfd90f5e1e8c5a08b5109fa190c60c432f943a1e8c51042879276048e3188fd90052005438d8123050e0cbc031826912d21c341ae838907b618cc3d38b51093b1d1c51a43db8e36048c318832f00c625a449f438995aa18cc566435d8246184c31d8ccc865f048c38d86130c623f64348832f0e2e18cc1ae8339169a11643d686cf0c762b32197c93f065e0f6c09186910e363f641f18e2107122d343d78b311f923f2c27e840b15d90e263188123093a1bac197828704a61a4411b871b0cf63f640148015003a009c31a85db0bee22dc3e18389070e250c3d787bc87130e2453f87b986b61ee2197c61302460a1c31883db0d9e18ec12982370e362b5456686350bb60cba31dd42710c649c2197c67b087e127471086eb0e0a17dc45b87c3065e129ca1386b2865f29ec55e8ac1065e140c4af43db8d7233321c4cb4d0c6a2be21aec63316621eac5a642878e360a1c49b8633127d0ce61ae833915d90d7631a8cb6850f18c409182a90e363f64710837f054e0a1c35c929508560f6c1ae83cf159a18d455e435d87c63cfc30a8f4c850f18c41bf82a706a20d5499d8e21093a1c1436e88c106520aa43098fd9002a009c36792710f2e44dc1c4863b197a2a341438c5f06ba25ca143c13f02724dec1438b30997b18d453f8cbd12c604fc09c937b050e2ba265ec015004e044c62f835c8c772b8431a8b08871318c424e8705226e0ca41548015004e01f462f8903123624ac1aec0cd27b23b1a091c71b0c6200a400a83e3197a1a4466d86370c7618f45a68b4915da0ca43a58267151a2c241ae86f9071210c421a84b709d6140c0328b1f024625ca1c4c637161218f45768b4d087a11645988543051e0e2266dc6310052005400e8a130c6a18cc5018a190e960ca413389f919b64a3ca3a4cdb940e287421e8015004e13f42818543141e317c4a78527019a3b2a65ec71b0c6200a400a806304ca32f466d8a130c66286419489f904863de266dc6310c6e18ec5a4910906f60c7c5664cbd947e18dc4f8471b8c621a3c38d8cbd1939048e06681228e37336c12c8607046e3334325868d0d1e184c7ec83e707ca343c93890fd1226250c49f891b122e247c376871b21ea399c1954d0f9fb21aac4a389430f3e24fa66dcccd0c961a3434786131fb210fc00a8cdb0d66509c4d98d01a15e3386a038e2899b7218c66ac943127e1eb44914ccf95ea2be43cf8afc94ab313c52a4cb19962287264ecc9d121d33361f18fc90c2a3f5a65fc43509fe01fa65ec3e7005200548e487030c1932ee281807e996f18cc57a42d385a638a2158c2b10d323ed2657ccaf16ad32ce5238a430c7627c2658c9ff0f5a2862657cb530f5a2b42656cabd15ea1eb457c4287850e3ffc2cf8f44995710f40138207272932a69028dad1b6210246d74ca795121ea454e4ca380ce25fa0c0c1811df132862288f44993f12dc1f283e3127e13642608903244624ba64ec63b127d326e00e90c0992b10f42b8857509d224c2649c02f060932463868266991f005404d4c8d91960992645c227051a1f62644c3e301c7038c9784c8788b610a41f2801d07c643040579181038e0bfc543892d2841321630a893a990740c4640c4531c8d31fe5828b0f18fb0f941f184d90982259c9118b0098f71c243044c79887a39720f1c0fb06da13240f1872088bb0d3c22e4c7780ae4dfa63ac08f0a2e4452639c54301d2151a05ec0ef017a03aa4f3cb1513cd31c61a6833b248931be228901698db11446d94c6b88a23582634c4511bdd319e9b08e388f931f2442b4c65a7d2318e6d7841b1ff931865aa8e8098bf007c0784c5b85c242ba62cc6910f8a1df262bc1a310761c7c2f6832a950f0df454347b38e8e1c043d98774868f153c2e990e712120d1c8fc43ab8dda1d041d54c558f3e1d048d94c538f9a0dbc99c4c518e9a1dea627ca6f0f5a29b2622c7ad0f4e3422620c7b521c9222e28e94148c230ee41db80b288f31bc49b743a581f20e94308412388be048c445847898631bb43d587208ec3113c3b04b1d8a7e2c72615c37d240d30863709324963b1f2c51346938d262c725fdc5410c152fe60ae904297ef0ddc1ec4a238426288a5fac36f07ad1c4615b871097e71c0c8a64bc98a22151a5d9c04b24e92ec6018943a975f517c8d14ba9a23a02d25d0cd6b02fa381c0bb8df8853309cc14c4b958c0a26a25c9c4590caa10c25c7c5d90fcd2e260808d5e80df013408e806e8da7095486e45f985ae0b3470f45f38be61b4c2fc4b8194e209dc95f4b5585e60bdc7da4b218596493403ac0751eee38941668e1a80eb3ddc03a49b9889e3fc2429c0cd10a526ce4dc89b2954b15c425a4a8784ee1f3a47ec8fd270518b62e18442850b18b48858285218129263c08bce8fbb0b5c17987dc82fb05f477c4a399aa635543d68d34940b224493d49fd869e0d2c0f24829819e14a441449eb8f56149c9f949b9937234443cf8d0e9373)))) (q (q (ReplayFast.packedGroup 6 0x9ae7ec80e504d61ebc4a1426b81ca250c0148015003a009c3de80e504d602d435a82b10ca6193432e8fd907960c741b183f90e0e4184a068a3509ce16cc279873f123a255452d8a6914ca297c07d86f708be0a7a1fcc289002a00740d1808303790ac61588fd886bb0d745ae87b1167903960918fd3016a3f6407283f90e1a28d43a3831f093e1a44523449f8f4e2bb452743f9816a0a240d18fd9087e0f9c01181bd15ee0f3c79983f91f9a127c098848b1d764104495449f802a007403f43f9802a007488343db8e1612221a1c4bd1635039605a828901ca418442881a30512005400e81bd0cba0212072c701016a0a24014873301ca007c30186911655039605a82890346039421781bc81cb02d414481a3002a007407287c7054b02140decda1051a3de20d1c029002a180c13340e58e0202d41448fd9002a00743618a350e8e068c0728085027e1c6a0d1c7a90d220c7c52740e587c6317457440b59fb209ac05a80e5054a068c1a181bd09e6197c1ed8a0e837b0fe40de865f140d0fe6014801f0c06197c3488776837b197c00a802713f20f6c50787c7037a253a1edc7a9235628821a1c0e503461c0421f83e7002a0f94011802721264184428837f129e2bdc4fc8489140e06f607880cd1d75068e07280b523560d0c15280e5016a09ac091867b1fb20f9c1f186b50d861a4483583f914322d245238b5316c219842ed87a915ea2ce41ed83eb164a068c27484dd12f62c3c36b8a950c8a34620d1cfd90cf6048c13582a50686039434883e7016a0f8c35a906b07f228643308af516a60f6c1f58b25148e2d241f281bd105e21ac0d185f3167612c411b8a95069e37820decfd90cf6048c13582a50686039434883e7016a0f8c35a906b07f22d843d48b391432198457a83a704ee2d4c361843d07ca008c95685d70b9e0f6c0f4854d07d62c94258856301ee0d4c4f28315014606f21fcc3e506ce1e9c5108b51149e2d6c33086ef0bb62bf42f788b710ee1f0c46e8b3b07f21c8c54e8983096e13444598b1686871a3407242a581ca02d4152826b02463f644ff865f23562b5433d83e707ca0f8c56e87a50d1a19843f18ac9159a2af456886ef0bb617bc4578877221a23741a183f912be488c56283eb098a3fba1fcc36d0db10d0e37784b70e460d0c1b6861912be0fac2748ac487eb0fac56240e5816a0a9413581230cf63f641f383e301ca18fc32f86b50cae19843f18cad195e0fe456a83f5159a2b64516891d0dea176c3d589cd0a9a17bc56488af0ac2439c56283eb01fa131424f43f99fb209ac072865f0c7e0fe457689bf96c21e8c5ae43f9816a0394135863f0d6a1b0c1e290b705c245fa1edc3e31f91039605a82a504d6048c33d8fd907ce0f8c4ff8a1d19620cbc3d786b1141e285c35a865d286a194c072891d14061b7450989bf0a9a15841fc86f50bb6282c4a785ef07d603f426388af21ce127a05ac2a504d63f6400e83db13fe27d45218a73143a0cbc3d78a0f0d6a039405a4a739fb209ac15283db13fe290c5398029002a1a448e4896913e129ce4fa89ff003a32c450c87b10f4e283c51080dd0d6a02d605a8972948710fc01482c305921a447ec8a43065d0f6e135865f07b610fc01482c905860a941358fd914e6290c1facad507ea2b72539c26b07b610fc01482c31fb229cc5768b610f461a445ae4aed8f5a1e9c3488b6494e710fc01482c9148741bc35a913494730f1c8724a2d9fb22b6456a879f0f562b740728ac887b70a941358fd907b61ad432f8a55193625ce6308b5505ea39b23eecfad05e639e21edc3db1fb209ac15287dd002a1a4485749699f3e0b347bc47dd803a0b94670865f0c7e28b452387b10f4e28ec52780dd016a3de47cf8e6f0fba38a21edc3db04d51c6e1e78f3287b70a841f186c30cc2317449342b187b6250a152c26b1fb210fc01483e3121e0ddc158863f07b24ce41ee83bb076a0b2436186610cbe333c152864585423172152c01d05ca0a94840821323c518fe32b80628563243c1bb826b07b200741db83bb07720ed405a843f00520b241f383e30d6a1a443f182b11486293c512869918c10ac621f80290592245c48f893b0562251a1edc7ad127d0f363d58ac886bb1eb43d78b38863329bc539879f14d90a1e0028fb084d73f4c091c3e707c618c4091828704d61a4418c835d079a190431f8af1137a280a18cc3e707c62d4c5238627137a1aa450c831914d90f36135868d0d22048c318843f07ce00a400a802307c60d7432083cd0e8e2bdc55b826907b618d6353862687b700546808a42879b1a343488fd907b61e9c3d283cd0c6a285c59a864508b249c4367464586ee00a400a8c5304d24cea31ac3e707c618ac2fbc34d218d0f6e1f383e316b626f451043cd87ce0f8c56889bd13fd0d763468fd907ce0f8c5a286270c561a9c1a6835116a20f643d38acc84d70a1c09186311fb20f9c1f1835d05120f34313862b0d521a9c35c83db0bee333c21a826b0c822d343cf8b5084d70d441a68fd90052005400e8b5d16c21e8c1358ad48bef190c3228b4887b70f8c31883e702460a1c1ae83cd0c4e1aa434783db14da0c6452343db87c618c41f38123050e0d741e686270d5218ac1a8834d0d721a9c1448fd9002a19146678431086a0f6c2fb84ff1a0917de6998a3916ca1ebc56e43db87c6) (ReplayFast.packedGroup 6 0x15ec0318907061a14fc2a081a300460e1c3d88a951ef2090c52382ef033a1c6a1c3cfd9065646ac5448b051672298c1c3831d141d0e1e8d58a630e8e28d4375802307ce0f8c3f18b350c6609cc1c383c108731af47e943c1a356298c21f8029003a310432483c11fd20b244b9438787ce0f8c3f18b350c660d6c1c388db221a46fc34b86cc870f0f8c3918479096e13444b7843915d10cae1958b410f4e2ce2195c7b10f522d82031c57b061a241c0118fd900c614fc380832b0f66252c50787a914410cae0318907061a14fc0d1857b00463f643d9845f194d018e0d185eb0af61ccc54c835b0dfa0e1c57c8729143a018c12086430c9a2d5c2ed85f5116e1f0c19547298e520c321c3c30d087a1d1450e83871896150a3a2c30d04821d1432e8f908e8b10f4318874b0dae150a399c1a3004618aa394c023087a197c710894b0e0a150c33ec5bb0da1068e2bd830d120e008c7ec867d07ce14fc0d193510db32cc43d88b488347068c59887a90f662d4233ec67d126d1b5e1f1865d09fa520233ec023034624fc331cfd90c8b15ec31fc7ad128518ee3d28adc8c6b0f143558ee88c5719f47ea45fb8bb617d22bdc0e51245129e3318266861b008c577830c876f0f8c7fb875f1fe10dbe03390f0861b04f44a141a387ce1c0c307413d80461df2091d3bf1da103e601480150e123242072c3dd0246008c00a80f906f6197432680e50136129c99c839d24e2116c36640e5827a008c07c837b087e00a41ec933901ca0baa09ec023024603e432f89a1005200548e4864d06f610fc71984a72672326c1618a2524e225ca07cc0f91342008c7ec81a3193604f41db942726720dbc96f8e33148e28ec3d2830d0d56293a186c7a50f56293c6208a4a834703e44d08023002a17dc0d183b7284e4ce4186836f145e13767198912834703e44d08023087e00a416184dc81f3048c01180150bee068c3be80f90af61af42fd92cd13be10fc014801505d60bbc16483b512722e541ec45fb8efa005464d89e308b6509c6298655150115ee01186cd0246068c3be80f91fb200a400a801d004e277c17582ef135a24fc3de83d90f4a26a44a387470fd103e60f4801507ca007401383e3163a1fdc10885c30b7e14ec2d689df251210cc07684ad05de255c11b893f1206246c48589271256306c07c8744834717dc0918023087e00a400a857b0d7a068c10b813d01360bac96682c9076a27bc2fd41a38d7a17dc7ec843f0052005400e81a307761e5487183d908b61d4c8c08655062a26a44e3457b8246008c7ec843f005200541f286cd0c56068c1dd88630d560f644f7834f06f218d404d8199031e277c83782c905ce099c32a8605146a123c3c78f850a1e15ec6618b3c8c6b10fc1f38029002a0f9417582ef15020b2430290fc8c57005410b809b23e117ee21e936d1fb2005401385b704321e640758cfd136e26d43cf89ba8be715944a245ef99fa16fc5d04563802a009c07584f501e5137605a891289470f9c1f1863482473f4c01186c909461aac99c837b09ba048c00a801d06f201fc1b7834f07ce0f8c2fb862b0da20f747ec856308b6068ca3a877d0be643442f78a81016a32ca2f9c43d07ca0f8c2848c7904122a922f7c43f07ce00a400a90d112822a048ce456387ba0054013839d08b2170c0758cfd189913761ee8fd9002a026c4ef839d0efa068a251c3e707c617dc31580230d92048c21f86b3094e3f4c18ccc9d12750a9667e890682470f9c1f189bd0c761b22072c3b5059102d66148fd480c7287457c8b4d28de2a62011c0630046039405a828907ba1ae400a801d07c6038e95c80e280c7008c031812320560a9473e82f7122d0a9600e90c100c703941db80630bee0c3a031c02301ca02d41448123002a00740318dfd267251841bc807f1b6d018e15280e5087e00a400e82b700c64e1c8e883dc80c70adc15280e51fb200740318bf307ba04f48e8906f03450a9607283b70bee0c520d1c1a3054a2d043cf8b3c854b1e943d58b6483472d745b087a1167104f600e84a28047008c2b186b501ca3f6421f8029027a0dbc1ec933907760ed464d82c912e60c6209ec0e5004604f40d1843f087a0f941dd83b50eb217ea0d1c13d0caa02d414481a301ca005400e83d906f20a9209ec0b50512068c35a83e707c603942fb862f0046158c3618fd90cca101c09e84dd1936175e1db830e89bb0f8c188897314ca294c5378a6d04821eac7c38f891f2a39ac0279404827b1ad41f383e301ca17dc3178563016a0a243328023087e1a540d183dd0d86048c33d8029002a007417084dd05920ed41ec834f027a0f8c21984b7127e246c49b91b70482238c45a85f289bb03942fb80b507ba1b0c1db9339069e4ea414693d7002a007409e40238d86039405a8289087a008c348868d09ba37fc1e58f89255a173e2248f8c8ac7039405a828900522fcc2b1869109ba1ddc1e58f788ac703941bd80b5051200540148563146a1ca49bc870717e61ad421f83d926720ed464d82c912e6299422f8a528ac703941bd843f087a129ca0083d88ac349346c744dd8052005495d449f87ce0f8c354906a88bf09047bc40e581ca248a1fcc1531df10f2e514823b047e2a3214fc6550ca632b2135cca315f103967ec83cf1e6603947ec826b053d0ac63d787a316810a7e4a187a3128d)) (q (ReplayFast.packedGroup 6 0x18c00f817502d103260318701093901e600f8175002a01e40138063019213ec079843d0a920372064c0c9003e05d40318079002a009c07581698196033e0118aee819710f41f285470a921c14279848c8193007c0ba8079002a009c075897f1532032475d407980c6007c0ba80231fb210f400a801d004e0f8c194906100ee151c145864d0cba032c0b4808519fa03b4270807912fe2ca457c8a1d06de2d5a065c01f02ea10f42a3806300463f641f184fb09de01e45948b1315f22cf45ab83eb0a523fc203cc7af076e2c6c57483eb166901de0318375003e05d400a8027281a187c076846e80c724fc0318079019601dc067870d0939032e031863f1fb1018e03c8027003e05d421e80cb02e2018c07280231fb20f9c1f18ad503462b647ea84a30dda1d743d58caf15920fe44e68a2d078e0bf42b286970d562b143cb8a550dba09cc3048acd0712176c82f8ff5204222ec24b88b08347039456a8079093a1c3422f407780ee117a03cc01f01ca3f6403c8ad515ba1e7c56c816903460c342448cfc861b039403c81a314f62b547ec8add0f3e2b64195801f02ea0054013853b01e60da20d1cfd901ca01e40b48ad515ba1e7c56c80770ac505a619f801e80f33f64072832b00c6008c03c816903463f4c38c867d1f99068e0d18489019d068e00f833f00ee33f20b4cfd900f20394195801f02ea008c00a802702d21df2065c01f02ea03940118fd9002a009c065832b06ba01e43a681a3241203cc0678b0f061a2a521aecfd901ca032c195801f02ea008c00a802715aa2b743cf8ad90e9a068c9048a7b01e60f02195c32b15d5032e0728fd907ce0f9487e80cb08f20d7456a83cd15b111e600f8175004610f4385878a8197007c0ba80cb20dd0fe61fc8aa0853f13d445940639fb2018c0728cd4819710f401381710be605b203cc9bf0f5a1e9c5b240638c62007c0ba80231fb210f4013806308be1c340d18171093a01dc03c87a706560cfc67e85ef053e14ec4c18b1709a6032c764433f82ea323a03cc70d093a007c0ba80e500463f6400a8add0f4a2b242b18099290a27fc3be833f12420dac292853b046e09744af8ac1159a134c23c86f100f1158e0728fd90e1a127456e87a51592009c00f8175087a008c0d1817107ca0f8c67e85ef17420a7c29d85c30b5a257c56084ad06da1bc40658869158901de01181a3003e03947ec877d12461c3424e802702ea10f40b880150f4e0cac55c853b01da0fe403b89ec88bf007c0ba80e51fb20054013845f01e61c2c244853b0ac61274195456395921e9424e8adc8913007c0ba8015004e03cc38580e500463f641f284890ee6158c3a3832b0c762b2222fc0e50046033c53d83c18efa0da67ec80e5003e0f0456e87a5159214ec1b443c18e8e28d43858369861a2b02067cfd907ce0f943d380cf0e161234247853b06561d1c4a040cf8046033c3be40dd82ea00545d340cf803e05d421e85451d7605d421e8027027a03740b6906f06d20fe453b80cf154d0da64e480cf13a504f658b80cf1539018e00f817501ca3f6400a802715aa018c09e81698a762c3c0b48a9501e60c360678eba82d33f6400f80e515aa018c29d8b0f0046068c0b4829f12f6032c75d429f8e1a24820b4c175002a009c0b480ec83471c3449c416980c605d421e802702e22acc77c815313ca01de107871a80c705d421e8015004e0cac59c8747146a1c2c386854501e62c3c54a8529019e3b2a00fc0e500463f6421f843d00520054483830d0af6007c03181a302d20a7c29f854106561d1c8d587e900ee09a214fc631046e00a400a835d0a7a0f04133829f127e1eb45898a9909a20da21e0c63107ce0f8c32b86610fc632b465783c1116e21dc3e188dd08be2a543dc8b5c88bf1eb45898a9909a246da1e0c3c10f5a2c4c5a685db0de217d21e0cb4916ba1bd42fd41698346018c00f82370af603940118fd9087e0f9c1e086090dba1c247ea845f152a2d744df875d0f7250d44278c4f024e0c7465882550da6291c0b4911b1565117e0118fd907820f9c30487090c890f060d18063003e15ec186890701ca008c7ec83e7005200541f18267137a0f043d6845f06ba32bc5a686330da2170c315c3cf1e91117e3d883e707c626f429f86d9166a18cc7e943c18346007c014801504d2018c2bd830d120e008c7ec843f087a0f0429f854106561d1ca1a80778e3646448dc906f00ed0f061f383e3003e00540d1802904ce26f40318b531692176c54a86fd046e15ec0118fd906ba2d743dc86d110aa116445a83390be9068e0118fd900c6241c18681a30af5018e00f830d120e008c1f38029002a018c1c382670e0e418423783c11a2a067c3d989e723e10e1e1f38703070d0f061e086d70af63f644838029003e018c00a91c9163a250c3d18afd061a14f41f3801d07c61c1c194906124ba23ac4f38c5c878300a400f8063002a08dc2bd830d0a4a241c0118fd90562250c2a087010782099c194906108de4974318865d0c9a12dc062845f0f52251a22fcb05141e0d8c4b78ae9166a11d4033826f148a22321e0c3e7070f194c30440638af60c347ec843d1182252c71087050a8616fc38d401f80c6007c031857b061a241c0118fd9034724fc3d689431fb214fc38688bf0655018e01181a300c60e1c1e0862b16b90f0633183879fb2) (q (ReplayFast.packedGroup 6 0x7c3ce8297262e4b5c07b81f287d72cb44b58ac51602214c54243bf897e12e44b743b78a9e149c82641f38052005400e80271246251c48187bd125624bc1b284cf0a9e22b20f1c43d07ca00741f182a726760d5486084b10ada079a064c223044a0efc0ae8ce306fe116c21e86dd0e7610ac27582ab0ada0d541e64077803e1e7413983e30052005400e802701921dfc0f983b7086212dc03b81e90b961f5c62584eb0f7a24ac497854f03c50f3600e835703ce0cf613b90c083c7149c18088a50b4101de13983b7079a0f8c21881f301921dfc00f843d0052005400e802700ee1f5c3de83f1189613ac2a1892b125e15b4293854f1ec101de06481f312460e9c13983b7079a240c1f1843500ca10c400f879d087e1f442728077127e24bc49586ed1e36078c46d80c5019a174c48d91af248e0cf434b86950d950ede064827307ce0f8c3f183b687970c441de8dfc876f1dfc21f8015003a0f8c49d8927191202041db8a870d66245c34c902b1ff2102c80343b792761dfc1f2801d07c6242c64a8105125e0fac4be41f381921d0400f879d04e60f9c1f187e30052005400e80270fa61f540f98c89010224ec493893f0f7a1bb431c8c9f0e3a236c2e9825103ba242c543891687470054511809a83e7007c3ea87d306ee03243a0879d04e60f9c1f187e30052005400e8027086a10c41e68065096e24ec49f87bd12060db461888db11ca174c880825103ba242c48b83b91a2e24bc09281e907ad077634c87828193007c1db80c9003e09cc1f383e30fc60f2c4a387bb0f7e18d41f883cd124607a400f879d0052005400e80271276249c49f87bd122e0d9c376863903e607e41d1871f1216241c46d83c70202049c0ee815102ba261448f43cd87c60f321f8c029002a007401383f0879b01f421a43cb8192251c31a801f0f7e1eec0148015003a009c49f89230f7a245c64f898a819309cc00a801d218202bc0648a8701023222064c273079600748608277015e007c0148015004e0f8c14c84350862019425b89470f761efc355832f0776142436582af0cf603246fe82a706b20eb41e683f192461ef40fd8902879b0f345628b2503d62aaa1e6c12512be256c0f5897a875b007c3ce8817103a049c4738e9b07172b541c58ab2819310fc1f383e521fa4d8c064427384e60eb41e5c01f076f1f044a343ad84e6250c00f86bb0f3a0eb41da86570c620f9c1f187e30e820edc774893b126e245c4c68699117a1e0a1dbc273075a0ed41bb801d218209dc70683d6875b198413983770cae197c31883e707c61f8c00f879d0faa1f044a383ad16ae2be45ae8b4d156a2cf426a91c711b644342e9898d0ff21714537854f13d2345c59443ad8c62198432f865704e60ddc00f87d50f82251c3ce874107ce0f8c3f18029002a0074013893b124e24fc49b891f0f7a13541d691c711b644342e9898d0f0a094448b854f1216345c4974273802a007c36083b704e642bc26e435d91fe0c42139c3b7003e1aec360879d0cbe0074491827321823b7c13b90b726c60abc4a1863106ba0f021c5c74307420e2a1e0c93f123e0d9c38f83a11ce2236a139c923076e007c35d86c10f3a195c32f86610c620f9c1f187e30052005400e8027128624ec493893f126e0d741b3871f11b6443409383c1122e09cc1d1898d0c32251c1f587bf125e1ef41dd8c9f121607cc46f43c184ee18d418a8311077a251c1579321123d0eee00f83e507c6043425884b50b624c2a1dbc65f0c620edc12989231286246c11b9195127d0ede11b86570cbe18c41f383e30fc60e9600f879d128624ec49f89371246244c37683670cfe176c38f92210be10d16281807d28e909b600f879d07ce0f8c1a2826d04de0dbc48b893b128e41ac34b91ae87130f8c2198ca9124d08fe00a801d1976020a11dc237047608fc48d92db126d0dbe1f383e304da09bc48b86b112750da625b84f909da24ac49785271fc648bc48580c526e90d761f386eb0dea1bb43078b48868f005400e90f28347144c0d1433f8882465a197c3c529210c5e25b8c7e861b133463e43018f420d1a17fc3e512490bf6045899685630bfc180429f88260fc2128c7a104a10a6613b948285171c043e4426b88ce159a121c3bb267d030620e80c08437082c9ce41338266086a0d1c6e5094105a60c290f882a716ac18b40e582ee29d206ec3cb142627e412189f0819f0f94382848e81970ed44f740c98e1e1a5203cc3e5053d01de1f1845909e1018e1b283e707c60e9414c826d12761f8c487402387ce0f8c57887e31405007e0318023003e05d403b80cb01b9008e031870100ee007c0ba8023087a005401387750e9a05c404d8ebb02fa38a203bc07700c6007c0ba8015004e068a03bc02300ee1df40318707003e05d421e8015004e11bc68a80ed281a151203bc06306ea01e400f81751fb210f403b80c90562033c30f854881933f6403c807700c60a2c19783290c9a19748308015003a0f8c5b28af916ae1ea459e940d09ce021413590f1165101de03c80e51fb22b7456c87a100ee2b2203cc063003e05d407280231fb210f41f383e5004e0f8c064807915b205a4383832921fa05c455080771592151c29583b71e0e054c32e864d139a2af456882fd07e905a6031801f02ea00540138169034703cc27d80ea82d30394064807915b2) (ReplayFast.packedGroup 6 0xf8c3f1828907ca007c03b86c500fa11643e885c70b8216d42568023127e24ec4938639201d008e00f87d10192048449f801f0fa21e741f381dd00462b9425e8ae100f243442458a7f0672062a0eec01f0f3a13142688b23160218e403c848b150a062e062858c8243005400e83e3010225dc4bd89630c7251c2064c0c915ea131c59240c98992136c572407d803e01dc22d807d019212dc0c581210f76327c49941cf862e073c26984cf1671073e25b896f061a25ea0c5c18b1896073c4b583bf12cd073e0e783bf09862c120e7cb1b099e2c020c5c18b039e2c6c26c8b24831725bc4bd84c112d5048621e83e507c612b407dc4b1021a15c2064c07d003e01dc362827301f6048400f807d03160fc43e08377019201dc22d843d003a009c21583d707723b7c1da857102e61f94485418b819201dc22d818b08563d0a0c5c0fb00fa01dc00f86c504e6048600f879d07ce0f8c3f1893b1246240c1bb87d30f820aac0f1893f128e09dc1b687210e82077448b40fb80fa032403b845b003e1afc13983e707c61f8c21e8029002a007401383c907e20484215899901f6312c3dd84eb125a15b41aa8277218207944a389030f7a24ac0c5890a82430f8c7ad8f5d190a3d4207dc01f079209cc03b86c503c60f9c1f187e3055208dc07d893b123624fc12c8253126e18cc1d240fb803e1e741ad87b922262374090407d819201dc22d801f0d8a09cc1f1837d068a01f40f182a9086e433c11b84b706aa051406280fb09f2007c3ce8029002a007401387bd125607cc49f83671a8507ce46d88dd21ce07dc1b440fb803e1e7449f80f71236003c49140f786c248744d740c980ee116c00f86bf0d8a115413983e3087a03241be8345053201f40f18999055210dc11b84b7263a13b427c813501ee1f5c0f4801501f6081c04d81f319fa266a0f9c93f003e1e741b3872111ca22a44c5801f0f3a298c52d89910a5a169207dc43d0ade1e6c36e833b03e603ec56291a1164907ce4e689c51316279207dc01f0f3a03f40f985510b4603ec4538b0f158220ec1b3872083e72b248d08b3881f7007c3ce87b71126225488988a70b462b243dc8a8881ef007c3ce87c1041a084c1d18cfd1376268c4c383b3134d03260f4807708b6007c35f86c508aa09cc1f383e30fc610f400e80c906ee1f4c3e083d303c603dc05785711dd207cc7e880fb165a2c6c2a989d683e70f941f1832e81ef03241bb801f01ee1f0421f843d0eb20f9c00a83e5004e512404d85470dd2411c152412587ca0f8c08684b481ef09cc00f80770d8a03243e981e307a61f041bb845b0d7e1e741f383e30fc610fc0148015024a07cc1188399072e254412482c326820954129829716462cb44b58b1b164a297c3a084d901ee077643281dc852f0f9c1f283e3095a1ba426f8714846301dc00f86bf01920ddc1e981f3024a1f043e9845b0d8a09cc1f383e30fc600a400a83e50dba182411889510726092419782eb16462c9451b8b1f0c660b52124c43d038a15c2118c273003e01dc36280c90fa6078c3e0837703d2116c3ce83e707c61f8c21e8029002a007401382970a9a15b42b881c928922ab404d854701da33f44d589b1136a268c11885270c66092214bc01f01920f4c1ca80770d7e0ddc0f981250f821f4c22d86c504e60f9c1f187e307ca0a5c172832f896a12b41aa894c85cb2c8c5968b1b164a297c58f89d70d3218cc2a9905a852f10fc01482c3003a43041bb843d002a009ca248e890136151c4d3934128aa33f20f9c01d1dd202bc8e8918103e50496139801f00ee1b1406487d303c60f4c3e083770d7e10f400e84930ada049477480af23a207ce0e383cc83c70f9c37586ed0dea18245a44125887a007c06487c1092615b43e9837703d201dc22a83e707c61f8c7e880fb81f6260c2a7896e81f703ec00f879d039e03dc46d88e50ba622a40928b351682298c3a081dc824b007c3ce854f0aa216944f6852b289226ea07dcb610a9e2ce207bc36d0e4103260f4801f00ee1afc22a83e707ca007411180c90fae0eec1e3892f01ee15348c087891dd21ba4375801f0f3a078c0e78125127e1c8447288a90b4624ca07bc077003e1afc0f480c90fae088c1dd892f08b61b1413983e723361b7439f860901ee078c09280fb0dda1bd45a4412586da0d9456a40fb83d2078c0e7801f0f3a03ec090c721127d03ee0e780fb04460eec0f4801f0f3a0f941f188dd11ca226c88081250242019406284370a12123c292876283c7257c4b7897b12aa13044c540f7803e1b141f386bf0446466c36e86090c0207a41f187e304ee18d41978975286e0d6409380f712be25bc4bd895b09824c8a093c6f90dda2a5207bc1e9039e03ec15783ad024203141f2845b07c604940328437190e123c2928455003e1e7407b81270b4a2b220e7c4c909862ce2093c0fb055e07a422d8455003e1e741f283e3075a04940908065018a0aa421b8c87046e123c29280f70b4a2cd459c8b31151218cc8ca40f7803e1e7445388a51076049c390838a819307a403b845b003e1e74139843f087a0f9c1f283e306fe312c3dd854301921d6437486eb0e4e1c1c07b8353039e12c41f5892b0052005400e8027077e251c1db87bc81ef116ca3a8223003e1b1422a843f01ee0a9c99d81e32702508c59082e5122503de032822303d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4141b381270e42236c2e9892f128e0d9c1d3854f03161e1c586869914b5062e2a7882d0f0e278434c89c4827b07a40a58367027a2a345a891a72242382a0a5ca9516c22acc1ad91a710ce4c8209ec1e906ce1bbc09e8b5b1522469c7ea8c5710dd04f637783670c66176c0ae88e3116a4f242f8412f804204f4491812f126504f6007870102950386070813d0297050c499413d9fb204f400787c5127d04f6070814b1fb204f4799414b8e2e052a09ec00f019a00841f880c91a8224cc491879d06ce24ac48d8d430de22374889832d018a06aa093c4b7062e24c409e40e1801e1c04070893f12663f6401087b112450386007870d0e021c2c0668015004e06ac078812701c212dc18b8931027a2ce425c8b24827b13341a14127801e1c3448d40e1801e06ac380893f018a1e7437589af06c225c2066c021001e0054013812707e20894070870b0e1a411c06a8949134626540668e9881c304f40108127044a003c48383e707ca0384374413d92663f640108127044a0fc40078015004e07b43d881f301da01dc3d4800f0296127423789bb162e04f40c541f39fb2003c385814283db0084491418b8a523a720aec6ef0c661c7a0a5c021001e127419541438042248c00787a9093a251a097c7b1127d049e010800f087a00a400a801d004e049c0a891df1dc6248c48387bd03f204bc48d835b146a1bac3858829125504be00783e707ca1c343744127825e049a09fc6c70d861df2097c00f0052005400e8027120e1ef467e81351262048449786251255049e581890682430f941ed40e1887a009c3a6876702e22c0a064c0e10191033e3e683dc81931c2c03cc3e50a82123a03bc701127d008e0fb81208043003c3e6801e801f008c487802300ee008400a801d010601fc27c892b004601dc0108347002a007403f808309fe140c00f800f0fae128c27c843d143e250c064852706324062007c023002a007403b807f01060084276812f028604fc28184ff096e250c00f879d0f82003c09380cf00f210f42b6836b0e42236c46e889b02ba052c54283011539057658d8b4107661f9c4ed414b88ee27ac0a58aab134e0ed4511414ba1ce3f8c18089ed157226ec0ae8b88819f008c00a801d00ee01fc041802109f224aa064c02300ee008400a801d00fe020c27f893280f3008c00a801d00ee01fc04180210a0624fa010c01f0046005400e807700fe020c0328931019e032403c87d1031619740108ceb0dd6052c0f684b9125d07b65078b31151209bc31b824106bd052e0118015003a01dc03f808300f219749b5892a80f301e449f40c980f2008c00a801d00ee020c064865d127d032680780cf003e008c00a801d00ee020c0648230819f008c00a801d00ee020c00f893b07ce0f8c32791f50c4d01e60118015003a01dc041801f019201e448740c987c61b04362843080f30dac06780790e2e007c1e487d706de008c18e8917093e0c6403b80650052009c00a801d0f7a250c03f8931125e130461888e3107a0a5411b8083087a0f94931814b116624ac2a180c8819f1c5c00f8923019e18c43608943003e094c14b8916819f008c00a801d00ee007c38b808307ce0f8c21886bf0c4e0c6400f807706d6250c376879d00ca3c7446d88e30ba620f4067826d0529033e00f8023002a007403b808307c610c4362807900fe08dc12b900f126624c41f284c1061a2c7c459824115090326293900a80f3008c00a801d00ee01fc498801f01060f8c3ea8459172610c4318864f03e6248c00f879d12861bb478e88e3107a0dac0118015003a01dc03f8065125e24dc49d80791e2e472c483891b046e0cda03bc01f047e008c0148015003a009c3ce890f128601dc3e887bb0fa60e1c3de8947124624dc1b186f5019e23ec44d91130e8220ac0648906819f094413b891081931d8c83985251256033c06280e907a2246a03bc023121e250c14b891704e61e7411f8029002a0074013893f06d61bb438f88dd11ca239c44d88a91546094c4918077120e07b448583c3077624bc03c87bd109a1f5c64f81f90a561d8c2d0873f0a9a1e6a03cc79d0dda1c7c4738aa311ba226c1f287bf128e1d041d38c55234e1d8c0fa892b030a240c27a858d1166246a03bc023121e09cc4a1893f00ee24cc3df89470f3a1bb41b5871f0e82237444d87610ec501de011890f047e09cc4a18297122e094c491831f12261e7449f86ed06d61c7c46e889b0aee21343eb8079193e15dc491893f0dda247c03b874307420abc83988df01924c9c49581e907e20d342c942538f3a24fc4a186ed0046243c1b5871f11b6174c0148015003a009c3e087d5128e1ef41288c9f121607dc3fc891f04a6244c3a086ed06d61c7c46e889b164e41cc1d5891b12560c6c4834253802a094a14bc79d0052005400e8027063a248c3e087d50fa6251c3de893f0762327c1b586ed0e42236c2e98251121209de0fb890a84e708fc1f383e30c6208c4644893b0d7e189a129c2b70e22325a11fc01f0d821b1464442318046243c31b8c9d070e24da0fbc54d0a9e0494497407d84ba01f20f9c023121d078e10c908c81ef1bcc07b41dd876a0e5a0c5c703002a0074041807f047e1964675414b921e246c12089368243154c48540c9803a0d7203ec3e7029501e615b911a80ef007c3ce83c11245008e4a1827307ce) (ReplayFast.packedGroup 6 0xdaa1b6c6c11b6d0dae9438faa86bf3ccc22a83dd06be0d9c07f85d52882300c2cd938486cf39dc2048e81253e220485192871cd90d7e1af8da081ff00ec045915b119a0144538830f216e0d3413e80ff00fd0d7e1af8f3286c727cc538915d264e07821b0c08b04d90cde34588fc83473e2c7cb8ea906c24b12011cf3303460cdc1b186c10046225c6db40238d82103414a80c91122220c011845686c70d8c170924d1b410d8e799840d009a0a541b5835c866f0b848c48f910d823aa47cb88971b1e1034026836283473ccc7bc81a3066e0db41b385890d8240821b3cfd70b7a1b0473e8367080e3ec46db82f5007601448478bea86cf0d9c22b436d9e661034026836d06ba16240938fae86db512c448888308ae1624812433783463ccc1af833706d7167c2c49026866f3f5c1b38457080e3f641e7836b066e2104851884711920db473d8973165d0db6533924d05120b2c193436b9b6a36641b4c2f5250e211459743679102428c19bd287066e36621afc40d009a0d7a0d1c1a30d823f4a0d1c1a306cb1dc424141a38a22022c12481a31f010d8e85c8361a2e64d1a1afc35d0b3e3edc093903286bb48b4a25410b8076042c73f435b809e51aa1acc0bb04af1bfc12b43478066356a1a2c28d24690d0e9f88f0a86730c1c1614337912e3e7c9438fd6865f11247e7432d84de148a007c00f175d0cae007899c863b003c298431b801e35da18cc00f10310c5e007938a821f003c08740ff801e03fa17ec00f05f90c360078e048603003c89242ed801e3a1a172c00f07f50b5600794468593003c86442a5801e4ff20f8c00f03e10a660078eec852f003c89c40d7801e035a14ac00f08f509de0078a3084e7003c8b3426f801e1d22136c00f233d096600791c084af003c8944255801e458a129c00f21310946007895c8497003c1254249801e111a069c00f01a500ae007802a847f0f1c2b480cc8477013c93a423180364bfa0fbc2fb274d07d66238e9083e74bdc97c8767128215120f6c88110fe428c83f9095001242720f2c3c305da0c520e7d479058d06a6007924b22ba014401d89f30162022c04e93fd03c20d3c08186b527f5062e3ab839a82bb003c926808b0a22487c538414b813a3d2a0a1d091113104f6288918a825f0b447a5412785ea0a34166883e824b06340b54121801e234a082c7a30f4e30ca071d177290d03864fe8f7303c90376007914f27fa2512066c00f15b6517c3cb40c9881a425a03ec41908ad01e600780910b52111c439915280ef0b647bc407588923eb2031c4531c6d00a69438f28804f112480540238b124082010c4492031007e1a78a8e803b176490340158dda0d9c8a3871e801f007c00a87cb001d005601089230052005400e80270f7a008c00781430f6201da011cfd9001e008c3b3876d1469008e007801500ea42bc04d8021087a00a41f2801d004e0f8c49187bd0d223164513893f193e1e743da80791236008c4d7874d17f2482c46d8bfb121615c448b90e712563f8c031892f1206419c832407980ea003c00a809b215e289c3da89470042248c62c893f0f3a1a440148027003a1ef43868d4103161dec481892b0e7e04f478d4075825e3f6407080cd001e0f9c1f187c50f6a07b403a87e300f20084007843d07ca00740118bf9044615c40648105127e251c485892b03e624ba011c029002a007401387bd127e327c4a3891f0046246c60789ae80f30084007870d1a8234640c5822304b22fe40148015003a009c3de893f128e247c011892b126e24ec3778633182101d603e81ed025e3f6400780e1019a008421f83e70052005400e80790e1a35040c5822300fe2fe4163807504ca1a3430486c70caa049a03ac00f0e1a3f643da87c507ce0f940ae87650dd201d439f8a4713e2293c51d8a3f027a3e8203cc07d001e0f9c014801504c201e406e8709029501e606680e1025e07b403e8079024200a400a82611fb2003c3da87c5004210fc1f2801d0352038c12486dd0ed604946718223039e0b0c24f81051c66291c5278a33138228dc0f9c3671059073e1cb8075077a2aea071c0cd01c204bc03e8079024200a400a82611fb2003c3da87c5003a0f8c0d48249024a314436086c501c5049606681a901c210f40138cab02e6073c09285091f15048603e812f1fb20384066800f087e00a400a802707c60634078938721aa04d409881f301f3116c363843680f33f6400787c500421c2c03c80c9024203141c184b701f105761f3814b8d1a183a07cc93f1226246c487823b01ed01f60f6812f1fb2003c3da87c501c207a406683e7002a007434882ef05d608dc15780f90e1241e403e825518a218c436386550296020c1b381f302ba01e409080c5096e1c9446e911323ce246a0f9ccab026a0e220aec12f1fb20384093cb0b071103e600780cd0d220bbc17581ed025e3f643da87c5087e00a400a812701f2099c628877b05921cfc24f818b127e0d9c49981f302ba04f44a341f396a2284c584813d1971062e074807882bb3e840ae8a16827b0e9c46d85d300461e12093c00f0d220bbc11b812f1fb21f141f383e30fc652140938b3916622a2459a86331621049e007948507ce0f8c3f180cd0d220bac15782ef046e07b40978fd90f6a1f140708021027a1d346718c512416182c11186eb127e00741f2843d0ae2)) (q (ReplayFast.packedGroup 6 0x8c005838b01ba0b2402681619cb639dc73d8ded1ad10136005832f01ba0b2401181970a2e4ccc6b48e6b009a3a0c1d08e7a81bb008c19140c9832e145c7c1808b0b5a2314a0781c502c21da40b780dd03ba15cc271821e80470cbc0058197276641f433d83e9019209c401d885d258e4acc01182cb25323ed411d828f1f2909c606493b3065e002c0cb907d02b209c41ad8f7884e33ed47ba899f1b310326197800b2766013c16480c910ba3ccc1cd8fd081934ecc005832f0592065c83e804f0a2e0564138839b01923e0c7994271809e0b0a064c04f04e236640648f7482b3065c0ac42c39f5e39644048891058509c672c880920fe224443f84570b0e09c2161cdb528963e3a138cdbd28963e5a114c80d05e6506a0dec19724dd05868ed85ad038a470c084911b0ae5046e1168b371bfa05841c880fd8056031e02a83148017112c005407d8c6210d4154836e801706dc03e800b00ca11541f480c7052618c415483a680fb3be4005832f00fa03f408d81b7813a3f5208dcf33023606dc7ea8897052a36d20dbc5890762447a08dce6f06be3e7c1f480c71b4249340d482cb1ef223447eb40fd80fa002c19780fd0716027476840fd871635cc01d8e5b01fa316c76840fda49a0b2c1f480c707163ad417381a91d522344769407d80163ccc85681af100e20846b7838b1d75002e225800b1e1a002c197885d011603f408d8d7d009a0a4c01890b300da3c3c44886b7054a220c7888f090b0e01f207ec32f033a03f40acc2e1013d03f607e832f033a41f400581591dde0e1c7794159865e067483e800b10ba0e2c7458e950d6a0efa07ec32f001621746be400b9faa1154197885d001618c41f48435033a41f415480fd00160cbc0ce845510ba18c41f484350c6241f41548d8d177d046e197885d0c62067483e82a908aa0fa421a838b1ae603f61498bbe80170cbc0ce800b007341f47ea400b9faa0eec197885d08aa0fa40058a09241a0b8401c8da11ef201341c38faf0d8203261ae85871f6d00e621a8f9105522efc1468da880170eec197819d10ba00e4959866d05c2004c16182f1001639ac6b48e7d051a013406486b50d821fd47408e830b32228434e88f706b9002e19782e1033a4acc009866d058e0e1416182f1005a0abc05b885d009e421440388091042002c448886111c20fbc13885dd02b203f40db8da101920c14114811b069100e61dd80b7065e21740de8e6d007239aa0dec3a5077602dc197885d009e0d9c72c8807101222441d68d8f006206f403643679eea3ed41b38d98874b0eec197885d01160e947368e6b016e217401cc039191635a21d2c2a5074a3e447ba8e5920fe3e3c43f86c107463e5a1d2c04f016e00e41d280391f5e0edc6cc43bb865e06741c583bb20fa3b421ddc38b1da20cbc906885d07160b841dd8ea9077f3ad46b980c90fde428c9438ed287771ad476143b7851a51a21dad0ad035e1f821d9ceff0fe90ec64428456875b00e48bc43ab8076069404d43a7886a2efa0fac04f03e90e9672c82270fbd0e8e2c384568743161c1ae439ba1f616249774393833e01049598d98871723341974389a6ba23e469743878062089c14687d9016e3be21c1c2e10cda4244a22437785b23f521b7cbbf052636321b6cf79169e36821b5c51b04910d9e4cf8363824e39b20aac82102a90d1e04e93b28647112c73f423984ca098c64c822f08de18bc332840708ad080e28d86710491068e360906082870274814410b9c52031e19781430896042c0638f3303463f34a1283232041068e08580c71e6608e47e9820306460d1c35a81a31cfd0c8e35a90228407404435a900e8217112c063810b1e66080c045826d0ce60a94191835fa63636e2191c4090b360daa101c08b054a4042085c08b054a3e4a063c44b1e66042c46680c71da23e4c027820320464df440388091042224488f93f51e1a492c6dc42038072022c288826d0b4e09dc33786711f662504113918f1ada3c32063c04f01160a947bc83230d6a40849be8807101620cc35b81b30b123aec063820180763682063c039288208041018175018e4acc23e432381160a9420680330d6a408448c81171d9d042e191835f1b724a34085435f8d6a39f40d48db6864708e47ea8f330d6a022c15290210b120db211ec5e9162908e67c886b51f25050e2258fd500470cbc0118f3302863f5c0278fcd0b361024a0241438046050c7bc8fd31e663f5c360835f05c246246d0803b2516510417b909f101a166419183251d763be411e82391ad90d7e7eb804f01460c444b99085101a22841af859f165e0f74a208d210b4e3f421afcfb7059a426a0a1c0231e660d7c206804f0146512c3f6907f210a0bc40a1897286bf10347ca804f213e2334404916d1d51068e0d182e7202236e4466924b02ba3b44786881f2045068e9268db880473f54799802306be0b840d183630d820d9c1b6924d1b6d0db6206836ba45a03221b3c59b0b120a5482843639e6611541b183670b3610241709189112e051c6b98433052a04642ea8c3e86cf225c6d8436385c24624799845500ca1034026814706c6166c08f8433187e0a542ea43639e6640542cf835c834746247c886c10ac23e2c204804d03450d7e0118f331ef20d7c1b5836d06ce492c07f836286d73ccc20680330db6404c06487ef2146) (ReplayFast.packedGroup 6 0x13d638590d889e307bc4ec44ef877a0e52255c999216d0efe32d84af0a3e05b21cbc2fb165d0e561cb875507290eae28e8256870f06b484341d798ee12ac213925700ae18841c381d70bc9046e028808d112e45248ad8a7121020eac18790b7159609f406940fd85c641f4045803f166e08b408d83a3079606941df80fc893302dc8ec88230931139e1678f9e89cb11842a144e3a04a160480944e1851e45aa26ec15523e1134e3e591f287eb0fd482544d18da20554367419183223a4a262cced20c241c485e921687e30fc4a0f44bd87964a6a1ddc3ff21760eea256c40f169506260c48fce830306047e743ef87de44c2251c44d08f1128643e880f0155127e24a8826893b00ec9b24497822e125a0f9c5bd03e5125e08f8ec8891f3e1c73989651ff112260cb8517231e151c3b6938d23bd120e802924927850d167948f75068a3eaa23dc50f08f6143223eca4118f511ee230810e88f3002c71b447788ce11a40b8446b831a08721bbc04b051a0ddc1d742398472092222fc34d0629091614785ed04890a8e15184b284e3045c0724235852608d4a0840d184e203421d9c293076649ea223c80515e510fe4fe9206887b40842f68f8e886b109ca2644338c2620da218c03b084e235a217c2931765103692f87930ea20922205c5870f02156a204c00b22e90fee17b804b24b50fe6300891d28f50fd694991dc87e3066c2df9075026a0ccc1d643ef966e0e8e1e58ee8872b0e8c1ca808f04910fae2d8932c80f3144403c40158f5a00521f3c2cd11a10f0622083c0839f11040e7406f882201ba19cc673067108fe04582510d7e1aac11f80b287cb055477243c38f3a2bba037c03100dd08ee36a946283cf0c6c0f3415582aa027411d83c3275d0f8e3ab846b0dd10b161628c16821f043c25a43c38786022c8bf43db8a8631cc3bc43c382aa0f0c9e7866715ee48ac28a851311964aac8bf41b1836239ec7a381af1e1106c60f78e65036239821e9cad70f421eac68341eb83d62f2a1e8caaf26e640f43d88c34879b2e5c5c887af17150f0e0aa809d06cd0f060c5875725cd0efe06c8011261107ae0f58bcc8777500c01541eb977607ac5de43b79fb20ec696a810520a630121d6c21d20ee08920dacbcd036a2f2a1d3cad7181633d21b6c3c701990b1660a879f183109361268b9685233f640abd37325a905567e5823b1f921ad47bc81571b420a447e9841902aa022c88a8667065e4b4c1628f9f254e39ba162c51507350a460ab82a90522101c1b6429182aa0b1402e815705523f4c14883a521822ed45df868f0d5210ec1a084eb08090e961668f9e87471d5c1cb43a1822e012c888439b85c2504a0d4c1a919b10db6a308bbf08323f4a1aec05d26564ffa04cc0410326026211aca050ff905560aa8fca835333dc3d18cf882ab4eb40aa815727a905561ae86b5089a06a411a81551c5e113463a80331c820a446ef94691bf108d6670844d02aa518435b8e470746221c2cc832105e246c20d4c4191c8105562268e2f02ae0aa4a30890d02a9055e7e5815700a208ec1cd83a1035227cc53886b505da08d47bd81bb06d90e869d6839b82ae08ec8be86b5035208d40cc924d05964f6c0108a7105e200ec14783210b32221c1cd84491fb64d94805439b882a4a7a1c5c8ed015d0db613591ff238a10120abcfcb1cde0db48be836b065e3ccc04582a518ea015c0ab840707fe124c77c8fd1035e16241c588271146203c0548ebb05e6067c30b8f9e82af022c152803b18ea3be40d7839b110221fc410907f21fe02a400382f302ae05d49598f9e87374d1c22b85890d6e409a013c415004d0e2e0d985890ab106ee02b81ba870f00f415643858bca10121b7c3dd19810db611d8fc886d745fc42e832f1f950d9e8be8c6686bf09ac202435d8476460a186c30d054d06a642e81a886b7217471c434987ba2e8a0f7c1b303dd0cee9498558864706cc9d8880a860b0f745de42dd8382049211ad305046a0bb2161c0350306397c87d422984524222156c08f017600aa138c8151bcd08ee35c800b1f9508d6046805114e227cc01d90810612057c0d28f9d038e08d411cc02b08d6030a10fd4611b5d07d618b8ba883bb10bc39785bd269d05be47f90c082c3121c8994159811e145c1244155854a38fa0a1c0112431042e335836a81bb119c25640c9940204f40d68493055a42aa03ec51704ed013628a8248807302dc0fa400b889a002c71440238a26150a005c00b0816101c197809307d201f442e810b0896008c73780512106050a011c44b065e002c20583e9012601f442e810b1e6601341c5803902ea065c064802320fe21fc7e9885d1e6600ec1508fd50d820b8c3018fd90b3e08e2064c0a3019240ac8148ecf1e16427c6fe81af016e201c1c28154819308b416e803b054209945068605067631c41a58315269a0e64160407d801610346d0404d8016102c9d986b51fa5008e8568e591de5002e197800b24960cbc005819724de0134011832f0016065c28b809308aa0fa403e80c9021618c4367876f0a8e15dc22b888311220db2064c32f0a2e0e2c04583e902fe0564064824901ba16fc0b040dd832e145c2a3868b134a477a03ec00b012611541f480dd02fe01f4085404d865e002c0cb804d20fa4eca026c32f0016492c197800b0a2e013417693b2809b))) (q (q (ReplayFast.packedGroup 6 0x4022053c0071fd9002e17d84ac800f11340938007001638a421884a28017100422680a72766049c003800b1c520d1c44b849d09c6038e7c382271f4d029e22680e3068e029a071c1272766029c44b8f791fa602a61138f9e814f38bc05383471c51029e0058455024e0dac9d981551c52022c01d800701fe225c92583851f91001e73793b3065e1134003407583461992013c3cf0451001e9d98075013a049c03a8007086a11e2003c16d000d00861788b3712e5001e22680e3004210240518455276605540f6802710fe41fc00393dd01fa02644b984030151001e20480271c5e03f40034027882a009c22b4007814611549d9815512e6102443f907f014e000400388810fe23f3c75d81691f9910560f4859513a103f69d98075081207a409380a308aa055407e40e39fa607b420a845501c6134220ac409024e01d401f928b1f9a166c20a84570af6100e0d78ef881c710240f480a301c6275420141ed881207a403a93b305960b8c16f856303da387a204c44d0811109659b8f288813049c22a836b00ea4ecc04e8e06880711549d98155052a16ac188897317d501d603a8401a7660cbe22a81551fad01d603a816d8ab2049c0b684a3084a100c7e8416d824e455c251407582da173c1978409024e015c22484270802184c45c80748893112480c82271f590cbe09393b3112e38bc0b6c44d0ab207a40518455276605540938f7909461594213832f0ace05b42c0831112e6161c1ee94410baa34822c3c6c1276516060b693b303d2115417091990d8206c40ef83dd28821754665416d83d2166c0b64567880638fa197c12700ae109c9d98511052a31dc20085e51c52022c01d824900561a1c19745659fa6159c25185652766038c2c084571102428c2c382cb05c221b47cf458783d2028c8cc81b10af516062038415080640322bdc87f20fe4562071c1e90ac6038c71f45678aca028c22a93b302aa0a54188897308aa13442d58bea8acb07a49d9859b02da403c14a82271f55158e4ea887b1c751566799812708aa0daa2a8c1af22b115262d991d4895f145c257424590720912271c00b1fe912be0cb85468947002c7e4415d9ff2013c74040ff82ba03fa22fc051015e076c86090b727560c3a225c5170241108e0d7916a882f40dc7dc82271f31100e2c48127290e06cc17b880d1016228444f869b08061562113c28f044d102ea018b5e824f112c09343e5833a02820a9c06716cd049e00581531b5a054c0058ff70016054c22a81551ff2102c1f281530016049c04e8f86824f002c0938fa70cda0b848c48ec506c23fcc9068f3322324664781440b82a6128a1f2c15308110e9628e8248871b1ab41244363845a0b7c33686950ee22caa113c227059a4fe20a9c1531b410d76993838a868b0a4c25742d585ee0bcc7e2420597da2fc43198bee83cf079c08f811d1d45079e76d81171eb9054e7ea8153013a45f20b6d00d0b123d0a0a9c2d502a605b40f38fb31f2639fc1798204866f0a341c641e788aa05544b981e71cd63e5402580a71012224419b94611f220ebc46a82cb24ce13fa19bc1e71cd611540aa8f952282184c0258973014e41fc43f83370d82158a19bc3371f16108c6ae433788aa055420b929f0b9e154479141e783ce11540aa89731d023ed4102c04b1acd079e14681271cda0e9493c416d88aa05b40aa8e4282db4eb414685f9277249e41b1415385aa054c1f28fd51ef211540aa82a903ce05b481541e788aa055415481271f6205b60b6845502aa518402e8337074a4d145da84050d1e13ac1a0416d88aa10ec9a2415385aa0f947ea845502aa054c14d912c82a73de40a9845502aa0a340f3841702da11540aa81e7082e049c7d7858108ae1b042058fb683cf3eac093901282db138c913811d023e3b4c0cc8f4c82a711540aa80a30daa45441a281e71f2a3e2c79182f5082e047c224859b253e3e34443888906c214441ae8599106a054c7cb85491d524b3c98f83cf059606b410289a502da05dc77741e7851a049c0f392351e990f9616a8e4308aa05541f244199666150a1f2d3b9275a049c2268e1e865f4624945940285ab3f548be845502aa0b8416a9267065e010c1168b3707970e8c1e5845f1e5d0cbe197841908aa0b8433683e525b24664a094419865e1062257c031111d106622a82e124ce055420c84ae865f0cbc22a8155052a1b047eb8e6f1fa2156c7ec45639cd63e3c7ca85619f2e156e3c083fa895f13fc2e7828d089239e4447901c85ab0b548be4419883200820f3ce8122a2404a094c61d1ac6371c25740258b7e066c8708485026a507c022899301da087447880250772079a092c1c1024a06341c88128826702bc006813280c30b84336801b00c20b1c8458dda8aa3022c28882490cd2042c0ce85ad1f06154419f435d82aa1b0414d835c85ab0b5446c43eb83aa23621acc517032a0d6219bc8d905aa0a6a0a9c19f066e462209ec19d118a503c3858511011609b41958a4d027a0fac0a9438580ba23641c5810d070a0c6a09ec08b04da19bc0ce940f0b5a23148a9832b095204f22a8c4a922a515260ba94410409150611682df1bfa04840e783911d6114c6046851125c20a5c239452d838635f2295c08b04da080c2d3866f1282463a294c117023e3ab2287c1af221e44ea27fc03300623aa227dc5a722e1) (ReplayFast.packedGroup 6 0x15ec6b98ea913121b0c768457b896e1494016856f068a15ec08e843b0d8612b22bdc4b70a4a00b42b78431068a114c3618db88adf10c41ad84470ac610222b3c6c3291510c625b8525005a0d14218862d0acb1b0c1c9443186d624a21a2c4b70a4a00b421883451f2215946bc82d7240649e22b2cda90ac7047421d4345886212dc292802d068a35cc2acc02f09c7106c26bd461111d0d161a284311b410d1620d834489a3106c44744cb88a63762256c4531f2512a62298d9688633ccc218840188023f4a218d2c906d5105e2578f908727114c7a5433780d638a40398393082e3e2c17b918905960cdc6d044179efa3afc6d2811708750e4e0378243086101ce0358e29072601ca0bbc177082d01ce7bc80731b4110ee019804b051a3ae220bc11f227a105c408442383622da220bc4cb0a1d0e4e0378455048710b4926924b247e0b2c17b81e9036245a4363944080df01bc038ce6f1fa6090c7e680711b41090e021808b0d2e0e4c1218fd31f9a1006a2d8fc88727027420041fd83fa45621c7c585106101be737838f00de3e441c98dcb00960a344c4803319de415440388092146224494380691f7e045c17091891db10e4e0398db680df01bc2548f8b051e089c6d88fab009600cc67782e110124624448849700d101be1548423082e0a3c037822703d236641c9829505fa051c6b98db50a2e04640d981df1871108e20b800100de36e220bcd8f00df047ca308cef083601ba003c2a9000e10ec5df8c6519690e3e04586970076108c22a924d2496090c62d82cb071e3e4420b8807213e45640d78f12882f428c9438fb0871f12b426882f7051e0e3c20b44d185ee516c147822722d606bc77a44ad895e3e2a211c03b01161a5c256924d2496090c16584231fc212a62548f8a88473f4c25782f700020a3ca2d8422895f516c7c344ad84520d6c254c0011fa9128e20d913c8847108c78a44a18366521c88291cc893b0bdc99b948689330bdc1a8d09f227e4e7a004c1b3001109ee210805724b24e440f486970b5212a413d835105ee298426584d709aa29644a9936b14d511a61f0802b05ca11a413d43518d2e43a417b8a5684f716a428883e104924f842f1834d06a209ec8a991e901a64e3a247ce37081e39020d1c1a31c6d00260d78e0280030a3c16c800900020eba23cd1431bf1002614782f705b2002222bd45b1c8111262d48bc8877350ac8344243a722496421090bb247e0b9210fc40f24d1068e20794771c3d049e6f78e3f104e37e2039c04b19de047c019828d1d6d01c620d8cef023e5172037c073101101ae7e7802d805a3cca029c5a915ce0cac5e440399e7e3a6424c8f46805b00b42038a5108a900b601c80531c5201c4361920d05961a5c0ce8127044249bc0cc802d1ad239ac14686971cb639ec2478e7700de3bc2016d20d0596067404d802d0b860bdc0d1804b19de2024448806b0226087411281ad079245a20d1c2f70d2e0674093809b002208842e1821f230e12bc8c7874d0345087e6d68db11b6a35f48ec81b90941068e38586c70ee901c60cc844903460674937899f00e2109c1dc41c9839215ba093c2210a221b1c361821f024d022617b804f213e496c404877f10c2484c2b6406f90fa02240374221883e294210fc5c326da28e41218220800f001c10f4455800e3f2a226c007200111260038e74888f001c7634431800e3ff220ac007200d100e0038f048773001c7cd435b800e3e22038c0071d55014e316800706b500e601c8f450072406401c805300e236cc20d900a848b104c6d9407180a600e41228e3d1fca1a5c0cc83cb1fe2103c80540538072014c71e9019033239e46d988f5068a267c16590cd1d5d014e01c9019048a014c34b8199079600e47f88039253239e2029ce3d007309140298e0700e200e47a48d8508363d0a01cc4072102492c466923f02ea3b9c4c083b91eaa39a475080391ed50ee6466898104633cd42078f3680e33cec0388e070462462473282cb11ea3612118ce651b0a0d1474c40719e92381c46689811e7e4a647324053848a014c927819d24de21740388f911cfa267c6db407190ba48341658da111ea39ba029c24508063904038805300ab10c471d4053880e066c2e190df0262286c043821d00aa014c82c83b9262d01c66ef82f70462066c2e18d6119de0a4c40688090b3222441928071079248e2118c19b0b864b2486f8131079208740d683b91bbe04c401e82f7253245648b4880d059616641928289051e29f468282311c31100e2018e3b1c821054218c41b1ac1105620a8de51be6393c6b284278096111c67744159bbe37bc1a28d6087eb160c1fa44039c8209142018e3b2592103c71b44039bbe4b2420192991c91100e964945b1c6d09160038fff065e09140cc8168848b001c0b4885d048a3b5c742903f1b9233bc0258809112232d45794245833a1a5c20180071cea001c42e8c63048910260038dae848b001c42e821f0346223c4cf80311d5500261d78321001209144244403a0fa1b2a200c6970d950f2e045803b00ae1084a1183ba870b001c7ff4347811e145c95692d0865f001c7a04229800e400a0f6c0071f51072651c856c8347001c42e8dae82db00fc59b822d05be0f2a0b4c0071c71049e2d48511250215b40e482f90962494c89340ff9e86217471d40fd800e)) (q (ReplayFast.packedGroup 6 0x201c40590a3113e4a1c70f80910cda098471f86c50492391c28e830084c306cc96041d785ee4e44249845104c238fc36281d70677391c180cdf905030f3c482426183660ceca4341ed812219b491541bf800631aa0bbcfd50336000c063c44f1b42031c840416d833e4202070c9fb225602ec0ca839100f20382001c00100063cca095c41108363d52038c44f1ed900862278f26800700840f6842702da05dc83e82e30006031c75d4003823e000c0df8eba80431154051841b03da05b40bb8021025612dc3618070818f067c7e7402182da07b40bb82e319de202c419811f08aa012c0328001096e16440638021037f026477c4177823e10ec7bc416d896e11540f68cef101a16640b6945304c20bdc0518fcf00e206fc77c81771d7506fe02181bf2515098617b84b701463f3c0389189037f0b2c96794428043051c29284b70916164475d8185222211c49ac8021188505b608f843b02da3e4c0df93bc83db05b471441bf896e028c292807282f7113c7a5416d800200bc22a816d0726132c0df416d823e05ec08f816d08aa101c20d923f08a633bc4058fd510661b0c81081b326aa1b14816416d800205b465041bf8d863d220b6c11f02da05ee17b8c9282db106c9b0837708a204ae3619018818f05ec287402d96e611645bc4021a8a23f62000c02108a204ac000809d1c51002e02280910cda0b7c6fe8b37045a0fbc1de83a30bfe181c18a8261069a0a0418083e30491000634b80a3025600b40f48001038a0c4400580650d860aa403ac2f70ab1002e0958075013a358403a812b005a02740b680a300161a5c25b81bf0d86031c0d1416d80ea002c71f8d61004215e429284b70146122ca17812b005a002c34b816d06220bdc52c8d230b9a103472387811a4901d603a8da10d2e028c01681e9000206641dc942300423f2475d889d1df1071633682e12122027c6ed82c70d86063ca16839903874b641c14075825607a40518001001601d434b80a303d2000400581990042149425b848b06223b344b9926480eb0b849268db4805b04ac03a843103d2028c0168199038901d604e8168804304ac03a86c3096e07a4051806b080201d40f68347068a1a5c051812b03d2024c0008021079600bc850880910c23bc42658ff50d8a070c81683f51e150f2e34b80a3025607a40498001004236dc362945b1b7a36b41fa852c868f01d409586c3014604ac0f484b700d6100403a81ed068a170c6d0802f09963b3c79c83471e150d166d984d1203107b603a840103d2028c25b806b0256002c6da802f09960f2a03ac40103d2028c25b806b01260004095800b070a1134204802f09b2428440488611de2029c265822900ea111c0e186c108060fd407e407583d2028c0498001025600bc26582290c06002c22684d921422024448880d1142012c25b811d068a01a420382890d8203f447983970c2607b403a82df04c5136617882fb166e07b2063c66d05be37f459b822d216a0ef40638a7c880304ac1b586c30d2e12dc051800b03d201ac049800106d606fc2004435a8b63f4a1e5c6c320410ee632883ca837f00fc21a81be82573f54227812a837f108402b939124b2464c1dc8080825707a405184b708a601aa005c1e901461a5c25b800b0256024c045806b09b211542db926d037e042c04e86c5242a1b0c17b839b0622138a2acd461176d138e7ec93eb0b1e334a1cdc66d07350716223856306b506fe0cc85b7038a14740c781bf287113667ea812b014612dc0f48093089e01aa12ac0910cda09541d284cc825704ac22a86c30337522c714412b9c5204ac01784cb1fa504ae6d0800b83d2028c25b812b012601ac005809d28a5002e0f480a302560dac936842d080e00ec25b85b723ae024c035844f1faa316c3628fd30336002c1138f8683373dd47d3819b1f6d133616f9464898b147c91b44c18d720552221c08d011e06c217cc7d7052104ae714800106d616dc22182f9025512b680c945b1fe10be6256836a82570dac2db82f7007e12dc34b845309c61b14262855906222fc45f584d9098213345b78be917ce04ac17c4559812208b43368b3705be042c17f83a31919138e814945b1fed068e0d18e4089a300bc265c29309a112be1328e8d04d110ce22884531ec9015630a8646800300b400080551c52114422986c32035015602a8e2908a2087e17b90191f1a0a3ca2d82d71fe20c84219925880ab015422890190ab236ca02ac4b71c2e39046b08055133d066e147821f0c2a066a256c42124d912a63c08cf886ef1144229901a868b0474649421d8a0a391a0cdc7190c8d00b61b380018ade00040cd84b70a4a1594016419b8d8612dc292802d03360ddc256407995ce120403c419b8d8618b487640018ade0d1425b8525005a00047a4855907263c8c20b803d096e1a5c16b828f044e516c1d78f291e7e0124048939124b2108423440018ade0d1425b8525005a00040cd82d728c249e20cdc02f09c63e42000c001043a066c20bcdb705ae0bdc14782271b3245ac14a81211b6a145c0dc8d7c843b3e446c79389095d000620b819b099600046dc419b8b86066c09890df043a0f240d682f705ae45a220bc4a92712105a2b7c4b70a4a00b42b789288af706b44fd81ee8adf12dc292802d0862012c1ad82d7051a0eba218c36b08110d161a284310ade) (q (ReplayFast.packedGroup 6 0x2bfa004c009018e368408c8007096e028c84086bd1faa067c0c98091029e077c0df843d03622eb20dfc585036606fa063c0091faa4f241778e330232001c051817703be525c2c281b3198a1704a20836e80133f5400380c7001100762278fce80134f1422780090486046425b93910cb6233c05a82eb003a046411a800680134f24003811902ee087c35e80a303be114c00481d6846b05dc11a4243a792001c0bb80a303be0abc17582d11a9e06bc5ce42358146077c35f944107ba06c466040918122116a10fc11908a616742c286bf1cad075e2478ba5037f11645d5414997a62f641cf8bde82330464241412996e2300425f8bfe824f0bac05a8bd2823347c4031c8cd000d00b61689274800f3aec0038fd4803b114c711400788aa001c08c84b7091600740318147277604646d9802d0b3a0522016c02d0247106c35e901880c7001c25b848b0d7a260435f83dd00c611c4a208bfe80c740647f8901f081e0f3c2ce8813180500769e480079faa115435e8006801716a428886af0fd64a02003c1190016115400e84b7028e018c003851104ee03247798fb109463662064c08b04da051c17986a516dd02fe57384f50891001e04586bd000d018e08c80a300c612dc0518197019202fc6d08fd11bda3f22064c51704ee04640648faf1b323ec42c2841b005903261798fd305a20ecc6d0401d88aa12dc00581470232240400e85110b521af435f826d04ee2de4352859d16de0bcc7138fc71b3e060c16d8234803b002c05184b7028e046400e806383be108a00ec00b096e051c08c851704ee02d41758b6c80173f5405180c9080e115435f800b249648fc1ee81df036251045d1400b8192115408c80a300161af400e806281c716a42888a8b2501018e229848e803b16a435e86bf096e496407186a704da094c940801d0bb225b439e84d512f1002e08c80c908aa002c35e8063081e013c24781232041002e35f84b72722196c24980a30016077c0d8812704ee233c2898e1520c60bbc61d4127824e409c1598fae824f1614229812682470b6c16140c9823212dc05184550192022c8408981249605d4091826d0d7e1a8c1ee9441250200745b84123814606c40949161024616740cac6bf204d04a67f9838f1e05032622a8119096e028c094819500c6009e2888277016a013c06484531c3e009c7234195a4b21084071826d04a61a9c4b0801d250104a622a8119096e028c094806322c2525a094c4212722496400581df0362273c61e90630d42144c915400ba4b2023c28b86a12455001e2888277096e065c00385a90015001e9378006817f107c0948d63017e11dc9bb83be82ef145c0ca80bb04ee095a0a4c6bf203d048e88790aa81c71a8492c40918d7e1742039cf3f09323d22001c3931c0d000600180011e65002e2448052800712dc05180e30126048c0018525013a01ca001c0010006002c22a80e3024605dc08c82f70d2e028c0a489810d86024425641779ae626049268ec505c60b8475483f71d69048e0718455096e028c091806f0486000c6d0412385ee038c22a800b0006000434b80a3024604640a48981249a0b2c04884ad1fe21b1c6a583cf203d052608c8697012236ca091c00b0245038e22a800b0006000434b84b70146066c71482f701c6052408c8183094205dc0eb82950b520c44361821f037e11540cd8e2901c605240c181d70d860a54a2d8286843f108491f41d7814612dc34b80010006002c22a819b1c520bdc07181490232060c2508177006a1b0c810945b1fe649649c886130cb6075c7d782cf25f6200c04b41d7814607b446785171f1e06c40d1c2d709c105de0a38db516de0a54188414980163aea071cfcf0016000434b80a305ee038c08c809081c7002c6344091896e1494238848b17ce2dd49c7831506a60d2c0a4400b896e028c00581d7012201bc7e7409182ee1154005809105ee000c0008697014616446d0924d05c20c445f585b528824a72070c193017624f41d5409182ee002c001800105ee1a5c0518da1249a42041708193062206c40ef8b9e801705dc22a82f70d2e028c04881d701c2002c18880e3095a068c21a85a9037f1b147fa84b71ff60f3c2ce87191a42430c69341a383ae068ca2d909f064640820d1c0e3037e3fca071c69708aa098401e809103ae496402b827b0c260f8415691431e0d0386130803d02ee115404881d71c52000410f827b01c2068c14a80e328b63e441fb8fb081c7038c7fa427b84c200f422a81d705ee000434b84b724b2108402b939108d243a413d8443168e270a130c17708aa02440eb80a31c520bdc00180010d2e36cc20b8d8f00160c443628dbd079e4a720ebc4550d8605da0dfc1b3290e202c44f92c11f91038605180911c52115400081b3290e201c40587fb113e03840df92c11f0d06fea43880b113e06cc79092c11f4d03860df8f8d1f0e03849898eee837f00dc16b809702f24b0478180e11fe1068e0518ff3202e3e3c84f803705ae201c3fd90a3012e4a1c0bc8faf01c23c22048c45502ee000c34b80a30122011400586c308a235840d192590842015c85d8613055a11e2048c17708aa164417b8697096e06fc01e81d708a2385c7208457044e38dc70f92592722024433683e105ca5074362833a83af06fc0bb84550b220bdc05181d708a2385c95a8e37213a) (ReplayFast.packedGroup 6 0x644171c0071e990b6e01a819100023d0c01a8176840700d40c88f3e812f11447e74035800e3f5c7e48499006a080c22a4035830600d484f88070ff650c404b42cf9f6a0a5481742c384c2441487d42b386ca3e02143c32f290e113213dc117009600d48508c93101a2024450889100d218f434d4251800e10520c8c45508a206420fad15302b106460c881b9800e3f5a0c8cfcf0372114c00b85c9000e028c7ea81f5048a139c14a8dfd166e3f441de83a3062a3ce41a68ef903220d8a122c8f504071b0c7e941f58372501c4b28f78837310c46d09295002d06c60009012835f001c6d541959ba637446c882271b35064e20391ac831f17dc2eb417788aa3ccc94a8da0827b523422a40ff811a07d2016c67b19863f62003c4c10002001c80893a5000e00040169010814b000471d402d805a4f02036c4c11fa9001e00384c12915017e94a836a807307bc7b540279b0a104c7a4400b848a4062003c00b000e0664714400b89823ccc00584551c52001c54d8176801711547148f330146009c0ef81b1001500b64668006804f49fc003401d8b160f3c665400789823f540038dbf01fe001c02f84470d7a3b3c149804b005a3ad43398361277d001e229800700be009c09e801c804f03fc02f93c902d2144435e82771c8230a42178e1e800f001c00bc0011f99001e07f805f00ca028c01384550b5e1af400b8007279600c40258117007201b40528f031fe20a4c0d78de720f601a2052c11708264e4c89e86bf0fe63c1c7888833030a4d62036d01906863fd201cc9b90a3a00e420992fc807302949c9400788aa1af428882770a56001c01c8f491e7e3ca4209806c800f3c2c7798f030526104c0034039a27a3f242098fd2804f03fc018805f009605a470386bd022e390414980690fe620cc01380d51c7a4d6401c40279c0e05a4128923f1c6e101c013405f80be36fc02f82871d9e03fc0258065052600b475a8a111d520aa40a783a880bf0a1c07f800100be4e94000900f00960194149802d1f562844154814f13962f1a02fcfd108a6017c22a85c901fe00c41438065040609ec22d8407031e2844154814f032a4bf20c7d2fd0096064c0c78293005a35d40dc8ef283270194937809f0552053c165819284f74f24101c05f01fe0a1c0328e2924ee0aa40a78fd3032b0a4c1d48f78832710bc7ba82930751017e0008fcd08a603fc14382b30062012c0c98e3f1e8e408408b829300d21fb43f9907f106643fc784805f202e06149ac8194832703fc14382b30406064c35f827a832703fc14382b30b76064c35f84f1100e2084161911f1e650b0e77382731e21080e0188e07040651642dd8a14856700c4025844d065e08a408b92af101222441498068850f1af422a427b889e405c7a28273203d080e71f8e07074238f202fc5bb0325005e20e88c300be005c6ae8623094a16bc10186a70d4215cca0e82ff0bb21ba40a285070e0a1432139c11703664abc882935481ff03fc6d0419382b2463c338866f128103fe7ea84530326115400080ff2782000407f9295279503fe9cd80fe8327114c22a800104f638ec9e081e90002028c92581930fca09ca13dc45527360072139c1df03d2002e35f800a84c306cc981418b83162602128c41d1186005c27d851104a1095e00084532021090e2278db8846b00046d840c7818e30342648c14818f136c2638c248003000406342158f6a15b2000c4c10001075e83084a680033f5422780011f9d062e01d9081001208548eb4001831611540cd80010d7e022c0ce885d0b86014c35e814f1ef2075c10fc5ed1fa5075e1548fd91fa24fac2c18cf28317113c0cd80010086277c7e74123a662062c124400785a2001a01cc6bf1c8d001e17981228003000400380391e9904be92a8d4480db012c14982f3025e0c84423884b20fe2244a27806c834f05ec7a24039898200e2091c321108e212c83f8891289e40d201cc0071e9600e49e5407180e23d8a064cd8b023a3a9201cc001000e3d3409188cd000e3a6425b81230072069c00380650a2209dc08e80c91e51069e0918039000e069c25b8d85032716a404582a50a22260403ec6bf04a2038c2b6925308c2449a01cc039000e0cbc35e8f488073048c46680390836001c03e80a303622ec474c407d80fa3a64794803105264a9201cc123000e069c0eb81931b0a048c0d39081033e05d492580071dce00e40ebcd85037f42040cf8980834f001c19741238002001c7a684c10245064e2078f3e8247001c1c980071c0d039e21090bb01cd0466196824881cf4e441729258811f145c0478121049205845544007818e130400380c780023f5a048cbab0b82002ea208348801310846f440078232031c00381190122002435f800b034e1df4a208c071faa3f643af859d1806048c40940918232031c07381930232001c35f8090834f022c0cf805281235104466877d0122301a0c9c119000e42040cf81778d7e1df4a2083dd15de301a073c1190016031e35f83dc8017002c00481190d7e51040318273024d002e0048119000e028c288817704ee02d417580c70d7e510400540c787ba2e3c500400b8a2209dc2d480a314563434136859d0016342c17986bf1f6d02461e18dbc80c7069c5818b8a8013002403180e72045018e031819a80130464004811f255e202444884390836))))) (q (q (q (ReplayFast.packedGroup 6 0x41742cb83cf120a352c78f82cb013249347708dd7030a48a2027c1b9093200d201bc1b9005200d484f880910c22034450804f05ee005c00381e908aa029404580a30b5e4a5c0c8803716b218541f9869f09261dfc0bb857303ca176442d80f51b7900de0c880e103720bdc01481e9205a00dc785859712090386088819108aa0294a2980170b5e06e40148035213e202c419804f05ee1474070925b0efe40b476785710b2e0e1a088c455002e4a5c6db4035a8a611543628455002e068c94b8183006a06c46e24035830606e4677880d11423f7422a8017034616bc0c1945303720bdc0148007014a022c051841d094a002485d81770c2600d497d8fc702223bda0d1c1131fa1060ea2984550d8a068c0dc82f70052044c0c18cef052620342cc8325079e409a0c1c1a328a606e417b80290226005c0038455014a028c0c18875083a42ec01a8d9d044e02746c9418383d2370c81c8897079e0f740c141a3802e115494b81910346368c0d8c0a508aa005c94b85af28a606e417b8029000e022c051841d094a002485d88c302ee184c01a8049213a203445092fb1b3e04446bd41a3832206e417b802919de0a4c406859903275104192419188aa061e362945283070c445f1417ba35a10a43644113805206cc2bf81b9002e001c22a80a501460bdc8ac880b113e4b2c0898fd90b8e1b1c5f5831111d228449f58bc4822700a40dc81b322b2202c419857f002e029422a924d0856420401d82cb02ea07fc0898081010e012414483ae82ef0e9428e8151867e052c2b640fb8dca146c0a580fb0ad9052e28d874f04910186373867905fd00a600b845502ee00a496e8061029605440bd844f1fee2d6443e880f19dd05ee0a88007276905460a58631014a115400380a3013a071415480a3062225cc2ac414b814a115496e80070146090c04e81c51b7636b46cc83e71b1d01860bb8061089e11546d486c31fa901860528455005205dc2278fd5013a1b0ca3080a508aa001c05186c3038a0aa418882d5176d00a62278028806b0b84336889900c250b401a40298052052c05240299e4605ec171817708aa00a4203899f03063622014c17b1e760b8c0bb817b055200a40c38cef100e428c943880b113e2034450828d0066001c22a88f526b60b2c7a581911e561b140a88f3083231b142a683f914923d3a0c3c1771b0500a60bb80291b09060e203841d2532361a014cf4705c633bc40390a302f600cc26b8177000e02940518f4b080e00a40138f3f00c2230a0bdc2db02f500a60148f2282ef01940bb41799c8a185472041518f0223cc2be861307fa155a088c597050103d62cb83cf1a41039e0028e470ab63582053c6c508a902960028e28810b00147224057800a0292017c0f516b100960028168801310746ae400588a200bc00b845500ae522c00280250d8600248d68407083a0214288916f1d1e029c0888fb71ff651dc81640a78a224ab2042c455002e1074203802f29161b0c0048fad203251dc7f8402f800a009422a8017032600ba005c00b1fe100be22a8005004a522c042802f0d86002412a84d6810b00146d04009800e114c04a8009000a009412884511da611fc817901d090a14448b782b3224e40cc0888248806f3d241e7902c800b005c0028085273625642d78c6e800b001400b800906d6111c19781bb05ee029c01b9084800b001c20a80e70cf6005c94a8007010a00248128f4d1da6455c7fc8451203a43bc16793e70009039e00393b6812b001c0d84085802e02141b5832f010a0024223808506d615341288287006f201c3fd803702f2061c20190ef070900de12881bb014e00dc1ad90a5093208a201bc0372541021694a8f330a9a00942298057000e3f5c7ea8451290e202c41980851f9e521c405883305ee43bc9f386c51a8e09847884085812a09843628fd8804b005c22a80251df2015c95b809680af002475d40259fa2114c7ea81b9002e009422a845102a200247e780571d76091416584e70cda37f4a1e83c11d1d015e012920f100e1fec004801708a23f3c0a880930146338475d9411071205e47994025804a102201ad29b0bbd00960128017062a36b2012d0ed1b6a009440688a103721b0c6db861511e61b146de4025806a013c00b80a31b6a43ec6c2802518d900d66b9800980ae1154000800908a6404436180348013002411a4035832200241018117018a051c000900f006a001c1018001201e404c13d808505e22cdc7d5408584060bec13d40358c620a4c1548b6a8013001c22a8567012e115401a8421247e00d422a80970002002492190128013080c004800100ae403c8068f8b03660bdc0d14057806a115492180968013015c0008007202600d422a9391001213a44ac4057865a00d422a8697018a064412b86c30126080c0c1805724b24e4404289590d2e00fc00080a3201a039c21f81b305c9021691884e90dce4e3c3144057a4b21084361915701461a5c25e803f00ae0214a0e83bb05ee06844c740858cd24f84834938f0109095e1808256865b00d422a8009807e0022191d14507fd0c569218c6c86030ddc22a924300690b9687482f713850b6e3618454840706447994035840600d41724203806a06441808f4905b6080c5ac841310fa203c85082f128ee4f3401a8191072610947914301806a11540c8856485cb) (ReplayFast.packedGroup 6 0x3f22035c00124fe07440af809b001a43040b7834d0506051403593ff083a0d7a035cf351b464fdc75e4005800227cc840889700a229c4002811b02be0d7202bc08b0492130404e82a927d6015c3628fd900d20f7479994410b2e3362034c00102fe148c1cd800880af000404e808b049213041f486c5050a015c034817f0b6e148a034c08b000209243628fd90aba02749f582a90ba20e942af839b015e02cc9e3800d061e026c857834b163a1cf40da40579fb20aa49f5855d0b9216bc1ee8fd11fae1e046818cdf0c2a18aa029c29b0809013e66f87a119b9012e046826c806b00d41c240378902121c53c4001800239ba01ac15528a500be3708143066a030a014c1410889009600c800d01d5005e0ea941927a1002e00c813a8013073411d85b724da4b849e39429061e175c2768548800f116469e400594e227dc0289081249a00ec04591cf0332081c0e3807f17020ad415c8238800301d40028009000238fc0b48511002e169c0038e45247e490c20380891c6d002600b8007004a115401b8f33004a115400581b9006a0fec3bf9281035a005c8a0861300120bdc54d808b0cf63aec7e48117005e3f4c3638028806b005c0128455252e3682014c053288205d40fe402580023f4200ec1510491000600b8075006a013c0128199003a03142a6800b000e00a400080a3033e462424292b70b7615ec16584f103be152c403875b10be06e417b8989228223d434085db00960c4466484750df64f7c446404b806a013c0128199003a4adc278880710be12140cf85bb0a961d6c0059189059606e434085eb2282184c4c480a1218a07cc0884025806a013c4668112803b00d400e8057005200040129081033e3f7a012c235003b001400e80251ac2001c0028e4502ee00d494a857b000a0bdc8ac880d11422cbc34d861324b202940ee80ab1c210096012801d88aa01ac01a8199009607bc051854d03be01a40cf85bb090a42042a586c7019e361400e8dbc80d300d403482f70332012c0f780291b66493493582cb051245aa035c035005201a403590191b6621d424c8ff080d700d40cf90811b4101a60038029203a05b46dd404ba4fe00d6027807500de492c6d081b919de20244488ebb0062012c22a808500ea01bc0278197006a01ac08b806905261b1c7e9406b80520014051806b01821b1c0394035801626240148005014607a493b806b248600d4363926f1f2101be0278455012a42040ba8ebb00de4a5404286c7016e062c90888251016001c07382e3076a3fe2073d48705ee03d205bc18b000e3c2c78784991e05025677c8da11d7602dc0278455010a24d40dc81750d8e027c93782cb27d649e2037c45500ea021402780950d8e01ba042c08501ce02ac79941119f2e127479140f59dce4a4479f40e7810a115402780070146039c840818b02ea3d340ae82c32065039e0428ebb000e3d346dd82732065021603a8455000e0004042901301ea002c003867b0d9102160058085009e01d493b89890ac1021622a804f00ea217404281e901ce36dc07ac42914a1039e0038029000a0004051806b1b99021600580070cf618c4364407580523f3a027c025001619ec042804f00ea000c055c49d1fb101d63638075010a013c052c2f7000a029470483511c1d029617b8005290e2034450869b1c6218547154085800e0014722807500ae017c0558085000a12646b280a5228102ae36380e6814b001c002817880eb015c921817680731104334866b0d0a4d9a005c111046e029422a8fd500161b0c07a8007007207a405183110d8a51041ee8b5517c500e60c181110156089c0c182af08aa028c088823701561a5c01c8fd50d860c4415480751b6d060e052800b1faa11540518111046e02ac36180f50d2e00e418882a9046e01d46cc40ab80163f5422a80a5022208dc05580070d863e9407ac2e10cda424404f8899058e065c0e18dfa8157115400382af00723f54088823701461b0c18882a9035e0bcc2ac403980163f5405284c110ba3cf40058455014a21740df924d05963f549258897022208dc014800501460cdc94b86c31e7e3ca44368843101a0bec0fb80390155002e7ea80a508aa04440148183001606449268897252e4a5443a82cb1e5a3d840c28f5310da0f9c8518f6311921b1c07a400b83d2001c7ea80a508aa00a405186c50016225c1ee831128821f745f1400b9faa115436186c5000e002c052808b022208dc0148dd31baa0654a2b82f7093a0f3c3368dcf064a0e944238d7f20fe15420c8c00b005236ca0c1c02900023f7a005c0070306002c7ea845502220a3417b8cef101a16643628192830700a480e400b80ca3f540528455022208dc01480a3001606140c180071f861b0c18882f3055215620c2c029000e3d9a0c1c4c10389002e0518029000a01ac0328fd508aa04444cf8cef100e428c94381831e5a4b74361800a8307044405180290d2e3f5422a80a5046e07147a241778052001471e411380520e12088cf79036e0292011c94100462504465841881eb0e5c7b4406f80520014051806f00d5038613484af28fa150a04cc6e30cea4b8a042c0051c55013e0038084806f14442d7926d033a503c22484df09f2134c0e4403589fe4d6c7c34029a8a61154361945308aa1b1401b81b9005200d484f880b10660bdc08980a5009e)) (q (ReplayFast.packedGroup 6 0x212cce0d0001095e58c800084ab4bd40004251a5d600020e9c1d30001092e046922a849342c400042459a9200020bfc17f0001090e8d8800084771f6c0004239811a09ba11acacf000102c60588000845728f4000422795be0002111ca8300010876046824a80b7016c0004215811a0922056c0ad0001081e181800080a30144000402b811a00aa059c0b3000102be05780008407430400041d583aa00020e0c1c10001071e0e380008397072c000405d80ba00020ffd44103fb2dc45fe8067177904260008109054507e60fc84b9097e2de20fccc23099e2dda0fbc3dd2882018a0f7c2850001079614983408387070c00041df8b0612a202ac05516b1077616b8bb483b717b416c8cd083a3000455681d9254507361c087ce8393000430893070fae0f1c05941338002023409941c58002099c88b822b02dd070e64c8a9702dd06fe00081bf1dbe1c4c88b405980020d5402c816e837f0004046835700b64f1c86d80db04b106ee000805b067906e65ed8bb517ba47f4320900e80770234000836d007602ca0dbc1b70f561e943d88d3a836f06dc3d487af1ab106de69b87a11a71009e0138f3e83670004046922527fe46c446c826b0719007604685a90a2200720d8c21d1c8904be09787a71a610446000808d0222150c284826f22f612d20d7c08d000209bc29c877502a2044208ec11d1e85068e1a79122809b02343cd874f0099044e0468112833f2364000419796ce2de40fc8b7082a72e340a98b82832b05d46e08e5483270df41bf850882e7000404286010ea205ca0c8cf711ed1001e3c08411092a001c6a8418f800201640e880ae831715f42c78f5882370004290811a830b00140c1d4531f9d05ee93780a900120692054c0a90001038e06b80e28213076425840f5801206aa071c001011a038c28e81d501ea042400080e3060e075428e817306160e52071c00103aa02ca06bc3eb000102fe63d90d1224d01862d485110012068422480bf042900a6000808d03b248fc2d48511083e1b1c00e80290961012e04686e500c100d60468001009616a407d80350cf201840ae80e3224e1e34620408d811a0002069c0d301ae15120bcc4211b4105de9cd8da080fb16a4288807c82db047c91e416b8e021cea0aec6e70dbe12320adc08d015e430458c830900ad04ce76f8259218103fe05d80af016605ac0068059077a4fbc07f4125824a07040c681332375055618388ef118e02c405981c120de2afc35e8ab0824b0b748e881c1024a4c320a8c6dd272d050e20f9344828316a43638034825b2a4c22d40ab8b0602aa08dc66b0221044e13790a88223023412440f980ba028c057838b04d62cfc1f081ce81130b24976406f8cda0bf40378521011102de95e840b00a5022617e82e12122073a01ac511003a03ec03080348013002400040358962038c1a987948053494c2724009839a00d407c81110b6e02248c080b703b24b8400c800d022604b40048acf028200a41118d570235002608880f9006a0022096c11101f208ea08dc0f102224b840ec85b70daa03e40e6845b155a50a2089c1112302003407c8035215e08ec0bd82e10011044607c8035011a04440a58074822303e401a84730d9a00141b340f988aa07342dc86d503b24b8491d80f91cc60f14088857281f316e40e693c7247604b42dc86d51f3a03e2088c51908b613b425840358a6200d42988f9d039a1afc2db823b08b64b8426086ab28521af427591bb09221df46d08fd5089e2bbc80f901905262b5a085c7010ee503d614b8574819301940648117023e3b72064c0c91ebd013e02787af0f52342204ac5830f020252073c08d255a150a055c78101550256203809481830f7460140b7a5d2453c44540ab892a21e41f640a9811a075497483a501660afc27740a580824c62051c307262a02cc00d805923f647840f040758f2a076c03a4095985e116460c408b883a4ffa044d48914a101ce93b934280af4c9c056838b02de056c13e802a80770f140664005800219ec045803b0dba1b8c3358057021611547e8809d04de0924290875101120e0c09e84c10d863f6400282a927d601cc04a8fd70f0233fc051818f0bee215c8d8862f1a0e18cc68140a399be34243d78c4519f2341c2e48734812b00ec02b8455013a19ac04582490982001436193eb055219ec09e83dd1e6651045de40898076115404e86c325b1015e01d86e30dba1b94045829880771154000805703a60e6c466808900760144260885d2736117c05040898d861304000809d00ae1b1404a81d307360222050c35d218102267e88fd9011201ca04ac001119a027404582a506c228242d48511247e1b143618685242a150c00e8fd907ba4fac30d8a830ad611b202bc0570cda199c16d8fd3013a02267bc80a91fad02168cd879b00eb0f14059405788aa022c124805705fe01bc03a8fce80a7017402940759fa2119c28f86e70dc2000404e86c509821b0c42c8fd9000a1e4c15493eb0c1a15f4039807508b20c8c142827f0e6e1cd41a6834b0b9201aa03ac3a710ae06a2039cf911f460da47f5406b82de01640f0830f0165015e7e786c301160924260806f000a015c03586c500d101be045824905c24244163839b02ca027a035c001013a00149f582a900d63f2402e91e511b20a6c1af406b800a0004291806b11b2) (q (ReplayFast.packedGroup 6 0x3682041c0831b4101fe03f8da0810f021c6d04137826e36820dbc29d1b4106a61508da0834b10ac6d041398272368203dc07b1b41064e2168da0826304c46d0405f80be368201ec03d1b4100fe01f8da080a301446d040f981f20482048c1e9012106460f481f682f72d0c014407d898201f20b9c65903ad02ee14781da817302ec05c407580ea0b920b1c29324f901e603c845482b71a240ad415f89be07420a1c6bd02850266119809881030144040408380a2020a03fc05100fd04f6144845482230174088413b833e09ac28a84cd00a5048e26081ed01ce014c02c90d281af130428b80d7031e07b407390d300a50446202826b0495043e12186a504d9021604286770ea2085205cc01901720b7203ac14b00e9027604e825281ef070423540c587e24ca43e690e0818310a4928409d83aa0bcc13482bf016501c6352815880ab1e0411d404f842a0a94336816e804f119c10a400b856a00aa000c055047e433435f83dd0162019404e804314220004466800b004e03140608f4f009e0a4c03840c580ca0312013c055047e433435f83dd0162019404e804314220004466800b004e031649683b6804f000446680550b5e116411f90cd0d7e0f74032809d008628440058249004e140417b402780ca07fc013824f1e9d015604e86c900ca433404e804314220004466800b24fe048c06282370b8e015457d825d01ee1e740878293178a2f345dd8bc11772149c37b93f323da0cc2087d4531fc903de2e3845b018a12dc27b879d021e0a4c5dc80f71795043e97e813c80ab171c22d8043049207bc0328a11000249bc06c805501d213dc0e284ab02c5036602c820302de0a0485b834d038a036415940558b8e116c2038a1100b20194866809d00860004466800b0492006402d813b06ae072438b8fd305263f2402a8fd6801708e4305877d0d261dec35f870d038a06ec155800b02dd0006021824924de284404e80650002074c2dd8111047214e4067810f042a07640ad815f0d92012c33c87c50f6a030c13d92e5015a07bc0b1415f84721afc11f87750e020f447ec41119e6600042dd81110d7e08fc1ee80c1a8820302088c001258628440e98043049216ec04e81ef00b2057c088826d0a2244dc025822309be030c2b6874f0cf2178413d80ad02c73f4c1028fd705ea3e7a0afc09d0086092403280010d9207bc79985bb2586433428184f70e4e150c58a8441265e2bec7e9829327ee3aea027c04f0351044636480a10392016c035410f847249bc04e8bfb0a7216ec0e9804304922844087846f1a8251f41a781a304560442087c09d24de14e410a815b04722fec2dd81d31422043c33c80b104561a940d182030556445a087c04304921b9c117810f04ce06ec0c982aa82b7178463d40019422010c04e90cd24de05ec0ad816308fa06940c78249184212d48f5806515f6009c0b987030c12178410a815f016606dc0c8834b078a1cdc2e3800108b506460db80b3052e308425a8065004e0d5c18787310d56064412784591035093e60b8f6f049e0a4c673424f9ede1e8c1498cd6836f0b3c1bd83d682e7019417e8ac302e60f720b1c043049201940ad802724de06940c7817b013a093c0b18999160e06ec49682fb007606440ab81b708b204be60c8c49025d058e032817b24de06940c7824f008609240ad8027142202740b182fd08de071488b80af0406057c352821485fb0bec01d819102ae06dc22c8c19025e3dbc3cf829319c9058e5088043059e0f745fa86bf0389056e866926f034a063c0bd806502c6093c17f815b08de491c17e82cf17e90bf617d803b03fe1164148415b80ca063c127815b13322c1c0dd892d05f9056e5088043038a1afc0ad42ff834a063c032814515860e0417e424f80860924508809d0472182c3be877b0b8e1afc39386e10e1a12d40e285090376433a0b1d0cd24de28440d2818f02f6010c124809d00ca093c8f58c21021e058c0a28ac3070211f417ec2f705f7171c35f82570fad0bde01d83b682c7019457d81630c1231ec381815b02e7171c28441638bc2290410a815b02be058c2e386bf052e02cc0b9845b0bae00060008fd084af02143a78521042900062e387d70e6213ac0008a5d00b6095a0adc03b07ba51040ff8459018303046048ac7180d03760f494410609034e28880dc811b0234069407d811a01f2000c15b000103fe07f8000824b0494000406b80d6000202bc001011a015a050c0a10001021604280008147028c000405380a60002179d2ed000101d603a80008287050c000416f82de0002045c08b000102de04680b7000105560aa800081f303e400040e781ce00020a0c08d02810226044800081f7023407d414b811a052a151c2a30001005e00b8000824702340914119811a0462136c08d04d90bb6046830c85cb023420642e3811a11ea11fc23f0001043e046810e85bb0e2c00042d786720002066c08d0199003e046800e85ab023419542cf8c220002164c08d06390b1e046831a8587023418c42b3811a0c5a158d1d100010abe1588000854b0bb4000429b811a4ab214cc4b300010a5e9e380008513519c0004287a87e0002142d1bb0001040e081800085074ffc00042819dbe00020f8c1f1000107660ec800084ff44bc000427b811a4d5a139d225000109be98a800084d34ba40004261a57a) (ReplayFast.packedGroup 6 0x130400e8295009e115436286c303b607bc1578085015e0a042a083dd03464e6409d873d054e116403f801301860be2027c44b003b0074053845507ba022428b8051098204c412b8215009e0d6434281bb03820a4200ec05108aa1b1426080af0142034c00e40338066039c0bb845481cf00cc02884c11c760b6c0b486c503a202bc069801d01cd04ee9cc81a30102021c01f933a81cf390471b8e3f1c8a02ac72340d3a6e2034c084846101cd00ce01986c302d1011e02e8281033e090c260826b042a048414d83db0d061a1c13090b70a8e150c131827d01b6011c015403380663902096c5bb08b206ca019c1690d8a391c1498033248638ec0d9871908b204ec70383cf0b3a04b209dc033248606cc22c8e3b0d8a130403a8e471c8a002409d8e3f038a077a019c13f098200cc7208e371c8a385c14f85411c3d04fe26081339c8238dc9ad8e4482631b0c0ed81ed0e7904be1bd80d882572dfc5bd879f16f904a648a822f201d04561ee8b8a80b7016c02891bd152e0dc40e441138116019412a81db0d4a09b40ac82dc821700ec351826c81b30b3c1ef40cd8402277a064c03d026201fa061c7710d0a1a3411e829a816f1b0c528813b00c902b62a7807d178502a604286bf0199009e02f82930b922f1400486c500762f3c31892dd098207bc928854f0aa62f0c5cd84eb038e079425a8683004d029602b837d15c500a6508802880930c844ee82f10092080a03ec26b053101ce10381cb0165015e0dd81c8809b00d49d1404b8d560132021d1f1006b00a422a402d801a080a014c0350d7a00d403e807300b200a400680410086080c14081ed216e0514016804b00ea0f7c02b8b4308523d3c791828d012307f45e787a30f4e2f345e582390215015e02c814500ae0a347914057979e2dac5de80c90f4e1e8c5e590931799012e3638034805b00d4363803500fa00a40208043001a080c14090b700e601640f6814507be51045de8b7103fa0a34214852880533f5401a807d005a00a40398059013642bc22786c700ea050c17383dd2882012c0528057012205047dd40a580fa00047d640919812015c7de87811f81015e08f859d16e2300c0a68381163a0ec2025c035005a1b1c7db402d80e600d403e802d0052015ca29804a80af23345a186c7028e0f74a208b7117c60bd40f3404b806a1b1c016807300520f74a208be305ea3f9a014c091006a050c0398f3f005a02cc0398059229600d40a18b430052068c857809b05ce1b1c01d83dd0546233403e8147035e080c00d80b7009605cc052404b80e600b4059914b006a2d0c01481a30d8e00ec04d83dd119a01f40a381af08b62dcc2bb85330192085409781510e7100b6857809b006a01f40a1807303da012c02d85d7061e0f1402b845b0d8e15dc58e802d01522d0c299821502a21ce479f80b7025e3f62054c02d012301cc0d3402da15e026c02b845b163a00d4363804b00b60c3c1e285d7015a07b402c807d028601cc7ea8091005a02a428083b6815300d402b86c700fa026c025805b0bae116c8578b1d061e0f140ff865f076d00b60a6944116e2301c08f802c8123116c2bb86c70a4a23345a1923f0a7a02440a282a328822ffc0948b71180e302460086f7022e045424d40578096016c18783c50bae006c0f690af0136016401a807d00e610a40a68057119a1b1c01481af05ce05cc0549441076203245b840a98852050c151809b0d8e016403e814d014b10a422c864f0caa19840ab81bf11563d7a02bc0350096016c18783c50bae1164363865d027e0a42025c1ed0136016401a807d028601cc057828102de015ca2490b704fa02a402581330186029406c822326d217f4089814b01f616d49bc83b6816f10447a1407d80a2076c100819305021af485b8082806b01cc0c288cd00fa01440ed8201015e0a0404d90af2296040416e821b030609b410280b70d4a00d203ec18500e6060c9378001037a08ec05b807d00ca116c2bb85c10a7e14cc1ce86c900763d3c11581a30e7a04bc118812b201d02de0de8043119a02da11dc073030a23340c18001037a49bc021823b016f022c05b423b919a051c03e806508b61704299839d0d92510411580b103fa068c0e4411d823a3a6211bc1c528c2125c5b5422f88263fba0c1c0b505ce42bc117820080e701cc0c142338b9a116c363806481a33aa47778f8b01a23e32000cb43000108bea3081c51769088e00491ad085200020dbc1b700fd02d605a82cb219a088c16c82d11ee9088e05a82cb219a3ecc1668f9283a701440ed81a5007e074c0574205834a116a080c34f020e0404163807f048e0bb20ecc215009e1a94364408b8486067c35486a5011604420e0c051015e07042dd938f08b2021a0bdc2b905d505ae0bc827282c3047c703410f82d6505c89340bd8a2216a4136816101cd0236004814704da16a428881d9029a0d3403e805d021e090c04682bd02dd01f691f807d00ca1b0c0bd402f805e011471982ef170900be07780eb017a1c3c0178a8119f507de1bc814c83db0d341a5830e835300fc0d481930105076e028820283af42dc0e141d580a200f4057820303a7020c543808083a305e40d9413b8012170c12884c10276048a032c065086d05160328144829b01940a6404780ca011a0a3c065028d072603282aa838b019415440818102)))) (q (q (ReplayFast.packedGroup 6 0x240098035119a115490689df001a080c15c821500fa067412281c70b8601cc14382af14a208840888357038a1b2497983d50dbe05741128ceb19d23f32003c01323e2002c0098a5124c6114c70b8007038a390417780ba800f002c528801d1c8a002471f8e3b04421b1c1518e370076001c723401d81161af4032400b8016033400ac0130335002e22a801500a20a040ed800b03262d0c35e816f216e021c0ea938e802b014414081db001600740818023040a116c0e8811300f600540b780a104fa0ab49c7401d803a008e2e085a900a20a0405781db0026116409d80710d9100760ed8051050202bc009800b006a081422d81d1002a0a8c025801d05d200fc080807f022642da00ec0b517b22db45eb8be10986153c8064015802602d401a826d01f61a949f281ed216e19e4084810f05d617840dc400b80a2004c005801508aa08140ed82af08b602bc13781930d923ccc011802704da027413f82b9009200747198bd9009e2db200ec04920b2007403040278046009c2f58f3308aa002c22d819302f2014405781db040a005400982a300660b740d18107008e00e499d805500a60ae410a8fd5174210f44e5858503f22e4429b8c1c80ab004c719405383722f645b68871009f07ec5e9403383b6063c11a84550016081400a801300a209bc22d819303b6056415c8179054602140118027009238cc7ea843d17c22f642a78bd68047014422a8281015e0054005803300464e62019c45b0026014413781930d9202bc1578205013a013c13f40278026002c22a805104de116c0c986c9015e0abc1028015004e027413f8033009f04dc030403380261154005845b0326009c1368675017e014405782af04fe0054024804e804f004c005845508b6064c0ed80150066145c0ac887305720afc15e912b0046014c868815b0a85008e22a81db02b20af428b88730016116c0bc82050546004c028826f03261b2405782af00f6008c01340538026013c01f81b701c1013e719805280671154005845b0326014414080af002a004c16e9399020e011c019804f00a70bbc5ed404f80a202bc16e8047002600547194047807e08b4163403380a2053c10e803f00fd009e6a68159098a1db453c402380560b0c23280db03ea068a00ac201229642bc02881db015e0ae415a826d058e0b72005c05108aa16a40ed80af00460b7408380150402002c857401588aa17042d4805100460b7422e80af05024e64137804700ea076c0098459010e1b2432f801505720b241d8401588aa014414085a9015e008c9cc804704de0b742e0845d08b2020401f80130d92021c32f801500ea0ec42bb80130eb638cca2081488047011c22a805104de076c0ac82b9057e11648959199031e145c02880af0b8201d401180130d92009c0d480330a7e05c400880811856020a023c01508aa17040ed85a9004615dc009804702b20ae48cc8c82809300fc0db4047a04e014414080af05ba4e640d1810d020e05ac01c8ffb202a3b5424f8f108073076c02881d5007a07c40c982ed00fd005622a85c11e9e014422a826f002900ce0098e3307ba26ca013ce2126f6021a00ac0510b5215dc7a380551e99004e0098015004716ec22a40158072009c29c81750026115410286c30d8a145c28a8015000a00cc02394410046504440087ff0b3220cc1938293205a40849808f0a808f00e4013853902ea004c22a82050a2e14540028033008e2944203804900470b2c67084e70132008a024c00500661b0ca0888010ffa1664448804905263f4a023c02700ba00e428b80050341009e260801508aa1b141728013040a1b0c0298027008e3cca013c053009e004c22a8205000a1b0c01c8517002a01747678ecd17420294013405d8026031479940538072145c002803327ce11543628fd903d2115436283cf0229013e0098455040a13040028033002a00e428b86c50d860b940be80471e66045c029804f1e2251040724053802a3f42027c3cf04e2162c8e98f0e808f02945c18b99052640b48108781205500e6009803904290056009826d0b4e00e2009c013008e1154361812900ca1b1402784c100ea07bc91f8c1318320a8c00a805900a601740f681a317ca023c34c814703ce2dca02ec73d00ae05345df8b730526031c8074053802a11543618013008e04a4032923f0546303436284c100ea30640f78297016602bc5d285d703da006c2aa8bfd0e7a030c0829026802b11543618013008e04a4002803300ca48fc1518c0d0d8a130403a8c1908b6013c33d866d02420564164852f0a662e340be8015069e068c16e8ba5003200342aa93ef06263a7a00acc19182e1d0439e805701b230545df8bfd05260052023c01308aa1b0c09686c5009e130433d8243033e035c023866d052a03e415782df056e04440d18691039251841ee940b01ba07aa023c4550d8604b406b805d009e004c00284c100a6028405e8046809f0b6c22a801301120a4c027800909821b142e18a51016e01d403281c502462f3c0568bc48113013c260902b201e08a43628a5100ea0254816404f8026001401980090982113481086c50b8602dc1498075204e3e3c0e281dd179e2f1434887a11799007601e807e8027115400e86c30d8a13040098fd91fa63f247e680ab1fad004e00980091fa1004e0098455003b1b0c0e8401380a2) (ReplayFast.packedGroup 6 0x4bc01b80350016004c0fe83cf1c0e00b401584f300420ca436184328043000401184550172000c00f80ef01e205d400680452822080c40082f10b320c8414694611e4a1b0c01040378f3a00da017c79d005e00de01d803588aa46b4001402f8002002c3ce8a270f3a009e1ee83b0803f069400f402380161e740168001030a0004013879d00460f7400180d5035600ec22a85af0799009e000879d00460f7401780d50356009a017c79d00460f7400183b108aa1c6c3ce83dd002600bc01584590a0207f2017c201034a020a011c003001611543ce85c90046009601680170055008e005879d08aa0b3c00185c907b22fdc016837b002e09e402f85c907a60a4c0608fd2802f002401d400380021e74001800900460b3c012848b002e0824109821707b20a641bd88ab1f99005e01280230006002c0178001059e00243ce817f24de091404d83d917ee00ec0d68211001a08041bd802d04060344146801707862b5a017ce290002000c00480250916008c228900b202e3b2c2c181890f3a0b3c4f7802f06f22e1a017c0010012405c167879d04b20a1414b82e5203a08448e940258046002c3ce8455059e000c012867b006a00040cc89ef07b22fdc1a78379024a0054017403583320b3c1e4800902ea08245fb82eb033e02cc064815505e200d471d8e3f036238da012c0010f3a0b3c4f78009004a08240c682130bee02bc0598019001a03c467884631faa01b409085d6806b2b4ca0840258f3a0b3c4f78025006a083454f40358002002407780f719e2118c7ea86870429009616782170422078c01280ae804700d400180090f3a00ec1d88003006a008c00087050dba1b843ce800908aa00ec009803700720a1439e940b0d860a0c7ea82a3007a1d7c7e7403d850609d46138c1f182e12ec7f7403987021cac04381b30252305c60c87a317f900de00080090cba095439e820305620d3429181d880471e7400187390e6a0e041bf879d08aa1af432e864d010e0a0c0048022806b00043ce8a270015000e001803380020612018c3cf03f9005e1a5834d05c21304187400380020074005879d0006174400b871b180500b60008a26802f00042f3818b0002179c7b085831ead000e00180010e36018a001c22701c6000c00b82f2805700ac6048c070f42300a015c02b186e1ebc617402b8f461ea4616402797322e2c3d18b96803f04e401e8080802b00040c08e28802706ec32f8e2106fe015c0e982a68017115400a8be100162f4c3d187a90f4e2f7c5ec8bdd11821f1c22c80128017002c00ec79d07b900563ce800f801e00ea009cb6d176a2f540338086801f01d43c8800f0d5615a4059400b8f3a0024005803b17c1002e000845500121dfc0098bd9003a002c80b86bd0f024072009c4550012172422c8bd500262f743d38bd3043208445b68299173a136c5eb85552019004e22a85c908b22f54004879d20c23884a048bd104c62ed45ed824128de3e3c35e87811f29002e3bf8455001215dc2c7857d003a0304806400785ae006c137400381ea000600180010f3a001c009800b16861b22005c00300021e7400986cc8007115400980150006002c339827704da028a00ecbd917c21e943d487a117ba2f4c1458bde8017004c17580010f3a000c1ee80b5000e16ec0858bd917c21ea409340038026000c26e8155009a3f52001c0130029000600080070026002c46680c50005002e00e800108aa007c00386c70016004c35f92411faa114c6f780310265007e00386c70016004c01a8029050e4904a30814f038a07bc5e390c528e606740f9401d800e004c81880fd16861b246408015850e00d2000c015001607a40038013003a11545a1800128c2053c0e28bc7043e3de200ec0131fa9001e0198007001600740168e3b119a051c00f802b004d00b6019800b023e00740168e290066001c00588cd028e009a016c01d1c5200ae00984550066002c00388cd0052051c3638236803b00cc005801d02ea1154009809308a6404481d94110ffa1ffc448883302c605b481486c72061007e24b811c803b1154003800b002600740a38103119a05341a6834b06fa007c046802b016a0d645c28bb500d60a4c35e8ca48057001c005801d028e115404680b9020605341b9802b02b244ac01b82bf005a03ca015c007001600740a38455011a02e400f8103029a0b74006801b27de073c01b8214803f0074005800708aa040c0a683810696051c46681f700260bac177808d008601149cc80b9015202cc9f782b9042a14d429782f8803b004c00e801f0072011c466802b050e0baa023c497001500ae00f800b0072047c00e8455000e004c46682eb05de01e41168045010a02e401580ed01d60ccc023845b0b8214ec30f83dd076d011e22a8007002609543638173202a0f7416a83b0807300e40038e07000e004c1c940438026145c0ac82bb02f605c400c82028073007c0058007119a047200fc01f0067001c799401f800e009c22a80070b821b1c22d819704aa033c16780af0a8e2f2428b801f03c10076009809f003a40ec5b6402787ba51045b8401d8016001c04f80132916058471d40078026001c00e804307ca007400991f0803b004c0038fd500524e8a003c0131faa001c7bc800b0012004c01a8455050e007411980239f9a3f647e88fd70a0a3f2200ec00b051a)) (q (ReplayFast.packedGroup 5 0x26a41d64009800a1e74004800f004d00260038003059611543ce8009001a08b40098264801b0b2c05a84c10026070a004c79d025e000c006803f008a080c0578011016a1304007805903da051400440118f3a0abc00781cd00130004002802b000e000c16584550f3a004c22c826303fa0ca418f86c30121001e00182cb08aa4334002879d0012001c157800f00220054006803f008a096c10180af00420ec401594090ca61c0c2d786c9002e07642ff8ea70345008600080af0f3a33f400f940908aa00142e4802a803f001422a815708b2082c107815280370dd412c40158012000c165801b00221e74116800f2392005200dc0110f3a003c002864b07610046004879d059e00445fb82cf0f3a000c16589ef145d00463ce8009001e0abc002803f04b6004400d837b06f206d432a82c500ce04aa008c00100060b2c8668009055e0034022801b06f20dec12f8011000a00740da8293032a06ac6f5401d800202bc0028211041233f4126401b859e1e7412c80d8802f1e7439b8015800a0ec2004c003059643342738e28800b000c1658005002a02d400d80b10376002434681c28013005c3ce801b069a442400493ed08aa06ec1aa8003001e002c1658005219a00fc022814507a211640188e06803700040018015016a08e43ce82cb000a005c39680198982016c0b7401788aa000c00a86c3016900560058003059600140048015219a381a00ac001079e000c1658005219a00243ce801707ba1df46fe8121002a05945c540178002000c165879d000a43340c84015800205d46fe81210236059c5b180ff01a9002e0008096800b001400582d300050016001800b000a02d2005c0010f3a002c037877c801733840014009800611543ce800100120b2c42c877d098208e43468685156e085408c8069056246f467040038f3a002c00e8017005a00843ce8455059e27bc001801d0b92008c09a80f70332002400f83d917ee00541bd824d0412067c0578019001a006c07882e302be10a4012829314ba4082012c3d3074d008600e800308aa1724005879d0049007600580290d22007401040298f3a0f74000879d0efa0086010879d000600a427e800f005500a63ce800f076100860118003001611543ce8021027a46b4865802f01be03a401486c309821a1c1708329042a01642858467096900a6000802100461154865802f01d2037c3ce8003235a00ec05c800b144e0f74020802918be0ec2017c00108aa008422d879d000646b401d80230172002c51383dd00820ec428084f301e10086000800300161e74017812f006e00842808a2700550086000802308aa000c00f802f0f3a) (q (ReplayFast.packedGroup 2 0x1304361800f00b6006410180af050206ec0eb8263007e01141948cfd003a007a002c009000e000c16582af00e6001400d825906fe098a002c79d001e00141d8800700060b2c3ce800d237a032c16080030596001c0068a970f3a509a006c79d00060b2c116800f0012001c86680af003a08441068209008a) (ReplayFast.packedGroup 1 0x580330006000422a8e3d030e391a001c003000a33844b4806f00ee3f52002c00100060b2c22a879d219a001c0048005016a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34020 : (runProg 6 (evenMask 217) (s34020,get4 s34020 0) p34020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h24 h30 h34 h38 h72 h88 h94 h98 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6493 u30 30) u34 34) u94 94) u98 98)
  have u89 := (R (R (R (R Z6494 u30 30) u34 34) u94 94) u98 98)
  have u59 := (R (R (R (R Z6495 u30 30) u34 34) u94 94) u98 98)
  have u123 := (R (R (R (R Z6496 u30 30) u34 34) u94 94) u98 98)
  have good : Claims4 f s34020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,(R (R Z7743 u34 34) u98 98),(R u1 Z3 1)⟩,⟨(R Z801 u8 8),Z4274,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1814 u103 103),(R (R Z4851 u8 8) u72 72),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2578,Z6926,Z2578,Z2578⟩⟩,⟨⟨(R Z189 u72 72),Z3690,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z979 91),Z4434,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2150,Z5112,Z2150,Z2150⟩,⟨(R (R Z2775 u53 53) u56 56),(R (R Z7135 u34 34) u98 98),(R (R Z2775 u53 53) u56 56),(R (R Z2775 u53 53) u56 56)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z3974 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1187,Z4592,Z1187,Z1187⟩,⟨Z2268,Z5409,Z2268,Z2268⟩,⟨(R u121 Z2973 121),(R (R Z7349 u30 30) u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z680,Z4118,Z680,Z680⟩,⟨(R u91 Z1430 91),(R (R Z4751 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2440,Z6775,Z2440,Z2440⟩,⟨Z3219,(R (R Z7517 u30 30) u94 94),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3443,(R (R Z7759 u34 34) u98 98),(R u65 Z29 65)⟩,⟨(R Z827 u72 72),Z4312,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1851,(R (R Z4875 u8 8) u72 72),Z1851,Z1851⟩,⟨Z2630,Z6964,Z2630,Z2630⟩⟩,⟨⟨(R Z298 u102 102),Z3756,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1031,Z4472,Z1031,Z1031⟩,⟨Z2197,Z5163,Z2197,Z2197⟩,⟨(R u120 Z2833 120),Z7198,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z588,(R (R Z4006 u8 8) u72 72),Z588,Z588⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z4630,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R u101 Z2322 101),Z5535,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3075 u59 59),(R (R Z7400 u30 30) u94 94),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨(R Z718 u94 94),Z4154,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u27 Z1554 27),(R (R Z4772 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2458,(R (R (R (R Z6829 u30 30) u34 34) u94 94) u98 98),Z2458,Z2458⟩,⟨Z3267,(R (R Z7581 u30 30) u94 94),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3519,Z7802,(R u65 Z66 65)⟩,⟨Z898,Z4350,Z898,Z898⟩,⟨(R u101 Z1901 101),Z5021,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2662,(R (R Z6997 u34 34) u98 98),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z450 65),Z3792,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1089,Z4520,Z1089,Z1089⟩,⟨Z2229,Z5211,Z2229,Z2229⟩,⟨(R u120 Z2896 120),(R (R Z7242 u30 30) u94 94),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z610,(R (R Z4042 u8 8) u72 72),Z610,Z610⟩,⟨(R u27 Z1363 27),Z4672,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2374,Z5776,Z2374,Z2374⟩,⟨(R u57 Z3106 57),(R (R Z7445 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z752,Z4196,Z752,Z752⟩,⟨(R u91 Z1592 91),(R (R Z4790 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2475,Z6849,Z2475,Z2475⟩,⟨(R u120 Z3299 120),Z7616,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3577,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z930,Z4394,Z930,Z930⟩,⟨(R u121 Z2093 121),Z5081,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2692 120),(R (R Z7058 u34 34) u98 98),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z498,Z3861,Z498,Z498⟩,⟨Z1131,Z4556,Z1131,Z1131⟩,⟨Z2252,Z5376,Z2252,Z2252⟩,⟨(R u121 Z2933 121),Z7283,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z650,Z4082,Z650,Z650⟩,⟨(R u27 Z1398 27),Z4728,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2414,(R (R Z6721 u34 34) u98 98),Z2414,Z2414⟩,⟨(R Z3180 u30 30),Z7474,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z773,Z4236,Z773,Z773⟩,⟨(R (R Z1658 u88 88) u94 94),(R (R Z4812 u8 8) u72 72),(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨(R u121 Z2519 121),Z6894,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3326,(R (R Z7714 u30 30) u94 94),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3385,(R (R Z7747 u34 34) u98 98),(R u1 Z10 1)⟩,⟨Z806,Z4282,Z806,Z806⟩,⟨Z1823,(R (R Z4858 u8 8) u72 72),Z1823,Z1823⟩,⟨(R Z2588 u98 98),Z6937,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R Z193 u72 72),Z3696,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z989,Z4444,Z989,Z989⟩,⟨(R Z2164 u98 98),Z5131,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨Z2784,Z7173,Z2784,Z2784⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z3982 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1193,Z4600,Z1193,Z1193⟩,⟨Z2272,Z5417,Z2272,Z2272⟩,⟨(R u121 Z2977 121),(R (R Z7357 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z689,Z4126,Z689,Z689⟩,⟨Z1467,(R (R Z4756 u8 8) u72 72),Z1467,Z1467⟩,⟨Z2444,Z6789,Z2444,Z2444⟩,⟨Z3240,(R (R Z7523 u34 34) u98 98),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3456,(R (R Z7763 u34 34) u98 98),(R u65 Z33 65)⟩,⟨(R Z852 u25 25),Z4320,(R Z852 u25 25),(R Z852 u25 25)⟩,⟨Z1861,(R (R Z4882 u8 8) u72 72),Z1861,Z1861⟩,⟨(R Z2642 u123 123),(R (R (R (R Z6982 u30 30) u34 34) u94 94) u98 98),(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3762,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R Z1038 u88 88),Z4482,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2207,Z5172,Z2207,Z2207⟩,⟨(R u120 Z2839 120),(R (R Z7205 u34 34) u98 98),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z592,(R (R Z4014 u8 8) u72 72),Z592,Z592⟩,⟨Z1307,Z4644,Z1307,Z1307⟩,⟨Z2342,Z5674,Z2342,Z2342⟩,⟨Z3092,(R (R Z7413 u34 34) u98 98),Z3092,Z3092⟩⟩,⟨⟨(R Z722 u94 94),Z4162,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u27 Z1564 27),(R (R Z4776 u8 8) u72 72),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2463,(R (R Z6835 u30 30) u94 94),Z2463,Z2463⟩,⟨Z3274,(R (R Z7589 u34 34) u98 98),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z88,Z3546,Z7808,Z88⟩,⟨Z911,Z4362,Z911,Z911⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5029,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R u120 Z2674 120),Z7002,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z471,Z3820,Z471,Z471⟩,⟨Z1094,Z4528,Z1094,Z1094⟩,⟨Z2233,Z5226,Z2233,Z2233⟩,⟨(R u120 (R Z2907 u88 88) 120),(R (R Z7250 u34 34) u98 98),(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨Z614,Z4052,Z614,Z614⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4684,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2380 u102 102),Z5790,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3136 121),(R (R Z7449 u34 34) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z757,Z4204,Z757,Z757⟩,⟨Z1606,(R (R Z4794 u8 8) u72 72),Z1606,Z1606⟩,⟨Z2479,Z6859,Z2479,Z2479⟩,⟨Z3303,(R (R (R (R Z7688 u30 30) u34 34) u94 94) u98 98),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3596,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z934,Z4404,Z934,Z934⟩,⟨(R u121 Z2106 121),Z5088,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u101 Z2732 101),Z7078,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z504,Z3866,Z504,Z504⟩,⟨(R Z1144 u88 88),Z4564,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2256,Z5382,Z2256,Z2256⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7300,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z663,Z4090,Z663,Z663⟩,⟨(R u27 Z1402 27),(R (R Z4734 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2424,(R (R Z6738 u34 34) u98 98),Z2424,Z2424⟩,⟨Z3192,Z7478,Z3192,Z3192⟩⟩,⟨⟨Z777,Z4248,Z777,Z777⟩,⟨Z1765,(R (R Z4818 u8 8) u72 72),Z1765,Z1765⟩,⟨Z2537,Z6902,Z2537,Z2537⟩,⟨Z3339,(R (R Z7727 u30 30) u94 94),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R (R Z7751 u34 34) u98 98),(R u65 Z21 65)⟩,⟨Z813,Z4290,Z813,Z813⟩,⟨Z1827,(R (R Z4862 u8 8) u72 72),Z1827,Z1827⟩,⟨(R Z2593 u98 98),Z6945,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3716,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1005,Z4452,Z1005,Z1005⟩,⟨(R Z2169 u98 98),Z5150,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u120 Z2794 120),Z7182,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z560,(R (R Z3990 u8 8) u72 72),Z560,Z560⟩,⟨(R Z1197 u88 88),Z4614,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u101 Z2304 101),Z5462,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2981 121),(R (R Z7361 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z701,Z4136,Z701,Z701⟩,⟨Z1487,(R (R Z4761 u8 8) u72 72),Z1487,Z1487⟩,⟨Z2448,Z6800,Z2448,Z2448⟩,⟨Z3257,(R (R Z7527 u34 34) u98 98),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3469,(R (R Z7767 u34 34) u98 98),(R u1 Z37 1)⟩,⟨(R u65 Z868 65),Z4334,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R Z1865 u98 98),(R (R Z4896 u8 8) u72 72),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2647,(R (R Z6988 u30 30) u94 94),Z2647,Z2647⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3776,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1044,Z4502,Z1044,Z1044⟩,⟨(R Z2220 u123 123),Z5180,(R Z2220 u123 123),(R Z2220 u123 123)⟩,⟨Z2850,Z7210,Z2850,Z2850⟩⟩,⟨⟨Z602,(R (R Z4022 u8 8) u72 72),Z602,Z602⟩,⟨(R (R Z1332 u25 25) u30 30),Z4652,(R (R Z1332 u25 25) u30 30),(R (R Z1332 u25 25) u30 30)⟩,⟨Z2358,Z5715,Z2358,Z2358⟩,⟨Z3097,Z7422,Z3097,Z3097⟩⟩,⟨⟨Z728,Z4172,Z728,Z728⟩,⟨(R u27 Z1571 27),(R (R Z4782 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2467,(R (R Z6841 u34 34) u98 98),Z2467,Z2467⟩,⟨Z3283,(R (R Z7593 u34 34) u98 98),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3564,Z7823,(R u65 Z115 65)⟩,⟨Z918,Z4370,Z918,Z918⟩,⟨(R u38 (R u37 Z1914 37) 38),Z5064,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u120 Z2680 120),Z7021,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z481,Z3825,Z481,Z481⟩,⟨(R u24 Z1099 24),Z4536,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2237,Z5321,Z2237,Z2237⟩,⟨(R u120 (R Z2911 u88 88) 120),(R (R Z7254 u34 34) u98 98),(R u120 (R Z2911 u88 88) 120),(R u120 (R Z2911 u88 88) 120)⟩⟩,⟨⟨Z618,Z4062,Z618,Z618⟩,⟨(R u91 Z1387 91),Z4692,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2389,Z5822,Z2389,Z2389⟩,⟨(R u121 Z3143 121),Z7454,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z761,Z4218,Z761,Z761⟩,⟨(R Z1629 u30 30),(R (R Z4800 u8 8) u72 72),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2484,Z6870,Z2484,Z2484⟩,⟨(R u120 Z3307 120),(R (R (R (R Z7692 u30 30) u34 34) u94 94) u98 98),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3619,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u27 Z951 27),Z4418,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z2130,Z5099,Z2130,Z2130⟩,⟨(R u101 Z2740 101),(R (R Z7121 u30 30) u94 94),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z509,Z3875,Z509,Z509⟩,⟨Z1148,Z4572,Z1148,Z1148⟩,⟨Z2260,Z5394,Z2260,Z2260⟩,⟨(R u57 Z2949 57),(R (R Z7321 u30 30) u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z669,Z4098,Z669,Z669⟩,⟨(R u91 Z1422 91),(R (R Z4740 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2432 u103 103),Z6750,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3201,Z7487,Z3201,Z3201⟩⟩,⟨⟨Z784,Z4256,Z784,Z784⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z4823 u8 8) u72 72),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2563,Z6911,Z2563,Z2563⟩,⟨Z3353,(R (R Z7735 u34 34) u98 98),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,(R (R Z7755 u34 34) u98 98),(R u65 Z25 65)⟩,⟨Z822,Z4304,Z822,Z822⟩,⟨Z1837,(R (R Z4867 u8 8) u72 72),Z1837,Z1837⟩,⟨(R Z2618 u59 59),Z6950,(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨(R Z294 u72 72),Z3722,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1019,Z4464,Z1019,Z1019⟩,⟨(R Z2191 u59 59),Z5155,(R Z2191 u59 59),(R Z2191 u59 59)⟩,⟨Z2824,(R (R Z7192 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨Z578,(R (R Z3998 u8 8) u72 72),Z578,Z578⟩,⟨(R u24 Z1202 24),Z4622,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u101 Z2313 101),Z5493,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3069,Z7377,Z3069,Z3069⟩⟩,⟨⟨Z708,Z4146,Z708,Z708⟩,⟨(R (R Z1496 u89 89) u94 94),(R (R Z4767 u8 8) u72 72),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2452,(R (R Z6808 u34 34) u98 98),Z2452,Z2452⟩,⟨(R Z3262 u123 123),Z7532,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,Z7790,(R u1 Z43 1)⟩,⟨Z884,Z4342,Z884,Z884⟩,⟨Z1869,Z4921,Z1869,Z1869⟩,⟨Z2655,(R (R Z6993 u34 34) u98 98),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z434 65),Z3784,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1072,Z4512,Z1072,Z1072⟩,⟨Z2224,Z5191,Z2224,Z2224⟩,⟨(R u120 Z2888 120),Z7223,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z606,(R (R Z4030 u8 8) u72 72),Z606,Z606⟩,⟨(R (R Z1355 u89 89) u94 94),Z4664,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,⟨Z2365,Z5751,Z2365,Z2365⟩,⟨(R Z3101 u123 123),(R (R Z7438 u30 30) u94 94),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z739,Z4186,Z739,Z739⟩,⟨(R u91 Z1585 91),(R (R Z4786 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2471,(R (R Z6845 u34 34) u98 98),Z2471,Z2471⟩,⟨Z3294,Z7598,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3570,Z7836,(R u65 Z125 65)⟩,⟨Z924,Z4386,Z924,Z924⟩,⟨(R u120 Z2054 120),Z5071,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨Z2687,Z7038,Z2687,Z2687⟩⟩,⟨⟨Z491,Z3854,Z491,Z491⟩,⟨(R u24 Z1108 24),Z4548,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2242,Z5366,Z2242,Z2242⟩,⟨(R u57 Z2926 57),Z7274,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4074,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨Z1394,Z4706,Z1394,Z1394⟩,⟨(R (R Z2404 u39 39) u45 45),Z5872,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3155,Z7469,Z3155,Z3155⟩⟩,⟨⟨Z768,Z4226,Z768,Z768⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z4806 u8 8) u72 72),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2488,Z6878,Z2488,Z2488⟩,⟨Z3317,(R (R (R (R Z7696 u30 30) u34 34) u94 94) u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z181,Z3647,Z181,Z181⟩,⟨(R u91 Z970 91),Z4426,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z2141 u34 34),Z5106,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨Z2748,(R (R Z7131 u34 34) u98 98),Z2748,Z2748⟩⟩,⟨⟨(R u27 Z518 27),Z3881,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1160,Z4584,Z1160,Z1160⟩,⟨Z2264,Z5402,Z2264,Z2264⟩,⟨(R u57 Z2953 57),(R (R (R (R Z7343 u30 30) u34 34) u94 94) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z673,Z4110,Z673,Z673⟩,⟨(R u91 Z1426 91),(R (R Z4744 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2436,Z6760,Z2436,Z2436⟩,⟨(R Z3208 u94 94),(R (R (R (R Z7512 u30 30) u34 34) u94 94) u98 98),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z793,Z4264,Z793,Z793⟩,⟨Z1801,(R (R Z4847 u8 8) u72 72),Z1801,Z1801⟩,⟨(R Z2567 u34 34),(R (R Z6922 u34 34) u98 98),(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3372,(R (R Z7739 u34 34) u98 98),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,(R (R Z7744 u34 34) u98 98),(R u1 Z5 1)⟩,⟨(R Z802 u8 8),Z4276,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1815,(R (R Z4852 u8 8) u72 72),Z1815,Z1815⟩,⟨Z2580,Z6927,Z2580,Z2580⟩⟩,⟨⟨(R Z190 u72 72),Z3691,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z980 91),Z4438,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2155,Z5113,Z2155,Z2155⟩,⟨(R u120 Z2780 120),(R (R Z7136 u34 34) u98 98),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z3976 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1188,Z4594,Z1188,Z1188⟩,⟨Z2269,Z5411,Z2269,Z2269⟩,⟨(R u121 Z2974 121),(R (R Z7353 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z682,Z4120,Z682,Z682⟩,⟨Z1446,(R (R Z4752 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2441,(R (R Z6782 u30 30) u94 94),Z2441,Z2441⟩,⟨(R Z3233 u59 59),(R (R Z7518 u30 30) u94 94),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3445,(R (R Z7760 u34 34) u98 98),(R u65 Z30 65)⟩,⟨(R Z828 u72 72),Z4314,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1852,(R (R Z4876 u8 8) u72 72),Z1852,Z1852⟩,⟨Z2632,Z6965,Z2632,Z2632⟩⟩,⟨⟨Z300,Z3757,Z300,Z300⟩,⟨Z1035,Z4474,Z1035,Z1035⟩,⟨Z2198,Z5164,Z2198,Z2198⟩,⟨(R u120 Z2834 120),Z7200,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z589,(R (R Z4008 u8 8) u72 72),Z589,Z589⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z4632,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z2325,Z5552,Z2325,Z2325⟩,⟨(R Z3076 u59 59),(R (R Z7401 u34 34) u98 98),(R Z3076 u59 59),(R Z3076 u59 59)⟩⟩,⟨⟨Z719,Z4156,Z719,Z719⟩,⟨(R u27 Z1558 27),(R (R Z4773 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2460,(R (R Z6830 u30 30) u94 94),Z2460,Z2460⟩,⟨Z3268,(R (R Z7584 u30 30) u94 94),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,Z7803,(R u65 Z67 65)⟩,⟨Z901,Z4352,Z901,Z901⟩,⟨(R u101 Z1902 101),Z5022,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2663,(R (R Z6998 u34 34) u98 98),Z2663,Z2663⟩⟩,⟨⟨(R Z455 u89 89),Z3799,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1091,Z4522,Z1091,Z1091⟩,⟨Z2230,Z5214,Z2230,Z2230⟩,⟨(R u120 Z2897 120),(R (R Z7244 u30 30) u94 94),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z611,(R (R Z4044 u8 8) u72 72),Z611,Z611⟩,⟨(R u27 Z1364 27),Z4674,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2376 u102 102),Z5780,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 Z3112 57),(R (R Z7446 u34 34) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z753,Z4198,Z753,Z753⟩,⟨(R u91 Z1596 91),(R (R Z4791 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2476,Z6851,Z2476,Z2476⟩,⟨Z3300,Z7621,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z139,Z3578,Z139,Z139⟩,⟨Z931,Z4396,Z931,Z931⟩,⟨(R u121 Z2096 121),Z5082,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2693,Z7061,Z2693,Z2693⟩⟩,⟨⟨Z499,Z3862,Z499,Z499⟩,⟨Z1140,Z4558,Z1140,Z1140⟩,⟨Z2253,Z5377,Z2253,Z2253⟩,⟨(R u121 Z2939 121),Z7294,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z651,Z4084,Z651,Z651⟩,⟨(R u27 Z1399 27),Z4730,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2415,Z6725,Z2415,Z2415⟩,⟨(R Z3181 u30 30),Z7475,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z774,Z4242,Z774,Z774⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4815 u8 8) u72 72),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2525 121),Z6895,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3331,(R (R Z7717 u30 30) u94 94),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3386,(R (R Z7748 u34 34) u98 98),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z807,Z4284,Z807,Z807⟩,⟨Z1824,(R (R Z4859 u8 8) u72 72),Z1824,Z1824⟩,⟨(R Z2590 u98 98),Z6939,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3708,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z999,Z4446,Z999,Z999⟩,⟨(R Z2165 u98 98),Z5132,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨Z2788,Z7174,Z2788,Z2788⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z3984 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1194,Z4602,Z1194,Z1194⟩,⟨Z2273,Z5420,Z2273,Z2273⟩,⟨(R u121 Z2978 121),(R (R Z7358 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z694 u30 30),Z4130,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1469 u25 25) u30 30),(R (R Z4757 u8 8) u72 72),(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨Z2445,Z6792,Z2445,Z2445⟩,⟨Z3245,(R (R Z7524 u34 34) u98 98),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3458,(R (R Z7764 u34 34) u98 98),(R u65 Z34 65)⟩,⟨(R u65 Z859 65),Z4326,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1862,(R (R Z4886 u8 8) u72 72),Z1862,Z1862⟩,⟨(R Z2644 u123 123),(R (R Z6983 u30 30) u94 94),(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3763,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R Z1040 u88 88),Z4484,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2214,Z5175,Z2214,Z2214⟩,⟨(R u120 Z2841 120),Z7207,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z596,(R (R Z4016 u8 8) u72 72),Z596,Z596⟩,⟨(R (R Z1329 u25 25) u30 30),Z4646,(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,⟨Z2345,Z5675,Z2345,Z2345⟩,⟨Z3093,Z7414,Z3093,Z3093⟩⟩,⟨⟨(R Z723 u94 94),Z4164,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u27 Z1565 27),(R (R Z4777 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2464,(R (R Z6837 u30 30) u94 94),Z2464,Z2464⟩,⟨Z3276,(R (R Z7590 u34 34) u98 98),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3547,Z7811,(R u1 Z89 1)⟩,⟨Z913,Z4364,Z913,Z913⟩,⟨(R u38 (R u37 Z1908 37) 38),Z5033,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2675,Z7003,Z2675,Z2675⟩⟩,⟨⟨Z472,Z3822,Z472,Z472⟩,⟨Z1095,Z4530,Z1095,Z1095⟩,⟨Z2234,Z5261,Z2234,Z2234⟩,⟨(R u120 (R Z2908 u88 88) 120),(R (R Z7251 u34 34) u98 98),(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨Z615,Z4054,Z615,Z615⟩,⟨(R u91 Z1379 91),Z4686,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2381 u102 102),Z5793,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3137 121),(R (R Z7450 u34 34) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z758,Z4210,Z758,Z758⟩,⟨(R u24 Z1615 24),(R (R Z4796 u8 8) u72 72),(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨Z2480,Z6865,Z2480,Z2480⟩,⟨(R u120 Z3304 120),(R (R (R (R Z7689 u30 30) u34 34) u94 94) u98 98),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3613,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z935,Z4410,Z935,Z935⟩,⟨(R u121 Z2109 121),Z5090,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u101 Z2734 101),(R (R Z7085 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z506,Z3868,Z506,Z506⟩,⟨(R (R Z1145 u88 88) u94 94),Z4566,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2257,Z5383,Z2257,Z2257⟩,⟨Z2946,Z7301,Z2946,Z2946⟩⟩,⟨⟨Z665,Z4092,Z665,Z665⟩,⟨(R u27 Z1403 27),(R (R Z4735 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2427,Z6744,Z2427,Z2427⟩,⟨Z3195,Z7479,Z3195,Z3195⟩⟩,⟨⟨Z778,Z4250,Z778,Z778⟩,⟨Z1773,(R (R Z4819 u8 8) u72 72),Z1773,Z1773⟩,⟨Z2541,Z6903,Z2541,Z2541⟩,⟨Z3341,(R (R Z7728 u30 30) u94 94),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,(R (R Z7752 u34 34) u98 98),(R u65 Z22 65)⟩,⟨Z815,Z4292,Z815,Z815⟩,⟨Z1828,(R (R Z4863 u8 8) u72 72),Z1828,Z1828⟩,⟨Z2594,Z6946,Z2594,Z2594⟩⟩,⟨⟨Z247,Z3718,Z247,Z247⟩,⟨(R u24 Z1008 24),Z4458,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2170,Z5151,Z2170,Z2170⟩,⟨Z2797,Z7183,Z2797,Z2797⟩⟩,⟨⟨Z565,(R (R Z3992 u8 8) u72 72),Z565,Z565⟩,⟨(R Z1198 u88 88),Z4616,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u101 Z2307 101),Z5463,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2982 121),Z7366,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z702,Z4138,Z702,Z702⟩,⟨Z1493,(R (R Z4762 u8 8) u72 72),Z1493,Z1493⟩,⟨Z2449,Z6801,Z2449,Z2449⟩,⟨(R Z3258 u123 123),(R (R Z7528 u34 34) u98 98),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3472,(R (R Z7768 u34 34) u98 98),(R u1 Z38 1)⟩,⟨(R u65 Z875 65),Z4336,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R Z1866 u98 98),(R (R Z4901 u8 8) u72 72),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2649,(R (R Z6989 u30 30) u94 94),Z2649,Z2649⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3778,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4504,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R Z2221 u123 123),Z5182,(R Z2221 u123 123),(R Z2221 u123 123)⟩,⟨(R Z2858 u103 103),Z7211,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z603,(R (R Z4024 u8 8) u72 72),Z603,Z603⟩,⟨Z1347,Z4654,Z1347,Z1347⟩,⟨Z2359,Z5736,Z2359,Z2359⟩,⟨Z3098,(R (R (R (R Z7434 u30 30) u34 34) u94 94) u98 98),Z3098,Z3098⟩⟩,⟨⟨Z733,Z4178,Z733,Z733⟩,⟨(R u27 Z1572 27),(R (R Z4783 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2468,(R (R Z6842 u34 34) u98 98),Z2468,Z2468⟩,⟨Z3291,(R (R Z7594 u34 34) u98 98),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3566,Z7826,(R u65 Z116 65)⟩,⟨Z920,Z4372,Z920,Z920⟩,⟨(R u38 (R u37 Z1915 37) 38),Z5065,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u120 Z2684 120),Z7022,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z486,Z3830,Z486,Z486⟩,⟨Z1101,Z4542,Z1101,Z1101⟩,⟨Z2239,Z5333,Z2239,Z2239⟩,⟨(R u57 Z2916 57),(R (R Z7255 u34 34) u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z621,Z4066,Z621,Z621⟩,⟨(R u91 Z1388 91),Z4700,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2392,Z5851,Z2392,Z2392⟩,⟨(R u121 Z3144 121),Z7455,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z764,Z4220,Z764,Z764⟩,⟨Z1642,(R (R Z4802 u8 8) u72 72),Z1642,Z1642⟩,⟨Z2485,Z6872,Z2485,Z2485⟩,⟨(R u120 Z3308 120),(R (R (R (R Z7693 u30 30) u34 34) u94 94) u98 98),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3620,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u27 Z954 27),Z4420,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z2138 u34 34),Z5100,(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨(R u101 Z2742 101),(R (R Z7128 u34 34) u98 98),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z510,Z3876,Z510,Z510⟩,⟨(R u24 Z1151 24),Z4578,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2261,Z5397,Z2261,Z2261⟩,⟨(R u57 Z2950 57),(R (R Z7322 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z670,Z4100,Z670,Z670⟩,⟨(R u91 Z1423 91),(R (R Z4741 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2433 u103 103),(R (R Z6754 u34 34) u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3205,(R (R Z7490 u30 30) u94 94),Z3205,Z3205⟩⟩,⟨⟨Z787,Z4258,Z787,Z787⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z4840 u8 8) u72 72),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R Z2564 u34 34),Z6913,(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3355,(R (R Z7736 u34 34) u98 98),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3437,(R (R Z7756 u34 34) u98 98),(R u65 Z26 65)⟩,⟨(R Z824 u72 72),Z4306,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1838,(R (R Z4868 u8 8) u72 72),Z1838,Z1838⟩,⟨Z2623,Z6956,Z2623,Z2623⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3750,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1025,Z4466,Z1025,Z1025⟩,⟨(R Z2193 u59 59),Z5158,(R Z2193 u59 59),(R Z2193 u59 59)⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),Z7195,(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z579,(R (R Z4000 u8 8) u72 72),Z579,Z579⟩,⟨(R u24 Z1203 24),Z4624,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u101 Z2316 101),Z5506,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3070,Z7378,Z3070,Z3070⟩⟩,⟨⟨Z710,Z4148,Z710,Z710⟩,⟨(R (R Z1498 u89 89) u94 94),(R (R Z4768 u8 8) u72 72),(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨Z2453,Z6812,Z2453,Z2453⟩,⟨(R Z3263 u123 123),Z7539,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3508,Z7797,(R u65 Z62 65)⟩,⟨Z894,Z4344,Z894,Z894⟩,⟨(R Z1870 u98 98),Z4922,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2656,(R (R Z6994 u34 34) u98 98),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z437 65),Z3786,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1077,Z4514,Z1077,Z1077⟩,⟨Z2225,Z5192,Z2225,Z2225⟩,⟨(R u120 Z2890 120),(R (R (R (R Z7238 u30 30) u34 34) u94 94) u98 98),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z607,(R (R Z4032 u8 8) u72 72),Z607,Z607⟩,⟨(R (R Z1356 u89 89) u94 94),Z4666,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨Z2367,Z5752,Z2367,Z2367⟩,⟨(R Z3102 u123 123),(R (R Z7440 u30 30) u94 94),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨Z747,Z4188,Z747,Z747⟩,⟨(R u91 Z1586 91),(R (R Z4787 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2472,(R (R Z6846 u34 34) u98 98),Z2472,Z2472⟩,⟨(R u120 Z3295 120),Z7612,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,Z7844,(R u65 Z126 65)⟩,⟨Z925,Z4388,Z925,Z925⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z5072,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2688,(R (R Z7043 u34 34) u98 98),Z2688,Z2688⟩⟩,⟨⟨Z492,Z3858,Z492,Z492⟩,⟨(R u24 Z1111 24),Z4550,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2243,Z5370,Z2243,Z2243⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7276,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z645,Z4076,Z645,Z645⟩,⟨(R u27 Z1395 27),Z4708,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2406 u39 39) u45 45),Z6714,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3158,Z7470,Z3158,Z3158⟩⟩,⟨⟨Z770,Z4228,Z770,Z770⟩,⟨(R Z1655 u94 94),(R (R Z4807 u8 8) u72 72),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u57 Z2490 57),Z6885,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3319,(R (R Z7699 u30 30) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z182,Z3649,Z182,Z182⟩,⟨(R u91 Z971 91),Z4428,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z2143 u34 34),Z5107,(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨Z2753,(R (R Z7132 u34 34) u98 98),Z2753,Z2753⟩⟩,⟨⟨(R u27 Z522 27),Z3882,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1164,Z4586,Z1164,Z1164⟩,⟨Z2265,Z5403,Z2265,Z2265⟩,⟨(R u57 Z2954 57),(R (R Z7346 u30 30) u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z675,Z4112,Z675,Z675⟩,⟨(R u91 Z1427 91),(R (R Z4748 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2437,Z6766,Z2437,Z2437⟩,⟨(R Z3209 u94 94),(R (R Z7513 u30 30) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z796,Z4266,Z796,Z796⟩,⟨Z1811,(R (R Z4848 u8 8) u72 72),Z1811,Z1811⟩,⟨Z2568,Z6923,Z2568,Z2568⟩,⟨Z3373,(R (R Z7740 u34 34) u98 98),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3382,(R (R Z7745 u34 34) u98 98),(R u1 Z6 1)⟩,⟨(R Z803 u8 8),Z4278,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1817 u103 103),(R (R Z4856 u8 8) u72 72),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2582,(R (R Z6935 u30 30) u94 94),Z2582,Z2582⟩⟩,⟨⟨Z191,Z3692,Z191,Z191⟩,⟨(R u91 Z982 91),Z4440,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2156,Z5114,Z2156,Z2156⟩,⟨(R u120 Z2781 120),Z7148,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z3978 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1189,Z4596,Z1189,Z1189⟩,⟨Z2270,Z5415,Z2270,Z2270⟩,⟨(R u121 Z2975 121),(R (R Z7354 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z684,Z4122,Z684,Z684⟩,⟨Z1447,(R (R Z4753 u8 8) u72 72),Z1447,Z1447⟩,⟨Z2442,(R (R Z6783 u34 34) u98 98),Z2442,Z2442⟩,⟨(R Z3234 u59 59),(R (R Z7519 u30 30) u94 94),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3446,(R (R Z7761 u34 34) u98 98),(R u65 Z31 65)⟩,⟨(R Z829 u72 72),Z4316,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1853,(R (R Z4880 u8 8) u72 72),Z1853,Z1853⟩,⟨Z2639,Z6968,Z2639,Z2639⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3758,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R Z1036 u88 88),Z4478,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2201,Z5165,Z2201,Z2201⟩,⟨(R u120 Z2836 120),Z7201,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z590,(R (R Z4010 u8 8) u72 72),Z590,Z590⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z4640,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2329,Z5558,Z2329,Z2329⟩,⟨(R Z3077 u59 59),Z7405,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨(R Z720 u94 94),Z4158,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u27 Z1559 27),(R (R Z4774 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2461,(R (R Z6832 u30 30) u94 94),Z2461,Z2461⟩,⟨Z3270,(R (R Z7586 u30 30) u94 94),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3525,Z7804,(R u65 Z69 65)⟩,⟨Z906,Z4358,Z906,Z906⟩,⟨(R u101 Z1903 101),Z5023,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2667,(R (R Z6999 u34 34) u98 98),Z2667,Z2667⟩⟩,⟨⟨Z459,Z3811,Z459,Z459⟩,⟨Z1092,Z4524,Z1092,Z1092⟩,⟨Z2231,Z5215,Z2231,Z2231⟩,⟨(R u120 Z2899 120),(R (R Z7248 u34 34) u98 98),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z612,(R (R Z4046 u8 8) u72 72),Z612,Z612⟩,⟨(R u27 Z1371 27),Z4676,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2377 u102 102),Z5786,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 Z3118 57),(R (R Z7447 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z754,Z4200,Z754,Z754⟩,⟨(R u91 Z1597 91),(R (R Z4792 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2477,Z6852,Z2477,Z2477⟩,⟨(R u120 Z3301 120),Z7628,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨Z141,Z3589,Z141,Z141⟩,⟨Z932,Z4400,Z932,Z932⟩,⟨(R u121 Z2100 121),Z5083,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2697,(R (R Z7072 u34 34) u98 98),Z2697,Z2697⟩⟩,⟨⟨Z500,Z3863,Z500,Z500⟩,⟨(R (R Z1142 u88 88) u94 94),Z4560,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2254,Z5379,Z2254,Z2254⟩,⟨(R u121 Z2940 121),(R (R Z7296 u30 30) u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z654,Z4086,Z654,Z654⟩,⟨(R u27 Z1400 27),Z4732,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2418,Z6727,Z2418,Z2418⟩,⟨Z3186,Z7476,Z3186,Z3186⟩⟩,⟨⟨Z775,Z4244,Z775,Z775⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4816 u8 8) u72 72),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2529 121),Z6897,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3333,(R (R Z7719 u30 30) u94 94),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3388,(R (R Z7749 u34 34) u98 98),(R u65 Z19 65)⟩,⟨Z809,Z4286,Z809,Z809⟩,⟨Z1825,(R (R Z4860 u8 8) u72 72),Z1825,Z1825⟩,⟨(R Z2591 u98 98),Z6940,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3712,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u24 Z1001 24),Z4448,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z2167 u98 98),Z5135,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u120 Z2790 120),(R (R Z7177 u30 30) u94 94),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z3986 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1195 u88 88),Z4604,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2274,Z5457,Z2274,Z2274⟩,⟨(R u121 Z2979 121),(R (R Z7359 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z698,Z4132,Z698,Z698⟩,⟨(R (R Z1470 u25 25) u30 30),(R (R Z4758 u8 8) u72 72),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨Z2446,(R (R Z6795 u30 30) u94 94),Z2446,Z2446⟩,⟨Z3247,(R (R Z7525 u34 34) u98 98),Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z35,Z3460,(R (R Z7765 u34 34) u98 98),Z35⟩,⟨(R u65 Z862 65),Z4328,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1863,(R (R Z4887 u8 8) u72 72),Z1863,Z1863⟩,⟨(R Z2645 u123 123),(R (R Z6985 u30 30) u94 94),(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨Z343,Z3764,Z343,Z343⟩,⟨(R Z1041 u88 88),Z4486,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z2217 u123 123),Z5176,(R Z2217 u123 123),(R Z2217 u123 123)⟩,⟨Z2845,Z7208,Z2845,Z2845⟩⟩,⟨⟨Z598,(R (R Z4018 u8 8) u72 72),Z598,Z598⟩,⟨(R (R Z1330 u25 25) u30 30),Z4648,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨Z2348,Z5677,Z2348,Z2348⟩,⟨Z3094,Z7417,Z3094,Z3094⟩⟩,⟨⟨Z724,Z4168,Z724,Z724⟩,⟨(R u27 Z1566 27),(R (R Z4778 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2465,(R (R Z6839 u34 34) u98 98),Z2465,Z2465⟩,⟨Z3277,(R (R Z7591 u34 34) u98 98),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3550,Z7818,(R u1 Z92 1)⟩,⟨Z914,Z4366,Z914,Z914⟩,⟨(R u38 (R u37 Z1909 37) 38),Z5039,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨(R u120 Z2678 120),Z7016,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z475,Z3823,Z475,Z475⟩,⟨(R u24 Z1096 24),Z4532,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2235,Z5282,Z2235,Z2235⟩,⟨(R u120 (R Z2909 u88 88) 120),(R (R Z7252 u34 34) u98 98),(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨Z616,Z4058,Z616,Z616⟩,⟨(R u91 Z1380 91),Z4688,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,Z5799,Z2382,Z2382⟩,⟨(R u121 Z3138 121),(R (R Z7451 u34 34) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z759,Z4212,Z759,Z759⟩,⟨Z1616,(R (R Z4797 u8 8) u72 72),Z1616,Z1616⟩,⟨Z2481,Z6867,Z2481,Z2481⟩,⟨(R u120 Z3305 120),(R (R (R (R Z7690 u30 30) u34 34) u94 94) u98 98),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3615,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u27 Z941 27),Z4412,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2112,Z5093,Z2112,Z2112⟩,⟨(R u101 Z2736 101),(R (R Z7097 u34 34) u98 98),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z507,Z3873,Z507,Z507⟩,⟨(R Z1146 u94 94),Z4568,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2258,Z5387,Z2258,Z2258⟩,⟨(R u57 Z2947 57),(R (R Z7309 u30 30) u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z666,Z4094,Z666,Z666⟩,⟨(R u27 Z1404 27),(R (R Z4736 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2429 u103 103),Z6748,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3196,Z7483,Z3196,Z3196⟩⟩,⟨⟨Z780,Z4252,Z780,Z780⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z4820 u8 8) u72 72),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2554,(R (R Z6906 u30 30) u94 94),Z2554,Z2554⟩,⟨Z3351,(R (R Z7733 u34 34) u98 98),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,(R (R Z7753 u34 34) u98 98),(R u65 Z23 65)⟩,⟨Z816,Z4294,Z816,Z816⟩,⟨Z1835,(R (R Z4865 u8 8) u72 72),Z1835,Z1835⟩,⟨Z2600,(R (R Z6948 u30 30) u94 94),Z2600,Z2600⟩⟩,⟨⟨(R u38 Z267 38),Z3719,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1013,Z4460,Z1013,Z1013⟩,⟨Z2175,Z5152,Z2175,Z2175⟩,⟨(R Z2804 u102 102),Z7184,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z570,(R (R Z3994 u8 8) u72 72),Z570,Z570⟩,⟨(R Z1199 u88 88),Z4618,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z2310 101),Z5481,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2998,Z7367,Z2998,Z2998⟩⟩,⟨⟨Z704,Z4140,Z704,Z704⟩,⟨(R (R Z1494 u89 89) u94 94),(R (R Z4765 u8 8) u72 72),(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,⟨Z2450,Z6802,Z2450,Z2450⟩,⟨(R Z3259 u123 123),(R (R Z7529 u34 34) u98 98),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3475,Z7769,(R u1 Z40 1)⟩,⟨(R Z878 u89 89),Z4338,(R Z878 u89 89),(R Z878 u89 89)⟩,⟨(R Z1867 u98 98),(R (R Z4902 u8 8) u72 72),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2650,(R (R Z6990 u30 30) u94 94),Z2650,Z2650⟩⟩,⟨⟨(R Z352 u103 103),Z3780,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1069,Z4508,Z1069,Z1069⟩,⟨(R Z2222 u123 123),Z5184,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u120 Z2886 120),(R (R Z7217 u34 34) u98 98),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z604,(R (R Z4026 u8 8) u72 72),Z604,Z604⟩,⟨Z1353,Z4656,Z1353,Z1353⟩,⟨Z2361,Z5737,Z2361,Z2361⟩,⟨(R Z3099 u123 123),(R (R Z7435 u30 30) u94 94),(R Z3099 u123 123),(R Z3099 u123 123)⟩⟩,⟨⟨Z737,Z4180,Z737,Z737⟩,⟨(R u91 Z1580 91),(R (R Z4784 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2469,(R (R Z6843 u34 34) u98 98),Z2469,Z2469⟩,⟨(R u120 Z3292 120),(R (R Z7595 u34 34) u98 98),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3568,Z7827,(R u65 Z117 65)⟩,⟨Z922,Z4380,Z922,Z922⟩,⟨Z2011,Z5066,Z2011,Z2011⟩,⟨(R u120 Z2685 120),Z7023,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z488,Z3833,Z488,Z488⟩,⟨Z1105,Z4544,Z1105,Z1105⟩,⟨Z2240,Z5354,Z2240,Z2240⟩,⟨(R u57 Z2917 57),(R (R Z7256 u34 34) u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4068,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1390 91),Z4702,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2401,Z5852,Z2401,Z2401⟩,⟨(R u121 Z3149 121),Z7457,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z765,Z4222,Z765,Z765⟩,⟨Z1651,(R (R Z4803 u8 8) u72 72),Z1651,Z1651⟩,⟨Z2486,Z6873,Z2486,Z2486⟩,⟨(R u120 Z3310 120),(R (R (R (R Z7694 u30 30) u34 34) u94 94) u98 98),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨Z175,Z3642,Z175,Z175⟩,⟨(R u91 Z964 91),Z4422,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z2139 u34 34),Z5101,(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨(R u101 Z2745 101),(R (R Z7129 u34 34) u98 98),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z511,Z3879,Z511,Z511⟩,⟨(R u24 Z1152 24),Z4580,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2262,Z5400,Z2262,Z2262⟩,⟨(R u57 Z2951 57),Z7323,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z671,Z4102,Z671,Z671⟩,⟨(R u91 Z1424 91),(R (R Z4742 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2434 u103 103),Z6758,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R Z3206 u94 94),(R (R Z7491 u34 34) u98 98),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z789,Z4260,Z789,Z789⟩,⟨Z1799,(R (R Z4842 u8 8) u72 72),Z1799,Z1799⟩,⟨(R Z2565 u34 34),Z6917,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3357,(R (R Z7737 u34 34) u98 98),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3439,(R (R Z7757 u34 34) u98 98),(R u65 Z27 65)⟩,⟨(R Z825 u72 72),Z4308,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1849,(R (R Z4869 u8 8) u72 72),Z1849,Z1849⟩,⟨Z2626,(R (R Z6960 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3752,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1029,Z4468,Z1029,Z1029⟩,⟨(R Z2194 u59 59),Z5159,(R Z2194 u59 59),(R Z2194 u59 59)⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),Z7196,(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z580,(R (R Z4002 u8 8) u72 72),Z580,Z580⟩,⟨(R u24 Z1206 24),Z4626,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z2317 101),Z5507,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3073 u59 59),Z7382,(R Z3073 u59 59),(R Z3073 u59 59)⟩⟩,⟨⟨Z712,Z4150,Z712,Z712⟩,⟨(R Z1499 u89 89),(R (R Z4769 u8 8) u72 72),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2454,Z6813,Z2454,Z2454⟩,⟨Z3264,Z7553,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3512,Z7798,(R u65 Z63 65)⟩,⟨Z895,Z4346,Z895,Z895⟩,⟨(R u101 Z1898 101),Z4927,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2657,(R (R Z6995 u34 34) u98 98),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z441 65),Z3787,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1081,Z4516,Z1081,Z1081⟩,⟨Z2226,Z5199,Z2226,Z2226⟩,⟨(R u120 Z2891 120),(R (R Z7239 u30 30) u94 94),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z608,(R (R Z4038 u8 8) u72 72),Z608,Z608⟩,⟨(R Z1357 u89 89),Z4668,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2368,Z5767,Z2368,Z2368⟩,⟨(R Z3103 u123 123),(R (R Z7442 u30 30) u94 94),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z749,Z4190,Z749,Z749⟩,⟨(R u91 Z1590 91),(R (R Z4788 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2473,(R (R Z6847 u34 34) u98 98),Z2473,Z2473⟩,⟨Z3297,Z7613,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,Z7845,(R u65 Z127 65)⟩,⟨Z927,Z4390,Z927,Z927⟩,⟨Z2064,Z5078,Z2064,Z2064⟩,⟨(R u120 Z2690 120),Z7046,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z496,Z3859,Z496,Z496⟩,⟨Z1127,Z4552,Z1127,Z1127⟩,⟨Z2250,Z5371,Z2250,Z2250⟩,⟨(R u121 Z2931 121),Z7277,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z647,Z4078,Z647,Z647⟩,⟨(R u27 Z1396 27),Z4724,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2411,Z6715,Z2411,Z2411⟩,⟨Z3160,Z7472,Z3160,Z3160⟩⟩,⟨⟨Z771,Z4230,Z771,Z771⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z4810 u8 8) u72 72),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u57 Z2503 57),(R (R Z6890 u30 30) u94 94),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3320,(R (R Z7701 u30 30) u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z187,Z3651,Z187,Z187⟩,⟨(R u91 Z973 91),Z4430,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2144,Z5108,Z2144,Z2144⟩,⟨(R u38 Z2770 38),(R (R Z7133 u34 34) u98 98),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u27 Z531 27),Z3883,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1167,Z4588,Z1167,Z1167⟩,⟨Z2266,Z5405,Z2266,Z2266⟩,⟨(R u57 Z2955 57),(R (R Z7347 u30 30) u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z676,Z4114,Z676,Z676⟩,⟨(R u91 Z1428 91),(R (R Z4749 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2438,(R (R Z6769 u34 34) u98 98),Z2438,Z2438⟩,⟨(R Z3210 u94 94),(R (R Z7515 u30 30) u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R Z798 u8 8),Z4270,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1812 u103 103),(R (R Z4849 u8 8) u72 72),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2571,Z6924,Z2571,Z2571⟩,⟨Z3375,(R (R Z7741 u34 34) u98 98),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3384,(R (R Z7746 u34 34) u98 98),(R u1 Z9 1)⟩,⟨Z804,Z4280,Z804,Z804⟩,⟨Z1818,(R (R Z4857 u8 8) u72 72),Z1818,Z1818⟩,⟨Z2585,(R (R Z6936 u34 34) u98 98),Z2585,Z2585⟩⟩,⟨⟨(R Z192 u72 72),Z3694,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z985,Z4442,Z985,Z985⟩,⟨Z2162,Z5129,Z2162,Z2162⟩,⟨(R u120 Z2783 120),Z7153,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z3980 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1190,Z4598,Z1190,Z1190⟩,⟨Z2271,Z5416,Z2271,Z2271⟩,⟨(R u121 Z2976 121),(R (R Z7356 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z686,Z4124,Z686,Z686⟩,⟨Z1461,(R (R Z4755 u8 8) u72 72),Z1461,Z1461⟩,⟨Z2443,Z6784,Z2443,Z2443⟩,⟨(R Z3236 u59 59),(R (R Z7522 u34 34) u98 98),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3449,(R (R Z7762 u34 34) u98 98),(R u65 Z32 65)⟩,⟨(R u1 Z836 1),Z4318,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1854,(R (R Z4881 u8 8) u72 72),Z1854,Z1854⟩,⟨(R Z2641 u123 123),Z6970,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3760,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R Z1037 u88 88),Z4480,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2203,Z5171,Z2203,Z2203⟩,⟨(R u120 Z2837 120),(R (R Z7204 u30 30) u94 94),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z591,(R (R Z4012 u8 8) u72 72),Z591,Z591⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z4642,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨Z2341,Z5569,Z2341,Z2341⟩,⟨Z3090,Z7408,Z3090,Z3090⟩⟩,⟨⟨(R Z721 u94 94),Z4160,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u27 Z1560 27),(R (R Z4775 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2462,(R (R Z6833 u30 30) u94 94),Z2462,Z2462⟩,⟨Z3271,(R (R Z7588 u34 34) u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3545,Z7807,(R Z87 u98 98)⟩,⟨Z910,Z4360,Z910,Z910⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5026,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R Z2672 u56 56),(R (R Z7000 u34 34) u98 98),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z460,Z3818,Z460,Z460⟩,⟨Z1093,Z4526,Z1093,Z1093⟩,⟨Z2232,Z5221,Z2232,Z2232⟩,⟨(R u120 Z2902 120),(R (R Z7249 u34 34) u98 98),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z613,(R (R Z4048 u8 8) u72 72),Z613,Z613⟩,⟨(R u27 Z1372 27),Z4682,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2379 u102 102),Z5789,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3132 121),(R (R Z7448 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z755,Z4202,Z755,Z755⟩,⟨(R u91 Z1598 91),(R (R Z4793 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2478,Z6856,Z2478,Z2478⟩,⟨Z3302,Z7629,Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z161,Z3591,Z161,Z161⟩,⟨Z933,Z4402,Z933,Z933⟩,⟨(R u121 Z2102 121),Z5085,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u101 Z2729 101),Z7075,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z501,Z3864,Z501,Z501⟩,⟨(R (R Z1143 u88 88) u94 94),Z4562,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2255,Z5381,Z2255,Z2255⟩,⟨(R u121 Z2942 121),(R (R Z7297 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z660,Z4088,Z660,Z660⟩,⟨(R u27 Z1401 27),(R (R Z4733 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2421,Z6731,Z2421,Z2421⟩,⟨Z3187,Z7477,Z3187,Z3187⟩⟩,⟨⟨Z776,Z4246,Z776,Z776⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z4817 u8 8) u72 72),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2532 121),Z6901,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3337,(R (R Z7721 u30 30) u94 94),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3390,(R (R Z7750 u34 34) u98 98),(R u65 Z20 65)⟩,⟨Z810,Z4288,Z810,Z810⟩,⟨Z1826,(R (R Z4861 u8 8) u72 72),Z1826,Z1826⟩,⟨(R Z2592 u98 98),Z6942,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3713,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 Z1002 24),Z4450,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z2168 u98 98),Z5137,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u120 Z2792 120),Z7181,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z3988 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1196 u88 88),Z4612,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2275,Z5461,Z2275,Z2275⟩,⟨(R u121 Z2980 121),(R (R Z7360 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z699,Z4134,Z699,Z699⟩,⟨(R Z1473 u25 25),(R (R Z4759 u8 8) u72 72),(R Z1473 u25 25),(R Z1473 u25 25)⟩,⟨Z2447,(R (R Z6796 u34 34) u98 98),Z2447,Z2447⟩,⟨Z3251,(R (R Z7526 u34 34) u98 98),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,(R (R Z7766 u34 34) u98 98),(R u1 Z36 1)⟩,⟨(R u65 Z866 65),Z4330,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1864,(R (R Z4888 u8 8) u72 72),Z1864,Z1864⟩,⟨(R Z2646 u123 123),(R (R Z6986 u30 30) u94 94),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3775,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1042,Z4494,Z1042,Z1042⟩,⟨(R Z2219 u123 123),Z5177,(R Z2219 u123 123),(R Z2219 u123 123)⟩,⟨Z2847,Z7209,Z2847,Z2847⟩⟩,⟨⟨Z600,(R (R Z4020 u8 8) u72 72),Z600,Z600⟩,⟨(R Z1331 u25 25),Z4650,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2356,Z5714,Z2356,Z2356⟩,⟨Z3095,Z7421,Z3095,Z3095⟩⟩,⟨⟨Z726,Z4170,Z726,Z726⟩,⟨(R u27 Z1570 27),(R (R Z4781 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2466,(R (R Z6840 u34 34) u98 98),Z2466,Z2466⟩,⟨Z3280,(R (R Z7592 u34 34) u98 98),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3563,Z7822,(R u1 Z101 1)⟩,⟨Z916,Z4368,Z916,Z916⟩,⟨(R u38 (R u37 Z1913 37) 38),Z5059,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u120 Z2679 120),Z7018,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z478,Z3824,Z478,Z478⟩,⟨(R u24 Z1098 24),Z4534,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2236,Z5292,Z2236,Z2236⟩,⟨(R u120 (R Z2910 u88 88) 120),(R (R Z7253 u34 34) u98 98),(R u120 (R Z2910 u88 88) 120),(R u120 (R Z2910 u88 88) 120)⟩⟩,⟨⟨Z617,Z4060,Z617,Z617⟩,⟨(R u91 Z1381 91),Z4690,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2388,Z5820,Z2388,Z2388⟩,⟨(R u121 Z3142 121),(R (R Z7452 u34 34) u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z760,Z4214,Z760,Z760⟩,⟨(R u24 Z1626 24),(R (R Z4798 u8 8) u72 72),(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2482,Z6869,Z2482,Z2482⟩,⟨Z3306,(R (R (R (R Z7691 u30 30) u34 34) u94 94) u98 98),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z165,Z3616,Z165,Z165⟩,⟨(R u27 Z945 27),Z4416,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2117,Z5095,Z2117,Z2117⟩,⟨(R u101 Z2738 101),(R (R (R (R Z7118 u30 30) u34 34) u94 94) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z508,Z3874,Z508,Z508⟩,⟨(R (R Z1147 u88 88) u94 94),Z4570,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2259,Z5390,Z2259,Z2259⟩,⟨(R u57 Z2948 57),(R (R Z7310 u34 34) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z668,Z4096,Z668,Z668⟩,⟨(R u91 Z1421 91),(R (R Z4737 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2430 u103 103),Z6749,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3198,Z7485,Z3198,Z3198⟩⟩,⟨⟨Z783,Z4254,Z783,Z783⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z4821 u8 8) u72 72),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R Z2562 u34 34),(R (R Z6907 u34 34) u98 98),(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3352,(R (R Z7734 u34 34) u98 98),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,(R (R Z7754 u34 34) u98 98),(R u65 Z24 65)⟩,⟨Z819,Z4296,Z819,Z819⟩,⟨Z1836,(R (R Z4866 u8 8) u72 72),Z1836,Z1836⟩,⟨(R Z2616 u59 59),(R (R Z6949 u34 34) u98 98),(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3721,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1018,Z4462,Z1018,Z1018⟩,⟨Z2181,Z5154,Z2181,Z2181⟩,⟨Z2806,(R (R Z7191 u30 30) u94 94),Z2806,Z2806⟩⟩,⟨⟨Z576,(R (R Z3996 u8 8) u72 72),Z576,Z576⟩,⟨Z1200,Z4620,Z1200,Z1200⟩,⟨(R u101 Z2311 101),Z5487,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3052,Z7370,Z3052,Z3052⟩⟩,⟨⟨Z706,Z4142,Z706,Z706⟩,⟨(R (R Z1495 u89 89) u94 94),(R (R Z4766 u8 8) u72 72),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2451,Z6803,Z2451,Z2451⟩,⟨(R Z3260 u123 123),(R (R Z7530 u34 34) u98 98),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3483,Z7778,(R u1 Z41 1)⟩,⟨Z883,Z4340,Z883,Z883⟩,⟨(R Z1868 u98 98),(R (R Z4903 u8 8) u72 72),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2651,(R (R Z6992 u34 34) u98 98),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z411 1),Z3783,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1070,Z4510,Z1070,Z1070⟩,⟨Z2223,Z5190,Z2223,Z2223⟩,⟨(R u120 Z2887 120),Z7221,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z605,(R (R Z4028 u8 8) u72 72),Z605,Z605⟩,⟨(R (R Z1354 u89 89) u94 94),Z4662,(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,⟨Z2362,Z5750,Z2362,Z2362⟩,⟨(R Z3100 u123 123),(R (R Z7437 u30 30) u94 94),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z738,Z4184,Z738,Z738⟩,⟨(R u91 Z1584 91),(R (R Z4785 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2470,(R (R Z6844 u34 34) u98 98),Z2470,Z2470⟩,⟨Z3293,(R (R Z7596 u34 34) u98 98),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3569,Z7833,(R u65 Z118 65)⟩,⟨Z923,Z4382,Z923,Z923⟩,⟨(R (R (R Z2036 u8 8) u39 39) u56 56),Z5067,(R (R (R Z2036 u8 8) u39 39) u56 56),(R (R (R Z2036 u8 8) u39 39) u56 56)⟩,⟨(R u120 Z2686 120),Z7030,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z489,Z3835,Z489,Z489⟩,⟨(R u24 Z1107 24),Z4546,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2241,Z5363,Z2241,Z2241⟩,⟨(R u57 Z2924 57),Z7268,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4070,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4704,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R (R Z2403 u39 39) u45 45),Z5854,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨(R u121 Z3150 121),Z7468,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z766,Z4224,Z766,Z766⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z4805 u8 8) u72 72),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2487,Z6874,Z2487,Z2487⟩,⟨Z3313,(R (R (R (R Z7695 u30 30) u34 34) u94 94) u98 98),Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z176,Z3645,Z176,Z176⟩,⟨(R u91 Z967 91),Z4424,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2140,Z5103,Z2140,Z2140⟩,⟨(R u101 Z2746 101),(R (R Z7130 u34 34) u98 98),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z512,Z3880,Z512,Z512⟩,⟨(R u24 Z1158 24),Z4582,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2263,Z5401,Z2263,Z2263⟩,⟨(R u57 Z2952 57),Z7328,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z672,Z4104,Z672,Z672⟩,⟨(R u91 Z1425 91),(R (R Z4743 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2435,Z6759,Z2435,Z2435⟩,⟨(R Z3207 u94 94),Z7498,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z790,Z4262,Z790,Z790⟩,⟨Z1800,(R (R Z4846 u8 8) u72 72),Z1800,Z1800⟩,⟨(R Z2566 u34 34),(R (R Z6921 u30 30) u94 94),(R Z2566 u34 34),(R Z2566 u34 34)⟩,⟨Z3359,(R (R Z7738 u34 34) u98 98),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3441,(R (R Z7758 u34 34) u98 98),(R u65 Z28 65)⟩,⟨Z826,Z4310,Z826,Z826⟩,⟨Z1850,(R (R Z4874 u8 8) u72 72),Z1850,Z1850⟩,⟨Z2627,(R (R Z6961 u34 34) u98 98),Z2627,Z2627⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3754,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1030,Z4470,Z1030,Z1030⟩,⟨(R Z2195 u59 59),Z5162,(R Z2195 u59 59),(R Z2195 u59 59)⟩,⟨(R (R Z2831 u39 39) u56 56),Z7197,(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨Z583,(R (R Z4004 u8 8) u72 72),Z583,Z583⟩,⟨(R u24 Z1212 24),Z4628,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u101 Z2320 101),Z5508,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3074 u59 59),Z7388,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z715,Z4152,Z715,Z715⟩,⟨Z1553,(R (R Z4770 u8 8) u72 72),Z1553,Z1553⟩,⟨Z2455,Z6817,Z2455,Z2455⟩,⟨Z3265,(R (R (R (R Z7578 u30 30) u34 34) u94 94) u98 98),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3517,Z7799,(R u65 Z64 65)⟩,⟨Z896,Z4348,Z896,Z896⟩,⟨(R u101 Z1899 101),Z5014,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2661,(R (R Z6996 u34 34) u98 98),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z443 65),Z3789,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1083,Z4518,Z1083,Z1083⟩,⟨Z2227,Z5201,Z2227,Z2227⟩,⟨(R u120 Z2893 120),(R (R Z7241 u30 30) u94 94),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z609,(R (R Z4040 u8 8) u72 72),Z609,Z609⟩,⟨(R (R Z1358 u89 89) u94 94),Z4670,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,⟨Z2371,Z5774,Z2371,Z2371⟩,⟨Z3105,(R (R Z7444 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z751,Z4192,Z751,Z751⟩,⟨(R u91 Z1591 91),(R (R Z4789 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2474,Z6848,Z2474,Z2474⟩,⟨(R u120 Z3298 120),Z7614,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z929,Z4392,Z929,Z929⟩,⟨(R u57 Z2067 57),Z5079,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2691 120),Z7049,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z497,Z3860,Z497,Z497⟩,⟨Z1128,Z4554,Z1128,Z1128⟩,⟨Z2251,Z5372,Z2251,Z2251⟩,⟨(R u121 Z2932 121),Z7279,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z648,Z4080,Z648,Z648⟩,⟨(R u27 Z1397 27),Z4726,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2412,(R (R Z6720 u30 30) u94 94),Z2412,Z2412⟩,⟨Z3172,Z7473,Z3172,Z3172⟩⟩,⟨⟨Z772,Z4234,Z772,Z772⟩,⟨(R Z1657 u88 88),(R (R Z4811 u8 8) u72 72),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u121 Z2516 121),(R (R Z6891 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3321,(R (R Z7712 u30 30) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3689,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z977 91),Z4432,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2147,Z5109,Z2147,Z2147⟩,⟨Z2771,(R (R Z7134 u34 34) u98 98),Z2771,Z2771⟩⟩,⟨⟨(R u91 Z541 91),Z3885,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1186,Z4590,Z1186,Z1186⟩,⟨Z2267,Z5407,Z2267,Z2267⟩,⟨(R u57 Z2956 57),(R (R Z7348 u30 30) u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z678,Z4116,Z678,Z678⟩,⟨(R u91 Z1429 91),(R (R Z4750 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2439,Z6773,Z2439,Z2439⟩,⟨Z3211,(R (R Z7516 u30 30) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R Z799 u8 8),Z4272,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1813 u103 103),(R (R Z4850 u8 8) u72 72),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2574,Z6925,Z2574,Z2574⟩,⟨Z3376,(R (R Z7742 u34 34) u98 98),Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34020 ok34020)
