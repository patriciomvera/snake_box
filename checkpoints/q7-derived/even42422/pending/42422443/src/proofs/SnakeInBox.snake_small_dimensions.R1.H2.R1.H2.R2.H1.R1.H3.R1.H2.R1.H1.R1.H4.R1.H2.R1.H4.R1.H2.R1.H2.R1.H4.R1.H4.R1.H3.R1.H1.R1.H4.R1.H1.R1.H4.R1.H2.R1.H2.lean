import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s14333 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1044949469739319376) (lf 155655) (lf 155655)) (lf 1843297) (lf 3178821) (lf 1152999578522910734)) (node (lf 15503581351) (lf 108807751456828358694338600) (lf 9371756720948718764056) (lf 1062958370958917652)) (node (lf 2072769) (lf 132507192074449) (lf 9298240000213807661152) (lf 1071986461069115418)) (node (lf 6375989263) (lf 115457138711704186634747966) (lf 1044949474772582480) (lf 1044949469739221028))) (node (node (node (lf 81605370723245044522893318) (lf 1071986461069115484) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 15504023779) (lf 3342667) (lf 8781650056275731136526)) (node (lf 11745419407) (lf 1126030764565946594) (lf 1026913080728453160) (lf 1062977062656868372)) (node (lf 11953868503918762827842) (lf 2056437) (lf 78073312280590) (lf 129749620178976)) (node (lf 1080987069898670280) (lf 70926621089857) (lf 78067741655054) (lf 127550328700970))) (node (node (lf 14429708439) (lf 1892455) (lf 3309929) (lf 2818834452)) (node (lf 11363716797751741530148) (lf 138554371817700) (lf 8855464068462118993960) (lf 4563697690)) (node (lf 7047028805) (lf 8389566517) (lf 12012830752) (lf 1071965570347876384)) (node (lf 15101255893) (lf 3178773) (lf 78071499800590) (lf 936857579513495620))) (node (node (lf 122058542669974) (lf 62129454243913) (lf 3219847) (lf 140746078584852)) (node (lf 2023575) (lf 9372026984762365821102) (lf 8486511185782886891584) (lf 108857825738778)) (node (lf 1925339) (lf 9445854497302812360888) (lf 130853897093156) (lf 1062977062656868384)) (node (lf 105181121531399715726983244) (lf 3326245) (lf 1152999578522615822) (lf 1071978764487606340)))) (node (node (node (node (lf 122887) (lf 8560289163674697580624) (lf 122887) (lf 122887)) (lf 70925010329681) (lf 3293509) (lf 8560181040999756775438)) (node (lf 57728185999397) (lf 128108608659657) (lf 9371900836136794882072) (lf 999913472794427412)) (node (lf 12953575583) (lf 132507057856721) (lf 9150621013826612281444) (lf 114354578292768)) (node (lf 16040730831) (lf 9445881521099733975230) (lf 1071971072536854608) (lf 122052099670052))) (node (node (node (lf 113261375897743) (lf 9445777922907221852254) (lf 113261375897743) (lf 113261375897743)) (lf 59930430971973) (lf 3178845) (lf 9445777878926756741134)) (node (lf 16174669993) (lf 68726792478765) (lf 1144006672784916520) (lf 1153052355081388052)) (node (lf 98530627489893313900199942) (lf 2056439) (lf 16576151572) (lf 114354578554912)) (node (lf 131956429430984) (lf 9482761497348356702400) (lf 936826793187508238) (lf 108857825738794))) (node (node (lf 50031738707987) (lf 131407277777095) (lf 3309933) (lf 6174277652)) (node (lf 1515699) (lf 62129856897071) (lf 9150620980841263448104) (lf 129749620129818)) (node (lf 15638012103) (lf 16712114357) (lf 114361222430752) (lf 1062963868517138464)) (node (lf 16711950537) (lf 3162395) (lf 1071934784021938190) (lf 114355383959620))) (node (node (lf 4362346521) (lf 57731273269289) (lf 1144037459110920203) (lf 122052099260436)) (node (lf 8120639513) (lf 70926084202605) (lf 8855446071655795523656) (lf 114355383959578)) (node (lf 7315529805) (lf 16980599003) (lf 114361222430788) (lf 114354578554916)) (node (lf 12839492372788973043788) (lf 3309867) (lf 1044913185855143950) (lf 1153051255569743940)))) (node (node (node (node (lf 4765048839) (lf 8781713142954398154832) (lf 4765048839) (lf 4765048839)) (lf 53332555735073) (lf 3227975) (lf 8781587005880947834894)) (node (lf 127555698237606) (lf 132506789388489) (lf 9298239960631389061144) (lf 1153035862406725652)) (node (lf 17114325151) (lf 16175177937) (lf 98415820308494) (lf 129749620129824)) (node (lf 13893165199) (lf 70927023841401) (lf 1044957171353976926) (lf 140746079043620))) (node (node (lf 149538950348814) (lf 130307766132963) (lf 3293533) (lf 4563615764)) (node (lf 16107552936) (lf 110016824881924623630434348) (lf 8412580081105698816040) (lf 108856349032474)) (node (lf 126457663258823) (lf 2056403) (lf 127555362160660) (lf 129749620391968)) (node (lf 46734814781461) (lf 3318163) (lf 1062927584632930318) (lf 1062963868517138474))) (node (node (lf 18144022454295) (lf 9076870068535266164902) (lf 3285391) (lf 130849265942548)) (node (lf 2023609) (lf 110620845065368920025317422) (lf 1116991671687872556) (lf 127550328487962)) (node (lf 745549) (lf 2040055) (lf 127555362160672) (lf 127550328897568)) (node (lf 1117010369560772760) (lf 3293467) (lf 78069889237006) (lf 1071971067906097220))) (node (node (lf 29140078370853) (lf 66527500738633) (lf 7084306412609045069848) (lf 114354578554900)) (node (lf 12953526425) (lf 70926084202577) (lf 9298185943824139583560) (lf 1071971067906097178)) (node (lf 1695823) (lf 16846119099) (lf 936857586157355078) (lf 129749620391972)) (node (lf 105784551419033653416149022) (lf 3408183) (lf 78071499931662) (lf 8560226107782356140102)))) (node (node (node (node (lf 122891) (lf 1153043558988234844) (lf 122891) (lf 122891)) (lf 17248821471) (lf 3195211) (lf 1062927584633520142)) (node (lf 59926403964965) (lf 7449960491) (lf 8855446048566051340318) (lf 1044957166320730132)) (node (lf 2105537) (lf 17248952529) (lf 891811142040076302) (lf 114354578341920)) (node (lf 1712209) (lf 70926889590897) (lf 1153051258992459884) (lf 1153049056546455588))) (node (node (lf 1243022086067363858) (lf 129757943210210) (lf 3277151) (lf 129749620047892)) (node (lf 434227) (lf 139104396091627) (lf 9150485872852442087464) (lf 127550328406042)) (node (lf 4899528773) (lf 1728691) (lf 114361222430746) (lf 108857825738784)) (node (lf 1761367) (lf 3162383) (lf 78067741704206) (lf 127550328897578))) (node (node (lf 52228882915343) (lf 66527500755045) (lf 3252619) (lf 122052099211284)) (node (lf 1564839) (lf 132507192058031) (lf 1117018059967332396) (lf 127550328700954)) (node (lf 876635) (lf 13872528070710259515448) (lf 12013043748) (lf 1044957166320730144)) (node (lf 6376087579) (lf 3277089) (lf 999877188910317582) (lf 129749620588612))) (node (node (lf 10773348927599102173218) (lf 66528037642281) (lf 9150341748868272947224) (lf 130849266237460)) (node (lf 67623924883483) (lf 141303419363565) (lf 9372026963314640552008) (lf 140746079043610)) (node (lf 6375989319) (lf 17249050861) (lf 114355383959603) (lf 999907975236206628)) (node (lf 140202699612375) (lf 3522875) (lf 999877188910612494) (lf 1062958370959097926))))) (node (node (node (node (node (lf 155659) (lf 1062963868517236816) (lf 155659) (lf 155659)) (lf 53332690051153) (lf 3195205) (lf 7674737325460087685134)) (node (lf 1384489) (lf 108807751488355205487591464) (lf 8265096191712208519192) (lf 1071965570347876372)) (node (lf 138551351525556) (lf 141303419363537) (lf 9372026976508780085344) (lf 2818867232)) (node (lf 7449731087) (lf 141304358887647) (lf 1112516665268830288) (lf 1062963868517138468))) (node (node (node (lf 13825720463) (lf 1153052355081388124) (lf 13825720463) (lf 13825720463)) (lf 15772475619) (lf 3178833) (lf 9445732842930482954254)) (node (lf 12819226767) (lf 1941613) (lf 1035920280117411880) (lf 1071984262045827092)) (node (lf 11953940561512800755778) (lf 2007267) (lf 1044933529370951694) (lf 130849266024480)) (node (lf 123159329751240) (lf 141304224751809) (lf 78068144308238) (lf 129749620391978))) (node (node (lf 2214797333) (lf 61029942616135) (lf 3178861) (lf 4563664916)) (node (lf 11363716797751741530132) (lf 138554573168868) (lf 9150611973642008690728) (lf 108856349065242)) (node (lf 7047094345) (lf 7852433461) (lf 16576233504) (lf 114355383959584)) (node (lf 15101255833) (lf 3227925) (lf 999877188910268430) (lf 108857825738820))) (node (node (lf 122058542669966) (lf 62129454243881) (lf 3416479) (lf 4563746836)) (node (lf 9076653869361316282518) (lf 9372026984762097385646) (lf 8855446067257749012544) (lf 1044943972181000218)) (node (lf 15705260238) (lf 8523833403) (lf 114361222430762) (lf 1071984262045827104)) (node (lf 12839366271999406669900) (lf 3162411) (lf 78069889269774) (lf 1062977062656868420)))) (node (node (node (node (lf 581639) (lf 8707863116264642429008) (lf 581639) (lf 581639)) (lf 53332689952801) (lf 3342661) (lf 8707754993589701623822)) (node (lf 7046766629) (lf 132506789404873) (lf 8855464059666025971736) (lf 1044949469739221012)) (node (lf 17114341567) (lf 16175177961) (lf 9150666049822886068324) (lf 6174310432)) (node (lf 14027448463) (lf 9445881518900173848766) (lf 1112519963803762768) (lf 127550328897572))) (node (node (node (lf 270351) (lf 9445795942803289505896) (lf 270351) (lf 270351)) (lf 59930430971941) (lf 3195229) (lf 9445804900524521013262)) (node (lf 16174817455) (lf 110016824881924623630630988) (lf 8412499016312405999656) (lf 2416181274)) (node (lf 98531217785703672605851654) (lf 2023635) (lf 12013043732) (lf 6174572576)) (node (lf 14698586323) (lf 3162371) (lf 78071499751438) (lf 1071965570347876394))) (node (node (lf 10404368998033136959498) (lf 131407143526599) (lf 3342701) (lf 122052099178516)) (node (lf 1564857) (lf 61030076833839) (lf 9150666016837537234984) (lf 130849265975322)) (node (lf 15638077641) (lf 16443547861) (lf 135803645329440) (lf 1071971067906097184)) (node (lf 15101141145) (lf 3195163) (lf 1152999578522566670) (lf 999913472794427460))) (node (node (lf 6509830169) (lf 66528037642341) (lf 1144039658134208579) (lf 127550328487956)) (node (lf 12416622761) (lf 62129856946257) (lf 8486529204579442917448) (lf 999913472794427418)) (node (lf 6241755205) (lf 17114816747) (lf 127555362160708) (lf 6174572580)) (node (lf 12839492374438441812044) (lf 3326251) (lf 1062927584633061390) (lf 1153052355081388100)))) (node (node (node (node (lf 4899282951) (lf 1044957166320730204) (lf 4899282951) (lf 4899282951)) (lf 70925010313249) (lf 3293511) (lf 9445669792535699652622)) (node (lf 32438747504683) (lf 1925227) (lf 9372026936926361485336) (lf 127550328897556)) (node (lf 1581121) (lf 141303419314385) (lf 98415820357646) (lf 130849265975328)) (node (lf 16040845519) (lf 70927023808625) (lf 1062977067421630568) (lf 1044957166320730148))) (node (node (lf 1812111379) (lf 134706081112293) (lf 3342685) (lf 108856348983316)) (node (lf 16107700398) (lf 110016824868412175078228012) (lf 8412616109902717845544) (lf 114354578259994)) (node (lf 126458200178887) (lf 2056371) (lf 130853897093140) (lf 130849266237472)) (node (lf 51132995510293) (lf 3326211) (lf 1071934784021889038) (lf 1071971067906097194))) (node (node (lf 18144022454287) (lf 9076870067985174806694) (lf 3309935) (lf 140746078552084)) (node (lf 1564851) (lf 110621361578709332567638062) (lf 1035937872303685676) (lf 130849266024474)) (node (lf 876621) (lf 2089207) (lf 129754385448992) (lf 129749620588576)) (node (lf 1794139) (lf 3326235) (lf 891790796242812942) (lf 1153035862406725700))) (node (node (lf 55528894308389) (lf 66527500738601) (lf 8412471985918548705304) (lf 6174572564)) (node (lf 12416524441) (lf 70926084186217) (lf 8855473093253559795784) (lf 1153035862406725658)) (node (lf 5436465223) (lf 2072701) (lf 1112503470458011718) (lf 140746078847012)) (node (lf 105785658228184424664121374) (lf 3424567) (lf 891790796243107854) (lf 8707800060372300988486)))) (node (node (node (node (lf 221195) (lf 1062977062656868444) (lf 221195) (lf 221195)) (lf 141302345490641) (lf 3244363) (lf 1071934784022478862)) (node (lf 1433647) (lf 16040960235) (lf 783718697226567720) (lf 1062971565098647572)) (node (lf 565315) (lf 9445818464107210014928) (lf 936847138313863182) (lf 6174359584)) (node (lf 101553901350691461298487368) (lf 70926889590849) (lf 1153052358504087662) (lf 1071986461069115428))) (node (node (lf 1243039678253408274) (lf 134155989721314) (lf 3318163) (lf 130849265893396)) (node (lf 483379) (lf 139104127639781) (lf 8412670153098246389800) (lf 129749620097050)) (node (lf 5436416071) (lf 9224480056518695862450) (lf 135803645329434) (lf 999907975236206624)) (node (lf 14430134471) (lf 3260687) (lf 78069889187854) (lf 130849266434090))) (node (node (lf 122606218043535) (lf 57731273498697) (lf 3408249) (lf 127550328438804)) (node (lf 1564823) (lf 9372026984762366017742) (lf 1117019159478976556) (lf 130849266237466)) (node (lf 99740291233317385855844362) (lf 13872496543863466164280) (lf 108863664209956) (lf 1062971565098647584)) (node (lf 14967070931) (lf 3178789) (lf 1044913185855111182) (lf 130849266434116))) (node (node (lf 3154452519) (lf 62129453998121) (lf 9371702677753190219800) (lf 140746078846996)) (node (lf 11585104751532957909034) (lf 132507192107217) (lf 8855464092651374805076) (lf 1062971565098647578)) (node (lf 7449731143) (lf 16980549869) (lf 114361222529104) (lf 1044943972181000228)) (node (lf 9371954918371161194702) (lf 3350935) (lf 1044913185855406094) (lf 8781650087062056714310))))) (node (node (node (node (node (lf 548883) (lf 1071971067906195536) (lf 548883) (lf 548883)) (lf 70925010329693) (lf 3227973) (lf 891790797719519246)) (node (lf 2751782949) (lf 108807751488355205353373736) (lf 8486457120597125791768) (lf 1153030364848504852)) (node (lf 8523341883) (lf 16175194321) (lf 9298276029010826690656) (lf 4563697696)) (node (lf 14027448519) (lf 9445881521099734106334) (lf 1062963873282097232) (lf 1071971067906097188))) (node (node (node (lf 13825851535) (lf 8707908159957497610334) (lf 13825851535) (lf 13825851535)) (lf 128658297356515) (lf 3211601) (lf 8707908115977032499214)) (node (lf 16040452239) (lf 68727060930667) (lf 1080956277062205480) (lf 1153049056546455572)) (node (lf 11953940565911115702338) (lf 2007251) (lf 1062947927880466446) (lf 140746078634016)) (node (lf 131955422773448) (lf 9482770506747171700960) (lf 78069889138702) (lf 140746078847018))) (node (node (lf 3825475609) (lf 61029808365639) (lf 3244397) (lf 108856349032468)) (node (lf 134152768102578) (lf 1957999) (lf 9371972902526925963304) (lf 114354578292762)) (node (lf 14027399367) (lf 16980582645) (lf 12013043744) (lf 999913472794427424)) (node (lf 15101239497) (lf 3277077) (lf 1044913185855062030) (lf 1044943972181000260))) (node (node (lf 53328528793625) (lf 66527500755017) (lf 3539327) (lf 114354578341908)) (node (lf 8120639541) (lf 1974385) (lf 9150593972437638709312) (lf 1062958370958917658)) (node (lf 5436448837) (lf 17114833147) (lf 127555362160682) (lf 1071986461069115424)) (node (lf 12839492374438441861204) (lf 3244331) (lf 936826793187639310) (lf 1071984262045827140)))) (node (node (node (node (lf 4764852231) (lf 8781650092559614853200) (lf 4764852231) (lf 4764852231)) (lf 70925010329633) (lf 3162439) (lf 936826793993306126)) (node (lf 15637749927) (lf 128108608430249) (lf 9150620972045170425880) (lf 1062963868517138452)) (node (lf 12819226783) (lf 141303419347153) (lf 9150666050922397696102) (lf 122052099211296)) (node (lf 14966972615) (lf 9408965512754617893054) (lf 1153035865829670992) (lf 129749620588580))) (node (node (lf 663567) (lf 57731139018789) (lf 3244381) (lf 2147696660)) (node (lf 12886327464) (lf 110016824881924623630630956) (lf 8412526037910170271784) (lf 2818834458)) (node (lf 1035945575865450695) (lf 2023603) (lf 114361222430740) (lf 122052099473440)) (node (lf 119861130461395) (lf 3227907) (lf 999877188910219278) (lf 114355383959594))) (node (node (lf 10404369013426299748362) (lf 9076870068535266394278) (lf 3211631) (lf 127550328406036)) (node (lf 1515687) (lf 69826438291503) (lf 9298239969427482083368) (lf 114354578341914)) (node (lf 127557309112518) (lf 991351) (lf 12013240352) (lf 1153035862406725664)) (node (lf 16711753881) (lf 3244315) (lf 78067741753358) (lf 1044949469739221060))) (node (node (lf 10625756967207516225560) (lf 62129454227529) (lf 8412426949922274918424) (lf 140746078634004)) (node (lf 16711622837) (lf 70926084202601) (lf 8855464086054305038408) (lf 1044949469739221018)) (node (lf 7315497029) (lf 17114816731) (lf 129754385449028) (lf 122052099473444)) (node (lf 1826911) (lf 3440943) (lf 78069889318926) (lf 936857580318883910)))) (node (node (node (node (lf 335897) (lf 1062971565098647644) (lf 335897) (lf 335897)) (lf 70925010214945) (lf 3342663) (lf 999877188910809102)) (node (lf 90068884478223274941366282) (lf 7449976939) (lf 9372062965723380514840) (lf 130849266434068)) (node (lf 1441222253865320504) (lf 17248952553) (lf 98415820406798) (lf 4563746848)) (node (lf 14966972559) (lf 70927023808609) (lf 1071984266676387944) (lf 1062977062656868388))) (node (node (lf 29138736029715) (lf 1099008067021611234) (lf 3162463) (lf 114354578210836)) (node (lf 131954281660584) (lf 110016824881924623227781164) (lf 8486403086197690269736) (lf 6174277658)) (node (lf 1646665) (lf 1859795) (lf 12012748826) (lf 140746078847008)) (node (lf 64327135043605) (lf 3178761) (lf 1152999578522517518) (lf 1153035862406725674))) (node (node (lf 52229017165851) (lf 1908841) (lf 3482023) (lf 114354578292756)) (node (lf 1466535) (lf 110621361578709332299202606) (lf 1035951066443415596) (lf 108856349327386)) (node (lf 876623) (lf 2023655) (lf 135805524607008) (lf 130849266434080)) (node (lf 6376104027) (lf 3178785) (lf 936826793187606542) (lf 122052099670084))) (node (node (lf 55528894341157) (lf 57731139051561) (lf 8486258962213521129496) (lf 122052099473428)) (node (lf 16711622825) (lf 62129722695761) (lf 9150620998433449492552) (lf 127550328897562)) (node (lf 6376005711) (lf 70926889492573) (lf 1044943977214443590) (lf 936857579513495588)) (node (lf 123710025195679) (lf 3391803) (lf 936826793187901454) (lf 8781587036667273412678)))) (node (node (node (node (lf 352267) (lf 1071984262045827164) (lf 352267) (lf 352267)) (lf 17248821457) (lf 3260747) (lf 8560289127390813863950)) (node (lf 61026049810447) (lf 15906726115) (lf 864783491727196200) (lf 1071978764487606292)) (node (lf 581699) (lf 111830139851395718072385586) (lf 78071500005390) (lf 122052099260448)) (node (lf 132506252353743) (lf 70926889525345) (lf 78067070566414) (lf 1153052355081388068))) (node (node (lf 1243039680132481045) (lf 134156258156770) (lf 3342687) (lf 140746078502932)) (node (lf 1482931) (lf 131957302051044) (lf 8412724196293774934056) (lf 130849265942554)) (node (lf 7047028807) (lf 8121131093) (lf 127555362160666) (lf 1044943972181000224)) (node (lf 14967038151) (lf 3326223) (lf 891790796242763790) (lf 1071978764487606314))) (node (node (lf 122608365592719) (lf 57731273498665) (lf 3449251) (lf 129749620129812)) (node (lf 1368215) (lf 9372026984762366017710) (lf 1144040757645852716) (lf 140746078847002)) (node (lf 1794255) (lf 17249018089) (lf 114361222430756) (lf 1071978764487606304)) (node (lf 16846151899) (lf 3227941) (lf 1062927584633028622) (lf 1044957166320730180))) (node (node (lf 11745435815) (lf 66527500509225) (lf 1026904284635430936) (lf 936857579513495572)) (node (lf 137451705688242) (lf 16175194349) (lf 9150611997831264501844) (lf 1071978764487606298)) (node (lf 5302181903) (lf 1153060609606975724) (lf 114357195997264) (lf 114355383959588)) (node (lf 9371954918371161194654) (lf 3408193) (lf 1062927584633323534) (lf 8707908146763358076998))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1153035862406824016) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53332690051105) (lf 3260741) (lf 8191246159524894654478)) (node (lf 3825541157) (lf 132506789404901) (lf 8855392002071987912728) (lf 114355383959572)) (node (lf 8523341871) (lf 141303419347177) (lf 8855473108646722584676) (lf 108856349065248)) (node (lf 14966989007) (lf 9445881521099734106302) (lf 1112518864292118608) (lf 1153035862406725668))) (node (node (node (lf 113261375897743) (lf 8781695136252470034526) (lf 113261375897743) (lf 113261375897743)) (lf 1876069) (lf 3244369) (lf 8781695092272004923406)) (node (lf 1071961176664227982) (lf 59930565189677) (lf 1116985074618040360) (lf 1071986461069115412)) (node (lf 1630279) (lf 2007219) (lf 12012748820) (lf 108856349327392)) (node (lf 131956429430990) (lf 9482770506747171700928) (lf 891790796242714638) (lf 936857579513495594))) (node (node (lf 12349284502) (lf 128108608643271) (lf 3260781) (lf 114354578259988)) (node (lf 93696104730989123072213014) (lf 69826572574823) (lf 8855473075661373751336) (lf 127550328438810)) (node (lf 128107132035271) (lf 16712114405) (lf 108863664209952) (lf 1044949469739221024)) (node (lf 16711852233) (lf 3326229) (lf 1062927584632979470) (lf 1062958370958917700))) (node (node (lf 4362346527) (lf 66527500754985) (lf 1008893184392585246) (lf 6174359572)) (node (lf 8120639529) (lf 62129856946281) (lf 9298167925027583557696) (lf 1153030364848504858)) (node (lf 6241787981) (lf 16980599019) (lf 108863664209988) (lf 1153051255569743904)) (node (lf 12839492374438441861196) (lf 3260715) (lf 78071499882510) (lf 1071986461069115460)))) (node (node (node (node (lf 4764917767) (lf 9445732879214366670928) (lf 4764917767) (lf 4764917767)) (lf 70925010313297) (lf 3211591) (lf 8191291195521168441358)) (node (lf 15637881001) (lf 136905372803301) (lf 9150666008041444212760) (lf 1071971067906097172)) (node (lf 17114325167) (lf 17248952557) (lf 9372026979807314968678) (lf 127550328438816)) (node (lf 16040714439) (lf 2105473) (lf 127555362160732) (lf 130849266434084))) (node (node (lf 663585) (lf 59930162274341) (lf 3277149) (lf 2416132116)) (node (lf 131954281660584) (lf 110016382146554406048989228) (lf 8412553059507934543912) (lf 4563664922)) (node (lf 117661570236615) (lf 2056419) (lf 135803645329428) (lf 127550328700960)) (node (lf 1744981) (lf 3260675) (lf 1044913185855012878) (lf 999913472794427434))) (node (node (lf 1302559) (lf 9076843046387410583718) (lf 3260783) (lf 129749620097044)) (node (lf 1515671) (lf 110621361578709332567834702) (lf 9372026945722454507560) (lf 6174359578)) (node (lf 647245) (lf 1040503) (lf 16576643104) (lf 122052099670048)) (node (lf 1117015867253227672) (lf 3277083) (lf 78068144406542) (lf 1062963868517138500))) (node (node (lf 2885984291) (lf 62129454227497) (lf 6420223625954293252120) (lf 108856349327380)) (node (lf 12953526441) (lf 62129856913489) (lf 9150611991234194735176) (lf 1062963868517138458)) (node (lf 7315628109) (lf 16846250171) (lf 130853897093188) (lf 127550328700964)) (node (lf 53332690001951) (lf 3391797) (lf 936826793187688462) (lf 8191291226307494019142)))) (node (node (node (node (lf 1188989886728962054) (lf 1071978764487606364) (lf 1188989886728962054) (lf 1188989886728962054)) (lf 15101321425) (lf 3162443) (lf 1044913185855602702)) (node (lf 90068884532266470469812234) (lf 7315742763) (lf 8412724190796216795166) (lf 140746079043604)) (node (lf 1581241) (lf 16175145169) (lf 98415820701710) (lf 108856349114400)) (node (lf 16040714383) (lf 70927023808577) (lf 1153049059969204328) (lf 1071984262045827108))) (node (node (lf 46732801155093) (lf 1099008067021611234) (lf 3211615) (lf 127550328356884)) (node (lf 16107700392) (lf 132507057873125) (lf 8855337967672552390696) (lf 122052099178522)) (node (lf 57729259987013) (lf 1859763) (lf 16576151578) (lf 936857579513495584)) (node (lf 16376307922) (lf 3326217) (lf 78067473268750) (lf 122052099670058))) (node (node (lf 52229017165839) (lf 62129454243941) (lf 3391859) (lf 6174310420)) (node (lf 1466519) (lf 140203907735783) (lf 1035953265466703916) (lf 114354578554906)) (node (lf 745539) (lf 2023639) (lf 130853897093152) (lf 140746079043616)) (node (lf 6241869851) (lf 3211553) (lf 78071499849742) (lf 127550328897604))) (node (node (lf 10773348923201055662114) (lf 66528037642313) (lf 8855193843688383250456) (lf 127550328700948)) (node (lf 34638576050203) (lf 132507192107241) (lf 9150666034429723279432) (lf 130849266434074)) (node (lf 7449747535) (lf 16980599021) (lf 1062958375723958342) (lf 108857825738788)) (node (lf 123710025162911) (lf 3473723) (lf 78071500144654) (lf 9445669823322025230406)))) (node (node (node (node (lf 1171471) (lf 1153049056546455644) (lf 1171471) (lf 1171471)) (lf 140752589668560) (lf 3293515) (lf 8707863079980758712334)) (node (lf 11142112669538808283150) (lf 16846266603) (lf 1008898681950535720) (lf 1153043558988234772)) (node (lf 97926681115943860034904130) (lf 2023669) (lf 98415820898318) (lf 127550328487968)) (node (lf 132506252353737) (lf 70926889525313) (lf 78067473219598) (lf 114354578554922))) (node (node (lf 10671562903) (lf 134156258181349) (lf 3178857) (lf 2416181268)) (node (lf 1532083) (lf 138554573168874) (lf 8486529186987256873000) (lf 140746078552090)) (node (lf 5436416069) (lf 8121131061) (lf 12012781600) (lf 1062958370958917664)) (node (lf 14430036119) (lf 3457297) (lf 936826793187557390) (lf 1153049056546455594))) (node (node (lf 122056462221454) (lf 66528037642343) (lf 3187075) (lf 130849265975316)) (node (lf 2023591) (lf 8855513644349823500462) (lf 8855464075059188760628) (lf 936857579513495578)) (node (lf 1925327) (lf 17249018041) (lf 129754385448996) (lf 1153043558988234784)) (node (lf 137453853434066) (lf 3309861) (lf 1071934784021987342) (lf 1062971565098647620))) (node (node (lf 15503532199) (lf 108807456308923179341512744) (lf 1143997876691894296) (lf 999907975236206612)) (node (lf 1581237) (lf 141303419363561) (lf 9150666047623862812768) (lf 1062977062656868378)) (node (lf 7449862223) (lf 70927023726687) (lf 135803645427792) (lf 999913472794427428)) (node (lf 9371954918370892693662) (lf 3547567) (lf 1071934784022282254) (lf 999913472794525776))))))
set_option maxRecDepth 524288 in
private def p14333 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x234e01787808253003409448d183ae0d2a3cbc18503451dee21781e888670f4c21942d9824210bc0f142d78cb622543b74097852e025a0e1c00b025107060c581b3112a04e43bd843502620d640978025021a1e4c0d281a305b208740e181c10f2e1c3c3cc82d700860dfc2444369810209321b3c36706d2058a467c72b06ea1cc216bc2d7071512d646784b9096a096425948cf919e09cc13384ea919f13d412e84ee919b0a6c15f48cb86120682432c1d510c9066e101819a919309fc1d88412918f083c178819a835b06b442f48a185260dcc15f416182c20af20fdc19303f5217e16182bd06ce2282225c03303ae217a17ac09902d20bd414b822b055e01dc1f0c3e1089507f61c181fc80ef01bc03b488383ae105a230c03311050f8e1f1884687e711841f948c5844e0dcc1604843908601da461c45300b7016c01148c1832a008a092c22f024922fe14b83ae8823104420c48bd837e04ba45cc16b1172048245dc16b0366225445cc42f110122de1ba821303d522d60de88b1049a04ca459c14901f122c60a48358915f00cc45148ad878e0d6a003c3cf000d21560eb88a3040e20d442a48ab82fe0eba229c02308a60092454c3c70865229e02d805d01c5114e08684529103081c44048a581960182451c05503b2012a22ec299012911260bd845c863b00cc01d42c9852a0b2415740f9831e112207bc0f701f20c72439c29b10e510860cb842091430a7419d489f857e058c1b981d303d1119614c806f08c9227620b843690f305ec43c489582d6225244dc191004922660d9803a912f08b409148958366048216fc23305bd224e110824c912307641ad488f82be0af2446c29b05fa0af2445c30b0475056e1e7815a9113089c15e48878236002c09c83b308160482442c29b05ee0af2441c1d906b60f4c025444188820f42440c1d503c521fe094887d024121e6116813710f121f6206840090f708b40a0812290f3048c1218401081a04aa43bc40d0769219e433834a83f70e0c0fd434b8066012a154c34b036d0a9e0d9816f05520a9c43ac1e9085e118a433c86b08c5218e0378094825b092409648618802075c1d7485f852e01bc42bc3b306b5115e08d822f0272115a1f5c3eb0129215621481e290a70abc428846287d70fac1ad482f829204c23fdc35d0751119604e809487f30fe4232446383660492230c43b05a1117e41a81d7009600141d7404d8066013222ec24302551166168843b082511560528197004d11261248130886b0644011441f8236112220ec14110a50e060c1885686cb08741b24359831a215204bc01d012d048608d8120824b046c092411f8236047a091c11b02450d361a68358869f0d3c1c0404d80360132095c11d02550ffe12c882e8097006c025402180320082094c11d02510fee43381730ff50fe61ff83f8818f117406343b387f60eca1f5c3fb07d50f861fd83e087a70fec1e943c787f60f1a1dec3fb0779105e2308416877f11541df43f588c60fd21d6c4590759104622c8410875f117c1d743ab88be0eaa20dc45f0869056e20e815a8833106c0ad44178832056a1f9c41f02b50ebe20b815a818f0fcc0634007875e001a1d9c3b3000d0eb61d6800687570eac003484f82360504114845782da115a425c35510bd20b61aa886088a30d54427407f86aa01fa227c14110950e161a9838481fb02fc07e438d86a60e321c3c353070d0d861a8836087170d4c1c5424f86aa093a129c35504a510e61aa882c849b0d54126425186aa0942196c32d10c50b4e16981f3089e114421c4873831e058a229c0a101c510ee21d845288af048c1f8c851055d0ede1fd83b6863b031c18e845707e106ae0d581de90cf219c0bc817b10190f2e23083ca885f10bc228840690e30db41c44869829606a21f1c86907c521be10981e687930f2401d845f07810bfe10c82fe874b0f241d2806c90db05c40d343c388b20f0a435c3c910d3117c20043a588be0f5217fc2ff06ba0e92433c7fb0fea05fc3f747fb82ee05d43fd4865840a079a1ecc45107b110ae230842a8f3708a4116879a90c7035419b824c90a708b4045844990a6048a210c0a500490f3e22883ce880710c40ffc43b089107f60ff815d03f90e261a9838886070c0c0d343658626069a1adc42102b50d16212833f88c2100a16fc2310675039e1a8834480fb01f405340c3821e0b7a05cc0b9018503061a983650709018e073834d01720cfc038835b01820fbc22d405f80be036c03148618442093a1f7c46307dd217e04082d904a10d161a2836090bb052c0d240fb82960c5c0d240c5817a031205dc0bb01f5216e01d83c5880e08fe22883c4847308e4191823e90b3032c06c809090af05c40bf81770c06183c42ac1bd025d214e204844184fe0ec61d8844090a31114202c459080901fe03f8250909f0204110824c812b007404a484d88be0f8a425c11b02da08a4091484988a210ba423c11b02da08bc09143e987620fa2422c311034d210e20483df88760f7a420c1db067520fe0c4818b014d20f60c581a49077062418081a490730c2415e445788c6115a1edc3db081b117c2064837831206921dcc45f077120d622f83c887bb11641ee483383160092129c08104a520c6418850d04de1322418c25704ba132a417c25704b613da416c07f04990236047808d01c5) (q (ReplayFast.packedGroup 6 0x5b432a822f108e19942048401048b0f8c04c81ff081a0b2447040f7848a03da49dc22b09ad01de04c8076889b113419f812292731c6c0b486ac80b7065402d4937836624d60ea82d892670f2c21b81f2926305fc0ad44d789ae128413384d88aab0afc161829d0475154e2a9855501c524b6187892c84170844105492f84261ffa465c66b03661ee2142c071050920de10b88368ff70de43fd485f85860dec42f41ad8296061c10b88ca82c305840d648d58306076402c88d48ff704643fd492d823202da495c31911a5217604580768f2f0c5c0c5885c816b045c05a431382960c4a0a3c1470f2d24a60a58217035120ee0a5883a924f08040d441fb843207ea057c119015d249618a81190165248e01f80468fef04fc09c87f692430a5411482e707e10ace11782b2923f06041d742b186ea0ac2430c8611129247614a82e90555246e1a982ac923308bc11481c0922f067c18d415d82ba0692158c2e9056123de17488f6922b0a54173884e90df0dd443743138626234a0f8c17f03e1244e3a4822f0e1124460bc810883fb08640fe490b82ee242a487c22d0879219e0eb8866921b05fc0844433920e10cc468490b852a0b4247ec2eb11f9242644a842f120f075c45fc1b303c5214600e88be905f0644417419b82ea066a159c16d02462144159434f852a0d3a1e2c895078a2262097c149025d042e085838a915700744554169803605a217fc37305fd24161208903837a04ca158c29505610f8e1f188f89203006c0ec889d03e105a60eb816891ff08bc114870e91fb08bc47b48fb81b2018247cc2970132218a47bc29507e123d60c888f09133010c019889891d7075c0f14383852e01dc1f082b285ff0e0c17f43c9808622bc01983c883e301540ec81f082b7006c0ec815b115d1fc60d988808213006c47540a3827e050409c87f0804f028c01381090165094e1298147049923ce051802691e30d541ab813290d7225443588d091df05dc0ba881691db080c107875e88bb01bc22e41c382f6070a475c1d9075d22ae0ea8299115523a600588dc9033075c0ea86ea8417082c10a881891cf06140a281a491cb06ec19d48e386420cbc11d40ef86ae010407140b1816202cc07780908a1f090c176837f0a1d214e08b80b68f1705bc429445f8036117a1a6c17f069905a60b4878a918f05dc46348b5831a22d2153c159054d0e060bd8380825305f409442d782fa0b5a27bc18f09ed04960b6812487e305b41f8812291bf057c15f48dd826e1122421c1471085236e09c8122908706143cd4837830e21123f4c20511a9030e06182da8fc7010c01c47cf811a02da096c1bd029204b23e3c305106d1e8e08e81d502f20eba17ac08b05e91e5e0c281a48ee30c440d2443d9086048a094c13902510fe60c381a6869f075445542e3827a112216ec10506c602ec1fc834e855b0b8c0af82dc81d303a4156410f821e0e2a1a1c30f06f20afa1a0c3bd087902e605c8343068207a2097c191086a04bc02781b903e1196e02784f08bfb059c32d44e1801a112215ac0a5113506760ce82838f9e00bc398419d85ca0c6418287e90fce0a0c15a819d05aa17f43d1829904021e4c3ef87d905a705fc1bf82d2887f17f416ac02b0e610b4e0ea82d2856b0a0c18287e706321fa4172831705aa0dfc15a87de85ab1e5c3e387e70fc604f40bd824311c2104c21d88de85070c5c18283190fd204d40cf82830fc605143f387c702f6090c470841308760b5446d873085ab0b9404d80ab10960b541ca839709c10a0e18287e7062e1f8c141824311b90a0e09a83050fce0c5c3f182e50ee2022c141843f081a2374470c17b03c1237e3d18299059d23760a287c688b305ec22c81e08f2b06143ca487790ee005a46dc02b106617f21a6c29906990b4e0118025009e026c169434582ee059444a8345118d1e6e18481a48f27085c15a44f183ae012a0f0c00b02550556090842f03c1053e3c9868f02e213c434181790d3a085c0d1867902961a8c0d382e5026a1a540aa814f06320c4432f879b0d521a9c423837511b310240ff82aa91a708740d44799864606da278c6790f321a740c085b302e200943c9868f028a04c43c9868f02e2068c0d2821d062213c40a088d289e31a5435486a706ea02043c9868f062e1a8c228824d04520c8c197837d09e1234e18b86a28f331e4c3478217028a1e4c347817103451e560a281a28f2700bc328411f880a047a2f4c37905850d361bf82ce867b0644097412d831e04b215ac18703450ab619e834c84f709ec2f185e9045217aa13dc27b045a08bc312427b8bfa08ac2fd4153855a054c15a4143828609ea17cc2f911990d461ab8351039d13de1258132883b046c20e44b9801a05f4010427b828204f43e0426f84f609ba25bc35506a60b6a259c2290456156213dc4b3096e09ec13684c2896f12cc26582750a1512ce13b827d04e21302137c4b304de13b413984f684df09bc13c84ee896712dc25c826b09651e2e14a8177075d1b1e19f88948cb707540ba841685af003409541c18e1e234c0e081350e1e196c021878b0cb60b5c3b78407036608fc01d80330d8d070638788db0f161c3c32d81a3034a0c4418c87950f3205bc1ba8793085a10143b781c111b11e4e3c58865042e1e4a46dc18b11b300ac2f448d78316068a46ac37f03e5) (ReplayFast.packedGroup 6 0xb7613882dd0362162216ec27106320c5c064832706c20c442ca832d066e0b7448b83ff046e096a1ffc31701aa032404842dd862e032406a809104e20c5c2ca82dd0116158216ec2710632166c18b80c9064e0d840698333070e127c2548395094d09f626184bd098a0e5416e4277923212cc2b54275823a05f42254271884206c418280978a3600ac20940498092025a136c31710d109ae18888df108909a6445823c84cb1aac04c86ba8287050c132426180b210ca06fc0df08a5097e130825e84cb028c3e2813b0f9909861ff826d09ea09ac279425b896a098412d827504e21322130c26104ca09a42614261897e09f4284425f84be098428382770a11098613282610a15097e27784eb04be13b2136c26d04e21432139c2671062142c13985088b0f05bc45b458586ea21920fcc1f905b510f6116808b0879160e0c5884486d70dac1c2457d823605ac4554301860224a22bcc21d0f29150e2a1872e8aaf0cd419781de8a9f0c6410d44c791fe150c3b0427986420cbc11e427384c6130a133c27904ce130412c84c684cf09cc133850684f309e412f826b097d150e2a18711045a1cc22a4c18502c5150e114822b0e0901ce03981c08437086c1fc444b801a112a29bc04f11a10a261448892886705ac219410d83120432294c16f0f69122608e8910890f05ac483448582d62422108c21111d9094e040825288c705ac43340bb820a02ea0cdc1190335116618785e8884b05ac231441383621522208c1b10b090fae00e83ea876b0a6420880f680a303dc121805108250ece175890a875b05141ac43a9824610bc0f3437d827e23f2181c18906050c3616d80c310e10686186821d03410b461738243052a05ec168436382d61fc21a9c1bb03bd0be61bc82f8821b0bec0d34025804a043401140bb86c602ea1a6c18b034d0b8e0d8856885af0df408142c9832204c20e1c40d05ad066e05f80bd033506d610781ea836306d401681b0836b06d400e802f08421514293855702ca04fc0bb8299023615344308534836b00bc2a041b1805e14520cdc379020505a609f813b0acd0236111824c809b201c103880e807305a40268039023a002c09d819b036214a432785270c82007414c864302ca21e4326830b0c92023432585fd1156109420088c70246194c11385e8836300e4026819b001605ec08e81b10e2a007414c806f0e561abc0b3803303ae215a0d8c039009a05a40cd813b0016059443c81b10e421c7c2a0854302ca1c6c04681b30e3a080c49a41b18072059402681690336002c43c813b02f6047400e829900de06c40da889510c2100429a85370d7222ac04686b6836b1d442a6854f0d6a0234019874f076622420d8c6bb10c21d4a0cdc13b02f60474381863f003a0a6438281650d56218438541698072013409d81690336190c09d81690336002c0bd811d0e2a1cac22586ae8337047447e8847013224e420041698c7e1c1409d811d0e16225420081690d5501c60b385fd084a066a026c02f0073070c1648039008601c40da804d0efa06c43c0404d809a21dc2c142c98e12152c02640398072070e297804d0ca900e601c8071827206d201cc1b5038601c401c41c380860c2c3b7804d06aa0384068831f06560d4c2bf8047036e06cc2428489058e121a0dac2c90ed100e63c18587007106c644a887d01ed05860ca88c28243059c46340f780160b8a043c055115e0764499408584320ea2028c43b0699013603882c9007300e432387430e3205ac0d9801d00de221c01986b28073002c09c817b023a1164387801b007205440b586870afa15e43d68043006601bc1d583ad07660ed41e083cd082a005c01d804d069607840428087036a06c402880f68073006c005813902f6047443c80390a5a1994343868b0532075c1858417075e103c20081c3024604840dc8227035e0584192885e8073006c02183c500661eb403783ab076a0f042008017007201cc091470f8dd218d429c816b117621e437586ed011b065402d830b004e114c046885288b31a3440183c50ddd07ce02a81f287b704e411682430116232447442c9823a1ca4005879f003a01bc33887c90dae00cc0eb83ad079a22bc02587cb009e2302158c319034d09160b782b080e30f6c03882450316232c16480fb0e1d0b2609c88cb031605ec4238401081a078407d82c901321c7a122c139048901c622c818b00e203ec0e088cb889e21f44744071831605b40bd80fb0272002c4238879080210340f082c9013219ac04c884708160edc203823f0086005c03888cb00790b26423840903fe08bc0b6829507e223dc16482e507c6069c10e87be8f6b0dd448e445988b2195409c876f8efa0f14362445988b204e449e445982f604e40058043108e1004203840b081a08fc1db81e1002e020c22c809900e21eb40d9803c88b3211c20481ff045e05b414a83f111ee0b2417283e3016e04643da43db87b61c14394818b01f61cbc224c24305ce04f4045822b119223821edc913031603ec22c893f0cc619dc005813d011608ac22483db00ed116614a876f04860b9c09e84591283026c419493f831603ec0bd811d0016010c43b87a10fae112c36c4877827a002c04588770891244e0bd811d0ed219c4005879f0f921b5c225c16f003a112a122c16d05461c244898847081210041228718927b))) (q (ReplayFast.packedGroup 6 0x6cc08d81e3085210b41d784050526222421241478856105c45081e681af075406b40e5861208cc07282be8233009403040bf82320e9a042c6af017e1acc04286bb028e16dc35686ab04ca0df421086bc828f02fc01686b2810b1ad435580850d721ab405f86b302ca21ec200840d005a16dc21086bd01ee0bbc2be86b1083a1adc0c88904810b1ab435a830b017e1acc09f8165028e0b0c46682270d7a048c20084050afa109c35b81210d7e04641ae8084828f1ad405f86b302ca0dcc0a382270246101c42483790c5a1afc0d981b4828f1ad405f86b3111a1af41bc862d068a1afa05fc0bf0d72051c35740bf8296066c35886ab017e1aec0d886b9062e1abc0b68139108e10043e381a5107a1af40c385b7052a1adc00c87a30d6906c60cd86b10d5602fc35d84490f8e1af20cdc6ab017e1aec47382e5062e1ae40a286af026306140b6841d048204c20a3c6ab017e1aec117816d011621ec20483df00ee1ab209ec451113502fe357813d030a1ac409c81870d6e18b435a816b112a06cc0ea8407109202fa09ec8450ee204d431686af0402085c35a86b7020b05ac49b40ed801621e2072c3770675035e00c891e818b0d2407680c481930dac06082be817f07a40f180bd86e6080413540a7862e051a04bc13903c1024e00e829902f60d6a01bc097006e06c405e841101260c9c064833901ae10842968589033616342098047007215ec0db8213008615c40d984831162087a04bc0bd0362025a049c037017a10440d88581020a158c19b832701aa034c06480bf0aba08ec048808b045a223425780e5014e024c255410580e60cdc19380d50192108411d80910aaa0cb413980b707460d8205ec03700e60cdc19380d501a6032406b813d017a04142a9823b111d041605e818b027a04140158522820b02f40c5813d006e0cdc19380d5019208ec04881050056149205ec073017a057610b83f8817b0cdc09e80d502ba05141278073064e03240e38551034e08ec04880bc838f0cdc06a8145049e04d403983270192069c11d8091039209cc2c8858f117614c2028c2ed00a1057603981a4827b01cc0a5883d006e035406980c901ae057409e80d300e6035441f80b30202237a0aec14b006e1dc406a80d30192035c09ec5250056154a082c073066e0354473888f049e21143b880bd839209ca01bc13d02da08d413b815d024610241d880d50192024419b8327054608f403980bd11ce093c082821b04e6099c0e481c7039a069c0c4803711960b9c490855b050a137a01bc0bd0a66158404584ad097600dc239421b80e604f406a80c9046a024413b8337064e0a8c11e8531043616540c481a70aa2085c2c788bb0b21086e03988e70aea05b40918401052a08dc10d8591091214f211bc073064e032405e83610b2e0ba447b84df0a16018c260410580e61f1c08288d309da09bc2cb82e90b2905760398135028204e40ae81a50aea057c2a44235827a01cc0a38235026a20f409c85190056151a11ac13d00e6051c11a82370056144428f83c50a2508de2a3853f0a4e14542a0853504ea153211ac797027b06c41518337064e08f42ae822f027a104c06480d70a5a011c021847c820b01cc19380c9020905a612083b2822b0dfc043410591a60d82072c073094a035415e84a10536023412b84a280e705a418b80c9064e0c641b08305065a0c4419b80d5012208dc11a8073038215842ac825b119605142ad4073846a05a418b8073013215940b4831706220c9c19b823701aa0324048831906c20c14196825b033e022c0398235013205a418b827706220c9c19b823701aa0324048831906c2034c1998305070e0cb405f80bd098612bc25684bf098a12f4072827d01760414166839507ea12ac1fe80ab022a12c211ac169062e0c441938337046e0354064809106320d840698333060a0e1c196855f0b2616640ce808b04b608b4261819f098a0e5425e416986660c9c06a80d30192035c0b4830b05fa0c3c0d8832d0b120e1c1b0858d0b02157404884130a5a011c045804308ea11ec23c82cd072e11bc055847082d301cc20881b10aba04f604c856280e701cc0b481b108220c3c2c6830b01920c9c1b080d3066609c41c38581065a0b7406a80910aba022c25184a9094e0b341cb849b01561272039c169086609c419b8333064e034c06480bd062e0c4418c818b065a164c2cc838706c204f412e889b026202a411a813504d201cc12c84d6827b0c5c064832706320d84069833304e20e1c0b483110b32164c19682dd027a090c134c4d309ba136c0cf839509a909760b481b10ae20c442bb416984ba0c5c21982dd04d200e42b885670ab605a447e42698866097418a82a306660c9c05f80bd113602ac16b425d854609c412e831b03620ffc2b4425d833209a2039c4d9094e134426d825d00e510ce0d882dd05ca09a418583170a3615a4208855d052a05b411782af08862134232856284d309c419b832701aa032419682690ad215ac1888319046a15b41b0809112761562134c271065a0cdc19380d501920ffc1b0843304d20244225831108a61602225c0d5019210cc048832707fe0d84138832d05ba0b942258453845a135a225c5930a620a54117878b0b1d10ce225855f08660702225c3110ab910ce16e82e5052a213a1ffc2dd06320c3c2c089150821) (q (ReplayFast.packedGroup 6 0x75c428418d81420854017802d0bbe00b4017813f031a167c2ec8895080215f42e7418d82ee00b4017813f02ca09d42cf8035068a06cc44a818d0bc2101c1878849113e0a4c1254275805e00b40bb813f0bba167c14a824b841e021210fc5db05ea173a050c0a1005e1caa10ac02f005a175a104c0dd11f506de04d80ae82d30dbc0db407d90b201f20b3c8eb11520c72090c5dd024e177a060c1bf0679028610480c1005e00d421a804f1136028438a8299032202140bb82c502ce190c22f88d108460f4421d81bf067a05a409981350e620a2409084590e6906fe0c881bf037a0462104c209018300bc0604209805e1ccc0f9c2b5006906de1b8816280cb00cc0eb8267084a118c032885a824b05ac3bd812483270c7c19581b706a105d60b688d90849051e1148256822304dc44a887d09c1043e045827e81931f74115876c80cf019c1c7804d019200bc3e587ff10321bac344810b842a22a444c40c980ce049c3ae87450e9e1cb409f83450c95019e1c7821f021608340338127021e0324088837f02fe11a416d81470d0e021c3744147823605ac0cd81470c6a10dc0f9411184fa049c402858b0d1e075445d8267026a04e411387f510be00ac0dd833d0c21043e085820d00ce049c3e8837f02fe19c404386d68217019c394874303aa0e3c10f804d024e1d2c0bf837f019211a40cd864681970dac1c2836d02c5030601685d080cf0e3c093821f05e2019c060802f02ea08241c7803504960dfc087850281830824017838f0e660dfc064850280cf08241c7827705620dfc28182750716042c0608111032612640658067006a052409f84e884ef08241c782cd06fe09dc28142f1824e0bdc1788175041200bc125c7550e460074125865085ef0bc4017873285b720640ec86e8821f043c44d42778216043c05942758a06042c271424b83aa066a02cc18300b223541a08020839b052447881cc849323c4472813281970e2c1c280cb06420d8210ac16b117d08460bd8210841f006c10740df81aa037a0cdc16b0335039611880e48423047413b420f823609d2105c1410879037e06e80de83f3131c2a141e3806a1cda026c04d03c607e44978744827707dc2e880550b75013609d804d0e9907e610682050e85078e10a821104121d3a0e6c8bd01c5064e0f181930a0a0e842734193873e0e741cc84e48277082c09d4127839a049c0c984210c060734093819300561cda0c9c27d03260b6a0e6c20f0705070e1bd833a83270a6c0c9816305fa07341bd81c3049607e427b420f84920a6c0c9816303a60be4017802d05ee10842eb85e10ba2167c10780c285ef04d41ac424985b60e0a0c7c18f05360bdc124830c85b721cc0c782f905360bf444681cd061a0dec124824b0475046608c802284cf05ac212842f117d095e0d98256824f10840e6837305360b6c093814307460df430685d50b52099c2fa437d87360d9c01587470e5203641ca837c8747049c1c14105840a0412061c1b304e1020647180c30712020216dc1270706108416d85d50bea16a4306813904cd0e0e017803485b700b417b829b04fa22340e68367046608c40e1839b10320e0c16d439b80561d0a1cbc02b0e310e560e9819302c507de02b81f6870f14bc296833a870706cc17b88cd110a0dcc113825686fb0d9c01580d903aa1d121b3c02b0c8d0d6e1988321036d0d56471855703be0c9411d4267912a101c424823f080220d40d982670b7d03660d9813702d61dec44a40c381b220b4061421984320d440e7835f114d0d26363840e83bb0a7c0ee433f83ae09ba0eec1dd02c50c6e0ca8162860f02941a441c383260d9c0e1426386161fea0e1c193096e21040b141738036220a09dc2110ead031e44b890f0802098c0e140b58366046c215833f082e07a421282931189012604780b4806b00d4183831b005a002c0b9813b023a01242e64035818e00b4183800b0276047418d85db0b9a1744045859f02ca225c11684090802102c1ef83b7002e173c00e806f075600d403c40c786aa00b4183800b0276047418d85dd0ba2167c0b280c70bbe221411385cf02460074037840106b60eaa063c02d0ba2167c2eb85cf027605cc08e801d0532031a18dc42106aa0c6c391806f0eaa0c6c39981650ca21c8c00e83070366221c1adc03301090d5601685cd0636108438940498ba201242e7434986aa246a024c099003a0124042432790d60212183c02d0ba6108418387408637066401c830782ee1c9c38b813f0532046c00e87390c8a031e13a8084809305b414b806f108e102420083e9075e01241d540898112031a0b4c89b0322026c0b4813285c304fc09c87ee85bb04e409f87f285b700ac39442d988be1002166c02d0bfd0ac6016802f0bbd024e08e8092855f062c158428582de161213ec03705c509de00e83b484eb05ac430427182d60b62137c16f10dd07de02c808480c307dc030426980aa1b4a133c487063a0194468426581320e0a12ec369113500ee021803a82ab05ac0ea820502a909660b581548103020441682da84af05ac43a423d831606440a64237836605ac0a082d8846b00dc2a2411f823e1062040c2db01020b8210dc295052e1eaa0f1c4ff0a020e6c27141e1909620ca0e6c2fd1199071e1bc8307058506d614b8099055d06c60b582bf057a0dcc11383a88337) (ReplayFast.packedGroup 6 0x456106811485ab01ec3a042b380f61cca044c1b3084a10bc04441118e7e044439842a786220c5c40d42a582722252122c8dd026e0d220fec49b007211ba0fdc4870072078a0f5c3a900720bd20e2c46f012611a20bec37105de075c0494159824e0a0a0a9c26f02b2107a0a3c6c3045a1b8a094c0d7060501ee03d812900f60206093818903ca0a6c3e3814b028a0aac0404129818e049a086c13504021212063c217021901ee03d82d500f604a406382ab00561cd4395872f0e0a07e438a88cf02de07aa094c07b1076031e015841280f701ec09480c680f701ec0a3802b0c9d051e0a380c700f6054a0aac14102721ff20a9c189060a1f1c09a81a7055608e40e281c902a600ac3ad415380561d4c2638767036613ec27e839902a9051e41d80c7848a01ee063812906ce031c094807a82870dd4179841f054e054a094c21707d901ee09480c7023e01ec0de84a100560d1404281d710d6051c027837503fa0e8203dc129023e050c44a8401005605b408d81e302fa01ea094c0c706020a94063812d093e05b408d817d027200ac44a8401081a04a40dc830d052e21440e981fb07420dd41598288854b031c180811f80560e7a063c16d064e047c15284030d3205043e381450cd21964063867e854b047c1938403054a07540c0816d02361f1c48c813502461004428802b0c810a96349844f045210241ef865705f6199a08fc327023e100c152830503661f1c11c891900561d640c481a705561d7c0e282f309f50a96409844f045210241ef878905f61eda08fc181064e00642018431036607540c4816d060a1f1c0d38239123204d4100811f04b20a940e284fa88631f1c0158135028a10c43a8440390760c9e1b384a3080612840088327027222cc24f432780560c9c1cf4403830205b408d802b073e075444a84030801128e0158432894305040158344893f00ac0f143038886107a155c21d0605085614b885108860aaa03dc30d042a0212008c01100f50206040888c893b0dd40aa444790920a120b9c173086d0ace04c82b288631c6c3a987390e1605b4063441f86ea0bcc155440390a20c321f6c30507f1032648c80c8867f08ac17dc09910b9031e14b8229013201bc06383f0859f111c424833e84cb0244139405384ea01bc1fe400d8c8a1934321800d0c7d00460298010848b00ac2304243845e14a201ec29505d20dd42c38431085a07fc1e18245055601d401e41eb81160992085c1d70215059609b816481bf033406f410d821a049a0f2c2fb024d02d60b580b4823f046c08f40e581ca20e20a8c4030a51041e3bb87890382143c3c8400d801a05ac43c408983d605440f2407b83ee10ca02bc189024d004602b836c801f08b4121817b052a05b4173816500220b4443c841f059e0fb4083807b001e0222016c02d10310e5e0168396870f00b41c34367805a0d9a24dc02d10211266016853a891300b42bf4487805a1d2a241c02d0b1911f6016868a88f300b42c54471805a152a018c02d006111be01687f288d300b43d84465805a202a230c02d0e911166016868c88a700b4401444d805a15ea225c02d100110f60168806887700b43ff4433805a1d12215c02d0f81109e01687c8884700b43e54419805a1f4a20bc02d0f99104e0168728882300b42fa43ff805a19c21fec02d0cc90fd6016868887e700b434743e1805a1a1a1dac02d0d210ece0168646875f00b43e843a9805a20321d3c02d10090e8e01686ec874300b43a6439f805a1d0a1cec02d0dad0e6e0168634872b00b4366438b805a16fa1c1c02d0ddd0df601686f086e300b4362436f805a14e21b6c02d0dd50dae01686e886c700b43794361805a1b7a1a8c02d10110d160168746868300b43d6432b805a1e9a190c02d0f3d0c7e01687ae861b00b438c430b805a17ba17ec02d0f650bde01687f485eb00b43f742f1805a19f2177c02d0ee90bae01687ec85b700b42b942cd805a1da2158c02d0efd0a360168786851300b43844277805a1df213ac02d0ca9087e0168784840700b42d441f3805a18420ccc02d0ba90636016860e82ef00b42f240b3805a183204fc02d0c2501f605b807d016500460b282d102f60b9c1218295059e041c114816d108e21e4204800d002207fc0da809e82cb08a40b6844c82c3112438240a183b20282032c1b300c904fe1178174825f0f840da4121850e20ba050c019052a227446a40718afa10a41b1403588021092017c30b051a02da016c0a1033209f4016802f006a00bc090813f056a10d40b080710eba080c0ea80c30ca101c609f8121056a10d40b08165003a013c08d81770532063410181d50afa01c42fe840105de10dc44a812f0c990636193864a82cb1c7410181d5018619020b0c04f02ca046c477874f0eaa1c6c00e82990c921184042412183e600d402d8195027e23d421a8161004a013c10f8275031a04fc042886b03ae006c0b2811b02ee193c32082990c7e045c1d78121080221ec3264275843e065401288f502c2016c0b287530eaa1c2c08b812112061d4412082ef0839087e21a804f027e087c0c6808503ae006c44d809b032a059408d8177052a0bac48283f2843f226c04d813f0e360f8c385418d810a21ac328412186161f3a016c18d043e0664016802f058a048210fc02d005e09d410f85cc84eb00bc4598034842b)))) (q (q (ReplayFast.packedGroup 6 0x116c17680e8812b04e41e28039040501d600d81d7115a0c72017c39d005e06bc20983ff00860c741e0883502ae14dc213402f88260ffc03a84230642109c07882cd073a22bc017829700de0f4441a83df07d210a419f8095050a105c04d8925083103c6190839d005e0264166402f88260ffc21380750846081c0218157009e22bc41a83d500da044c1e584370822056414183af0072021c0f8842b083206e40c88133067a0d0c06f802f011901d61ff841106420e740ab804f04f60ad444d83af013601d421388d107a20fa422e82cc80eb104c208827b056a0ebc171819501be055c027839d0066109c46881bf11620d641e883cd0266105c078813507620f0c12082190fc61064166807505da043a13dc411085600e421083ae82af104422a8435085600e41d740f1882e10440ca841307fe0c8402d804701e603c405680b70136029417283af007210ac1ac8903086a04d4120804f073a00cc1668427011613c41e883cd07d20ec41e1845d04fe01d43f1404b800a055c0254009801209ea251c0090b9512860048618893f00242e04031801200c224dc0090c15124600485dc891f0024290441180121042237c0090a2d11ae00485b488d300242d84431801216aa217c0090b591096004859c883f00242cf4415801216ea201c0090b910ef600485bc871700241c543bb801216e21dcc0090b890ea600485c2873300242f64397801217c2185c00906150e1600485a686ff002430243678012178a193c0090b410c2600485e0860700242e842fd8012171a174c0090c2d0b5600485a485a300242d742cb801216ca101c00904050ace0048620854b002431542798012177a130c0090c3507ce00481f2849700242eb419980120662122c0090c0107e600485fe83ef00242e741cd8012168a0cdc0090c0d063600485d8830700240c64181801218720bbc0090bf105d6004861482c3002430f41518012188a09fc0090be504a60048608823f00242e941118012189a082c0090c5103e600485fa81b300240bb40d7801217aa064c0090b99030600485e6817b002431240b3801217da053c00901650286004851c813f002404f409d86b20ea2044c461040e1192043c37f02fe0834043407d87e60fd42be83e080f70df401c836080e301ec0b5807107fa0fd444088b9085204e40a0857d05e211f445983f280e301c41b683c5026a03041704071805a081c1e488b9046e0e8c1ca8071026a04e41be80f906c101ee21183ff07920e72015c009040606cc208401989220e44247400d862e24a2004c02b00fa0024006870b0e9e1e4c0a2814b00321d42004c02b00fa002403d800d011215e404e80190f1e1ddc465876a80330024006801908921ce204ec313001a1d42044c07d005607b4004807b05460034044870b00321d5c3a8837f05d2029c18b814b0e561ce4117813909da13e413c83848113003438580190012003422482e701120514098872a8113003439c4059852a0bf200fc20104d9002601580090033003403d875480130034004808900fa1c6c04e88370e9e00641368313040201643ab4019801a007c03e80890622239c39c88370e9e1c6c162875100320144135821d0ead025e41087f907b6206a044c00d00561d4a03ec00d023d00d614a80c90d3220a43ee82e906ea05d200cc311020201f2008c1510b0d003601580d900320a540448183002200d409a8145001a092c010403580220064151808901b201ec4958793020a00d40c280cb012e0a540b782a30e6a07e411c872f06fe11ac0944097852a05bc151811b098e060201ac2a3020a0a540b78021023604fc06b80350019008639781610e4d006604480d900321d8432781110022006400480d9028a15e43ca8793020a1d9c1008721013a016200cc011003206140a287708033022406c801100321cf441b800d0e0e1c9c39d822d03aa095c05e82668033022406c8011106e003400c872f0e5a03dc20a83bd004207dc25c4021813a1c5200cc009030600640b58245027206cc3ac889510fe075420080c3077210343d181ef012e0b2c0104089811200440a580d9014e0c5c18987930352080408280a1023605ac0cd8295027e060606b8443080214a40c0419b8c9e0984042413f82d6046c14a822f01ae1c1c31f84010549028600881a90402060c0e687310e6a05bc0508084820b1c343ad875f0c960a541ba82e9027e1cb2044c011029603640d68309020a0274189879b108606a40af8201111e0afc113837303361cb4044864a83370754004819b0e6a016602c80848337099c0d881390c89041600883130e4a00440d688430e2a1c5c09c8641020a1c720c0c735084a194a06cc07b0e2601ec39182b300f6004400c865105a21d9441b83110eba239c0c081d505aa066c10081a904d6052c1b980d90ec50b4603d80110ca201bc159816b02360fb4117829701321e2c200820b05ca035c3b189290eb9073608d811d0e4d036e06780db03990046193801106cd01c61b68071073900460158303072e02740088183010a23441e783bb073105960b282d087db08bc212430380f60c0a1ccc00900410c9e1938396869305ac46d432780f60c0c1b3832700560a640c1841303c60d6409a824a864f0a640c1802b082604e412543038056121a180c6a10d020f6c32e42fb806e15ba17ac1d50fd1) (q (ReplayFast.packedGroup 6 0x12143254027906e005a00cc03d0032009c16383930919009e24a847f00c6120200cc01f002a0064249401f899e132c1c884cc802f006c14d8007002e017a005c00b000d005e14d8007053a057c00b82b70576007c0148027071a001c49680bf01be01aa014c15f1162240c2288439015d007e15b80070536057c00f8067116204f44814017800e0a6c14e815f002e22c412e8902802f00a416182e5061e0a6c022804d003e005c1cf83e10876021c1b540178526057c003801705a610ca014c3790572019c00fc3a1002e10f200dc007003e00a400d88f51162052419e82c90376091c01682bd058201cc0e1402d850e0b7c15f806706f2120a00dc029000e049c038801b044e08cc118800b032a058c03a81db06e60aa415f8073051e0cec1ab80e101a2011c0e8400b808a0fec02b802f002e05ac01680850766078c21984630366002c09c826703de21fa00dc127008a00bc0e382c106e60dec00d83fb00f2005c01681e3027201f200dc2bd00e6049c022802f032a058c0e981db00ae005c04180850766078c120801b02f6002c09c812b016a103a038c127008a04d403881c7057a0b04039828b06e60dec040816303a601f40ed80570107005c2388225067501f6022802f07f6013403c801700f902060178171032a013403c8017005a01f612c81b3076501e61cf83e106d610ec08a843c80e304d414882bf06e60de4038831b00eb08c4119822703a6076c1c38075089a122416f407584ae00ba038c02f00ce01341b183b5090a10f2014c029000e01c40c8833d06b20d4c0b14071824e001c02fc04503f6005c02bc03905d501161d38017090d00a6003814d11ea08f40b18127008a076c48181bd04820cb402b82a908a2224c1108029019a0cec0fa8923068e073a02bc007047a058c0e9814d026a00bc15e82e5086a013c02b827707c2112c1b5822d0696022c2204057805e005c0b58289083a0d12022c1df0aae0c9419c824906d209341048028803f007c19283350622001c0c581a5057a052c11d401f800e062c0b180070316077c01181f50b05001e0228007003e031c0408045800e015c00f827904c207e40d98403078a0f2402281ad0565015e02b842f00be001c063801e80bf001c165405785aa10c400382cb083e081c14d805702c607940ea81ed05f206c409c8141070a063c168401f824e07ca003c0090622001c16a841f039a10c4212816b03ae20dc473842f070a081c108813903620b440af80fa800f0024188805f000e10541818071003e20dc0bb401f810e007a038c0090606105418883f904d605dc1bc80870489001e1888071000e07dc042824b05321214107820110d9001e08d831100ea0e5c24f801d00de00cc41b88e702ea0dfc457800b000d01d603883c5117620dc1d44071862204d409c877103520614100837f023e042c1de405f81920d9c19383bb01820f140858135124d011609a8139028204a417483b9030a042c0d08213020900f623d8475058e11da01dc00301b2000c1018411045e05b405383ed081207fc1ef83e90616090c0da807711f2027c1728083036d002602281988007000c16a8003001201d4007816f052a00ec0bb800d042e03e43ca8449027d00ee20a81ed040e04ec498808700be119c00fc21d0489000e001800f00ea002411780790546019400f846b059e090a00fc38f0a9e0c4c10e801f00be08e40384003801201d4007816f084a010c0d9803d000600ea03cc2070426007c032803b8752153c251401f88d6153c217400980ea003c151836707760c9c032810b003e0022001c16f110210a4216883500060f0c451803b084901d6007808503ae05bc14a83030236107c06481b307da04942008375121a0c242a7818c801f0a5405984310496127c08d816d001e0ba407d800d02e2056c0ba400f81660304050848f05ce0504007837f028a04c2002c3350f31000e0b7800500060d3a038c055092d01ae1af835d0121014e47a82da808b005c053402b915e015410683a4802f00bc00b804500e2080c01581f300d60f241e28183026a0504096805280e301c421083f280e301140b581b3006621540358899078a06441e0883511a2013c01480a5026a0272035c1b302d600cc42a81d711320f1408583c30272028c1708213085a0bdc3fb82ff03d101161c5842106f9005e0178017073606cc02283a300d60d844588071071501ae01c838a808b005c1cd802f008a07541038236808b005c1b680170716065412a849906de0b14017816b00720d841b883951136240c037820b06d211441208099066a10741c182e510bd005e0178095008a005c02183c911320f141e0823f078e04d4203806b06560d6418f406b906a2344027813502d6059c109820103ae046c14c807500d6028c3fb817d02d60fb413181c480d710d41c0405386b20d4200bc02f012a075c0b5811b04060bc41fe829900fa11f40a0827100d611f400b8202808b00bc04a816b023606cc01582f107fa0a6403e847d008a005e13a814102d621ec0458401081620d41db80170002196c21a4045805e06cc08d816b0056025417883fd053201f40eb804504ea014c03c407d916205241fa833d040e05fc0dc890080f300ac0c881b3058a05ac23e814110f608b404584090802101c1ef83b100fa212403c8903017209041f7841d0502) (ReplayFast.packedGroup 6 0xfda004c66b0f7e1ee438f86d100121e8200cc003001e013c182831706320004419809b11f20f941f383dd080a0f3c424833f002600643498751115e204a00cc01911a20a1435240138c6e1bd41f686d8800f002c00382e500360084017822f00260c341ca834100ca0ff2009c003045e05b408d801d052e01bc04c81b508ae0fc42218445109a0f7443180770136004c44d83ab06c200cc178402185120dc413b8275005e009c08581c104260c54146401b88a600bc1c1846108b20f14085813505ba0d6404440078016000c003801b032210d401e80df04fa0094077811902660ad406d808d049a155c0b140078006001c2108020800f00ac00d800707f600bc0018035008e07ec08d816d00721004423813905ee086c49882f0807305b408d81d90212214402c40358006087c01c82ee8057000c00d8465005610840f5402b800610d40c8811900820cf409a889b01360c7c15883e3005d006e001802b04fa065402d801b01be038c0228117016e023c07580f301ea08e401a8435037e22d4191832f000a03f410c82d6806b000c01781fb008e00d4051807f029a0f1412f847c808f01ec00140458006065406f802b04fa006c02d80e3014a0124058403d819e229201ac00300ae0e9a015c00300a600e41838478804307f40014019806a209a00ac0190005003e001818b00450006001819500b600541d68217106e037c00d826d0056038c000834d000e003c3c98135022e02b404d80110fb21dac3eb87c308921f6a008c2e50022070415383e30f710046008878d0eee05943c74011812e0f8c0b687bb01da1ea2000c003042e09b441b83ad000202141a680070f2604d4460804f007e004443586450c7e19342248650802300843994001842e0004007c003069a02a441940018006065400d805b042e00ac00a80df01c609b441b83ad069a153c00381170f260b94056813501362304027801103ae00f401f816f0002009c4688835085209bc3b9800f0f4900060b781d7000219e433782110cc500060b78919089e1024200840703fe20d442484f102a60004354866110f21a1201fc2e5033a21ac18086a6807b070401e819d10d61a8201ec16f007a19dc1f1866a807b075c46883c507a61f943e280930f41004601d801103821bfc36883e30db1004600886c10d861b2c46586c88023010c01e88770daa1b9437381470366004201ec7010da605bc007403b8c7618bc31b8639089218ca015c0d1008e064a00bc1a5021a069a004c2130215001e2108003800600240ae80068007000c1828008800f00ec0bb801703aa000c0048007087e0aac0b78245040a0dd40f38017007605dc015813f023a05e4003843f02de07542148851073100ee0158017000600ec217819b007a060409b8895081207fc0038161045200240b582ab0286054201ec83b001100ee0ea803b070a05e40038469001205ac155846b06ea00f441d82d0807b001c234811b04520bcc10a81cc807700ec01e81351176047a01ec7c7001100ee004800702720aac0d988bb06121274248402b800600240a287c6802f02cc00b80070942113c20483df01820cfc1cb40178006002441d82e8801f08ac097833e801b08e415b835502c5000e00680030012001c00784a0801b000c01d800708d20bf400681b3087d0036003803b092200241e48017042e00341fc83ad01ae02f40ce82e507b6126a001c261007a0b2c0fc82790006042c201400383e6000c109802a807b098408882cb04f2100c01381f8806f05a407e402d8316058a015c3650549009e0a083c4803f10d419e80250082018200dc05d11e5006610e82ae802b01cc0ae8015066e035401b846f014a226c00c883b049d006600a803708de0294039833301a60ab41558388802b005401b846e802b08d40c582fb006e01cc2ac852b01f6239c021856b10ee159a001c01b0316005400181890031000e00d818b000e006c0c58207031209e400184908037005400d8183040e066200dc015032e06440f5820703f500661598017800e00ec0b04015832a061c004400b802a0a7c199833106520ddc160800b01ca238a005c377053e0b0411382bf03ca001c00b800b0242238a00bc19503b90056003801700360a7414d829302be20cc0128023009e009c08c838d019e0374020803f062221143b882530266052c09a8201012224b405b81c90226040407f82c3044e00a400a801f003200ac34a86830c7619e40a7816b05b20d22015c03d005a00ac411403d917601343f5802b808600aa00cc03d008605fc02f811b00321a4c352863702d605cc17a401980321a1434b866d03aa05ac108401f808a00f402186990d3e0066176801e802b02dc08980150032011640b869d0dfa01943f04019816e044c022804300da0f542068051003220a2028c08b01ee1de2022c6990116196200ac135008a00540bf805100be05ac09184010836117c17a863c80bf19dc33d850f0cdd01460bf88bb008601b41eb83d50796106c45782f50db9005609a8015009b18ec45d86da802b04d400a87e510d61a8a00ac08b002a197c015879c808b00b4022878f01162072022c10701161a4c043881e805b1b3c37086f70dea014437c4029810a00a4016804510d61d543a887570a1e1ce2022c72f0e6a1c9c2878732805b194c32686510a1e1912014c74f0e5a))) (q (ReplayFast.packedGroup 4 0x1446b801f03c20004006803d012220cc012825b015600dc00c400580260a8c001819f001e0c1418b831900e620cc05580030316009401b80df000200f449180ef000a073c00cc0c501ce040a002c00306b600140d582a10059004e00182a30316037c41e834d000220cc2108023002600f40e48019038208e413240198f2e000a009c00304a6088c2ab802c8013001c0048003003220f409a818b003620cc011809b009e23e41f383cf0026021432188d10e55004e00e80030002062c41980230136013c47c83e507ce0f7420283cf067e008407d80128043234445787d4803b000c000809900de0a5c33986310cea05bc0eb80551066108404d867911f205fc1f383eb079e012a00dc00312820f8a00cc0030316006c00c80fb0cd50066001801b0316006407d87a08033000c41e8135069a080400c80430002062c06f8847080e0f64011804f007a01b408980b701f6024200dc003011608ac12a883d069a072c10081350546062c06f80010472006400d80430cce19a43318847043a101c223866c8037000c12a848b08e60b9c048803d08aa11b413487bc80330214320871b090a1c52004c003000e062c06f8319062e0c140078019000200f4065800d0122248c4198025015600dc004822b0116131425884af08e602ec0348031077e) (q (ReplayFast.packedGroup 3 0x1c0058009000a062c00088150fbe1a6c37d875b01f6009c41240098016000c003800503160024006834d03460b9418b800f026a013c0ce8013007e000c00383171066026c00840138e021b2437283db0dfd00360018009000e0014100800d062e003c027819d02aa20cc04d801103aa030c01f803a801b000c00380050316004c00680228027000c0c587010d4e208400b87e6801b000c0278007107a04d4100800903da00140c580df02fe005407d81c9007a032c1288239012200a413986a10dfe04544154009800e002447380030316067c00f40098f2a001a002c003000e062c06f800900260c6418b800f0382) (ReplayFast.packedGroup 0 0x184210006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14333 : (runProg 6 (evenMask 217) (s14333,get4 s14333 0) p14333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [32] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h68 h70 h85 h88 h94 h102 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u86 := (R u94 (R u88 (R u70 Z1135 70) 88) 94)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u66 := (R (R (R (R u70 (R Z296 u69 69) 70) u72 72) u86 86) u102 102)
  have u78 := (R (R (R (R u70 (R Z297 u69 69) 70) u72 72) u86 86) u102 102)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u82 := (R u70 (R u66 (R u65 Z67 65) 66) 70)
  have u98 := (R u70 (R u66 (R u65 Z68 65) 66) 70)
  have good : Claims4 f s14333 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7804 u110 110),(R u1 Z9 1),(R u1 Z9 1)⟩,Z2435,Z3632,(R Z7136 u98 98)⟩,⟨(R u91 Z980 91),Z2671,Z4990,(R Z7262 u74 74)⟩,⟨(R u94 (R u78 Z1542 78) 94),Z2891,Z5848,(R Z7395 u77 77)⟩,⟨(R u37 Z1973 37),Z3233,Z6614,(R Z7542 u82 82)⟩⟩,⟨⟨⟨Z326,(R Z7840 u110 110),Z326,Z326⟩,(R u121 Z2516 121),Z3670,Z7165⟩,⟨(R u88 Z1180 88),(R Z2748 u85 85),(R Z5321 u86 86),(R Z7287 u74 74)⟩,⟨(R Z1734 u2 2),(R u121 Z2931 121),(R Z6147 u110 110),(R (R Z7420 u80 80) u85 85)⟩,⟨(R Z2058 u102 102),Z3282,(R (R Z7039 u74 74) u82 82),(R (R Z7593 u85 85) u98 98)⟩⟩,⟨⟨(R u91 Z557 91),Z2594,Z3799,(R (R (R Z7189 u74 74) u80 80) u85 85)⟩,⟨(R Z1329 u30 30),(R (R Z2804 u86 86) u102 102),Z5404,(R (R (R Z7310 u77 77) u82 82) u98 98)⟩,⟨(R u4 Z1834 4),(R u57 Z2953 57),(R (R Z6298 u80 80) u85 85),(R Z7459 u80 80)⟩,⟨(R u108 Z2250 108),Z3412,(R (R Z7062 u77 77) u110 110),(R Z7733 u98 98)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z2653,Z3868,(R (R Z7214 u74 74) u82 82)⟩,⟨(R u91 Z1392 91),Z2856,Z5733,(R (R Z7364 u77 77) u110 110)⟩,⟨(R u101 Z1901 101),Z3100,(R Z6394 u82 82),(R Z7483 u80 80)⟩,⟨Z2350,Z3496,(R Z7081 u80 80),(R Z7761 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z7808,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z2443,Z3639,Z7141⟩,⟨Z1004,Z2676,Z5028,(R Z7267 u74 74)⟩,⟨(R u91 Z1585 91),Z2897,Z5854,(R (R Z7403 u80 80) u82 82)⟩,⟨(R u101 Z1987 101),Z3260,Z6622,(R (R Z7552 u82 82) u110 110)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z7845,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z2553,Z3742,Z7169⟩,⟨(R u88 Z1234 88),Z2762,(R Z5326 u86 86),(R Z7292 u74 74)⟩,⟨Z1787,(R u121 Z2935 121),(R (R Z6176 u74 74) u80 80),(R (R Z7445 u80 80) u98 98)⟩,⟨(R (R Z2063 u72 72) u102 102),Z3316,(R Z7045 u74 74),(R (R Z7599 u85 85) u110 110)⟩⟩,⟨⟨Z637,Z2626,Z3816,(R (R (R Z7196 u74 74) u80 80) u110 110)⟩,⟨(R u91 Z1378 91),Z2813,Z5409,(R (R Z7317 u77 77) u82 82)⟩,⟨(R u108 Z1852 108),(R u121 Z2976 121),(R Z6318 u80 80),(R Z7465 u80 80)⟩,⟨(R u108 Z2266 108),Z3441,(R Z7066 u77 77),(R (R Z7742 u98 98) u110 110)⟩⟩,⟨⟨(R u8 Z794 8),Z2657,Z4669,(R (R Z7222 u74 74) u85 85)⟩,⟨(R u27 Z1404 27),Z2861,Z5770,(R (R Z7371 u77 77) u110 110)⟩,⟨(R u37 Z1908 37),(R u121 Z3137 121),(R Z6538 u98 98),(R (R Z7523 u82 82) u98 98)⟩,⟨(R Z2354 u14 14),Z3524,(R Z7091 u82 82),(R Z7767 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z7815,(R u1 Z104 1),(R u1 Z104 1)⟩,Z2450,Z3645,Z7150⟩,⟨(R (R Z1039 u68 68) u82 82),Z2685,Z5052,(R Z7271 u74 74)⟩,⟨(R u91 Z1598 91),(R u88 Z2901 88),(R Z6102 u74 74),(R (R Z7408 u80 80) u82 82)⟩,⟨(R u101 Z1997 101),Z3265,Z6674,(R (R Z7556 u82 82) u110 110)⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u24 24),Z2568,Z3747,(R (R (R Z7178 u74 74) u77 77) u98 98)⟩,⟨(R u88 (R (R Z1250 u72 72) u86 86) 88),Z2777,Z5367,(R (R Z7298 u77 77) u80 80)⟩,⟨(R (R Z1814 u67 67) u97 97),(R u121 Z2940 121),(R Z6218 u74 74),(R (R Z7450 u80 80) u98 98)⟩,⟨Z2126,Z3326,(R Z7050 u74 74),(R Z7609 u85 85)⟩⟩,⟨⟨Z725,Z2645,Z3823,(R (R Z7200 u74 74) u80 80)⟩,⟨(R u91 Z1382 91),Z2829,(R Z5440 u86 86),(R (R Z7328 u77 77) u85 85)⟩,⟨(R u37 Z1875 37),(R u121 (R u91 Z3029 91) 121),(R Z6334 u80 80),(R (R Z7475 u80 80) u110 110)⟩,⟨(R u108 Z2273 108),Z3447,(R (R Z7072 u80 80) u98 98),(R Z7746 u98 98)⟩⟩,⟨⟨Z894,Z2661,Z4941,(R (R Z7249 u74 74) u98 98)⟩,⟨(R u91 Z1426 91),Z2867,Z5777,(R Z7375 u77 77)⟩,⟨Z1958,(R u121 Z3150 121),Z6570,(R (R Z7528 u82 82) u98 98)⟩,⟨Z2404,Z3574,(R (R Z7101 u85 85) u110 110),Z7772⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z7836 u110 110),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u108 Z2467 108),Z3663,(R Z7160 u110 110)⟩,⟨Z1102,(R u37 Z2716 37),Z5294,(R Z7283 u74 74)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R u88 Z2905 88),Z6134,(R (R Z7415 u80 80) u85 85)⟩,⟨Z2011,Z3275,Z6706,(R Z7563 u82 82)⟩⟩,⟨⟨(R (R Z480 u2 2) u14 14),(R (R Z2590 u82 82) u98 98),Z3754,(R (R Z7185 u74 74) u77 77)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2781,Z5379,(R (R Z7303 u77 77) u80 80)⟩,⟨(R u4 Z1822 4),(R u121 Z2944 121),(R Z6262 u77 77),(R (R Z7455 u80 80) u110 110)⟩,⟨Z2170,Z3382,(R (R Z7054 u77 77) u82 82),(R (R Z7619 u85 85) u110 110)⟩⟩,⟨⟨Z739,Z2649,Z3854,(R (R Z7210 u74 74) u82 82)⟩,⟨(R u91 Z1387 91),Z2839,(R Z5496 u86 86),(R (R Z7358 u77 77) u98 98)⟩,⟨(R u37 Z1885 37),(R Z3075 u44 44),(R (R Z6362 u82 82) u98 98),(R Z7479 u80 80)⟩,⟨(R u37 Z2291 37),Z3472,(R Z7077 u80 80),(R (R Z7756 u98 98) u110 110)⟩⟩,⟨⟨(R Z907 u2 2),Z2665,Z4949,(R (R Z7255 u74 74) u98 98)⟩,⟨Z1467,Z2887,Z5785,(R (R Z7387 u77 77) u110 110)⟩,⟨(R u37 Z1969 37),(R u94 Z3199 94),(R Z6605 u110 110),(R Z7534 u82 82)⟩,⟨Z2420,Z3596,(R Z7132 u98 98),(R Z7784 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z7805 u110 110),(R u1 Z12 1),(R u1 Z12 1)⟩,Z2437,Z3633,Z7137⟩,⟨Z989,Z2672,Z5022,(R Z7263 u74 74)⟩,⟨(R u94 (R Z1548 u86 86) 94),Z2893,Z5849,(R (R (R Z7398 u80 80) u82 82) u85 85)⟩,⟨(R u37 Z1974 37),Z3245,Z6616,(R Z7543 u82 82)⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),(R Z7842 u110 110),(R (R (R Z348 u67 67) u69 69) u72 72),(R (R (R Z348 u67 67) u69 69) u72 72)⟩,(R u121 Z2525 121),Z3689,Z7166⟩,⟨(R u88 Z1182 88),Z2753,(R Z5322 u86 86),(R Z7288 u74 74)⟩,⟨(R Z1735 u2 2),(R u121 Z2932 121),Z6154,(R (R Z7421 u80 80) u85 85)⟩,⟨(R (R Z2059 u72 72) u102 102),Z3303,(R (R Z7040 u74 74) u85 85),(R (R Z7594 u85 85) u98 98)⟩⟩,⟨⟨(R u4 Z576 4),Z2600,Z3810,(R (R (R Z7192 u74 74) u80 80) u98 98)⟩,⟨(R Z1330 u30 30),(R (R Z2805 u86 86) u102 102),Z5405,(R (R Z7311 u77 77) u82 82)⟩,⟨(R u4 Z1837 4),(R u57 Z2956 57),(R (R Z6300 u80 80) u85 85),(R (R Z7462 u80 80) u110 110)⟩,⟨(R u108 Z2256 108),Z3415,(R Z7063 u77 77),(R (R Z7735 u98 98) u110 110)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z2654,Z3875,(R (R (R Z7217 u74 74) u85 85) u98 98)⟩,⟨(R u91 Z1393 91),Z2857,Z5734,(R Z7366 u77 77)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R u57 Z3118 57),(R Z6418 u85 85),(R Z7484 u80 80)⟩,⟨(R Z2351 u14 14),Z3517,(R (R Z7085 u82 82) u98 98),(R Z7763 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z7809,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z2444,Z3641,Z7142⟩,⟨(R u4 Z1005 4),Z2679,Z5043,(R Z7268 u74 74)⟩,⟨(R u91 Z1586 91),(R u88 Z2898 88),Z5857,(R (R (R Z7405 u80 80) u82 82) u110 110)⟩,⟨(R u101 Z1988 101),Z3262,Z6624,(R (R Z7553 u82 82) u110 110)⟩⟩,⟨⟨⟨(R u8 (R u4 Z358 4) 8),Z7850,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,Z2554,Z3743,Z7172⟩,⟨(R u88 Z1236 88),Z2774,Z5334,(R (R (R Z7293 u77 77) u80 80) u82 82)⟩,⟨Z1788,(R u121 Z2937 121),(R (R Z6194 u74 74) u98 98),(R (R (R Z7447 u80 80) u98 98) u110 110)⟩,⟨(R u121 Z2096 121),Z3317,(R (R Z7047 u74 74) u110 110),(R Z7603 u85 85)⟩⟩,⟨⟨(R Z640 u14 14),Z2632,Z3817,(R (R Z7197 u74 74) u80 80)⟩,⟨(R u91 Z1379 91),Z2819,Z5412,(R (R Z7318 u77 77) u82 82)⟩,⟨(R u108 Z1861 108),(R u121 Z2980 121),(R Z6320 u80 80),(R Z7466 u80 80)⟩,⟨(R u108 Z2267 108),Z3443,(R Z7067 u77 77),(R Z7743 u98 98)⟩⟩,⟨⟨(R u8 Z795 8),Z2658,Z4691,(R (R Z7223 u74 74) u85 85)⟩,⟨(R u91 Z1422 91),Z2862,Z5774,(R Z7372 u77 77)⟩,⟨(R u37 Z1910 37),(R u121 Z3142 121),(R Z6554 u98 98),(R (R (R Z7525 u82 82) u98 98) u110 110)⟩,⟨(R Z2355 u14 14),Z3525,(R Z7092 u82 82),(R Z7768 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z151 4),(R Z7833 u110 110),(R u4 Z151 4),(R u4 Z151 4)⟩,Z2451,Z3649,Z7151⟩,⟨Z1044,Z2700,Z5053,(R (R Z7279 u74 74) u110 110)⟩,⟨Z1606,Z2902,(R Z6106 u77 77),(R (R Z7409 u80 80) u82 82)⟩,⟨(R u101 Z1998 101),Z3269,Z6690,(R Z7557 u82 82)⟩⟩,⟨⟨(R u1 Z411 1),Z2578,Z3749,(R (R Z7179 u74 74) u77 77)⟩,⟨(R u88 (R (R Z1251 u72 72) u86 86) 88),Z2778,Z5376,(R (R Z7299 u77 77) u80 80)⟩,⟨(R (R Z1817 u67 67) u97 97),(R u121 Z2941 121),(R Z6226 u74 74),(R (R Z7451 u80 80) u98 98)⟩,⟨Z2135,Z3327,(R Z7051 u74 74),(R Z7610 u85 85)⟩⟩,⟨⟨Z726,Z2646,Z3824,(R (R Z7201 u74 74) u80 80)⟩,⟨(R u91 Z1383 91),Z2830,(R Z5468 u86 86),(R (R Z7330 u77 77) u85 85)⟩,⟨(R u37 Z1876 37),(R u121 (R u91 Z3038 91) 121),(R Z6338 u80 80),(R (R Z7476 u80 80) u110 110)⟩,⟨Z2276,Z3449,(R Z7073 u80 80),(R Z7747 u98 98)⟩⟩,⟨⟨Z898,Z2662,Z4946,(R (R (R Z7251 u74 74) u98 98) u110 110)⟩,⟨(R u91 Z1428 91),Z2870,Z5779,(R Z7376 u77 77)⟩,⟨(R u37 Z1959 37),Z3158,Z6572,(R (R Z7530 u82 82) u98 98)⟩,⟨Z2406,Z3575,(R Z7128 u98 98),Z7773⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z7837 u110 110),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z2469,Z3665,(R Z7161 u110 110)⟩,⟨Z1148,(R u101 Z2729 101),(R Z5313 u86 86),(R Z7284 u74 74)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2906,Z6138,(R (R (R Z7417 u80 80) u85 85) u110 110)⟩,⟨Z2032,Z3277,Z6710,(R Z7564 u82 82)⟩⟩,⟨⟨(R (R Z481 u2 2) u14 14),(R (R Z2591 u82 82) u98 98),Z3756,(R (R Z7186 u74 74) u77 77)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z2784,Z5384,(R (R Z7304 u77 77) u80 80)⟩,⟨(R u4 Z1825 4),(R u121 Z2945 121),(R Z6264 u77 77),(R Z7456 u80 80)⟩,⟨(R u108 Z2198 108),Z3386,(R (R Z7058 u77 77) u98 98),(R (R Z7621 u85 85) u110 110)⟩⟩,⟨⟨Z768,Z2650,Z3859,(R (R Z7211 u74 74) u82 82)⟩,⟨(R u91 Z1388 91),Z2853,(R Z5500 u86 86),(R (R Z7360 u77 77) u98 98)⟩,⟨(R u37 Z1888 37),(R Z3076 u44 44),(R Z6366 u82 82),(R Z7480 u80 80)⟩,⟨(R u101 Z2313 101),Z3488,(R Z7078 u80 80),(R (R Z7757 u98 98) u110 110)⟩⟩,⟨⟨(R u27 Z941 27),Z2666,Z4951,(R (R Z7256 u74 74) u98 98)⟩,⟨(R Z1469 u30 30),Z2888,Z5803,(R Z7389 u77 77)⟩,⟨(R u37 Z1970 37),(R u94 Z3202 94),(R Z6606 u110 110),(R Z7535 u82 82)⟩,⟨Z2429,Z3613,(R Z7133 u98 98),Z7789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z7806 u110 110),(R u1 Z16 1),(R u1 Z16 1)⟩,Z2438,Z3635,(R Z7139 u110 110)⟩,⟨(R u4 Z992 4),Z2673,Z5024,(R Z7264 u74 74)⟩,⟨(R u27 Z1566 27),(R u88 Z2895 88),Z5850,(R (R (R Z7401 u80 80) u82 82) u98 98)⟩,⟨(R u101 Z1985 101),Z3258,Z6618,(R Z7544 u82 82)⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),Z7843,(R (R (R Z349 u67 67) u69 69) u72 72),(R (R (R Z349 u67 67) u69 69) u72 72)⟩,(R (R Z2537 u81 81) u97 97),Z3690,Z7167⟩,⟨(R u88 Z1184 88),Z2755,(R Z5323 u86 86),(R Z7289 u74 74)⟩,⟨(R Z1737 u2 2),(R u121 Z2933 121),Z6158,(R (R Z7422 u80 80) u85 85)⟩,⟨(R (R Z2060 u72 72) u102 102),Z3311,(R (R Z7043 u74 74) u98 98),(R (R Z7596 u85 85) u98 98)⟩⟩,⟨⟨(R u4 Z582 4),Z2606,Z3813,(R (R Z7193 u74 74) u80 80)⟩,⟨(R (R Z1357 u74 74) u82 82),Z2806,Z5407,(R (R Z7312 u77 77) u82 82)⟩,⟨(R u108 Z1849 108),(R u121 Z2973 121),(R (R Z6310 u80 80) u98 98),(R Z7463 u80 80)⟩,⟨(R u108 Z2260 108),Z3417,(R Z7064 u77 77),(R Z7737 u98 98)⟩⟩,⟨⟨Z784,Z2655,Z3886,(R (R Z7219 u74 74) u85 85)⟩,⟨(R u27 Z1398 27),Z2859,Z5735,(R Z7367 u77 77)⟩,⟨(R u37 Z1906 37),(R u121 Z3132 121),(R Z6434 u85 85),(R Z7486 u80 80)⟩,⟨(R Z2352 u14 14),Z3521,(R Z7087 u82 82),(R Z7764 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z7810,(R u1 Z101 1),(R u1 Z101 1)⟩,Z2445,Z3642,(R Z7146 u110 110)⟩,⟨(R u88 Z1022 88),Z2683,Z5048,(R Z7269 u74 74)⟩,⟨(R u91 Z1596 91),Z2899,Z5863,(R (R Z7406 u80 80) u82 82)⟩,⟨(R u101 Z1995 101),Z3263,Z6626,(R (R Z7554 u82 82) u110 110)⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z2557,Z3745,(R (R (R Z7173 u74 74) u77 77) u80 80)⟩,⟨(R u88 (R (R Z1248 u72 72) u86 86) 88),Z2775,Z5346,(R (R (R Z7294 u77 77) u80 80) u85 85)⟩,⟨(R Z1812 u97 97),(R u121 Z2938 121),(R Z6202 u74 74),(R (R Z7448 u80 80) u98 98)⟩,⟨(R (R Z2112 u73 73) u97 97),Z3321,(R Z7048 u74 74),(R (R Z7606 u85 85) u110 110)⟩⟩,⟨⟨(R Z643 u14 14),Z2642,Z3820,(R (R Z7198 u74 74) u80 80)⟩,⟨(R u91 Z1380 91),Z2824,Z5413,(R (R Z7324 u77 77) u85 85)⟩,⟨(R (R Z1867 u68 68) u98 98),(R u57 (R u27 Z3003 27) 57),(R (R Z6326 u80 80) u110 110),(R Z7467 u80 80)⟩,⟨(R u108 Z2269 108),Z3445,(R (R Z7068 u80 80) u82 82),(R Z7744 u98 98)⟩⟩,⟨⟨(R Z800 u14 14),Z2659,Z4931,(R (R Z7226 u74 74) u85 85)⟩,⟨(R u91 Z1424 91),Z2864,Z5775,(R Z7373 u77 77)⟩,⟨(R u37 Z1911 37),(R u121 Z3143 121),(R Z6558 u98 98),(R (R Z7526 u82 82) u98 98)⟩,⟨Z2382,Z3539,(R (R Z7097 u85 85) u98 98),(R Z7770 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u8 (R u4 Z158 4) 8),(R Z7834 u110 110),(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,Z2455,Z3651,(R Z7158 u110 110)⟩,⟨Z1065,(R u37 Z2703 37),Z5055,(R (R Z7281 u74 74) u110 110)⟩,⟨(R (R Z1628 u24 24) u30 30),(R u88 Z2903 88),(R Z6110 u80 80),(R (R (R Z7413 u80 80) u85 85) u98 98)⟩,⟨(R u101 Z1999 101),Z3270,Z6694,(R Z7561 u82 82)⟩⟩,⟨⟨Z462,(R Z2588 u98 98),Z3750,(R (R Z7180 u74 74) u77 77)⟩,⟨(R u88 (R Z1252 u72 72) 88),Z2779,Z5377,(R (R (R Z7301 u77 77) u80 80) u110 110)⟩,⟨Z1818,(R u121 Z2942 121),(R (R Z6234 u77 77) u80 80),(R (R Z7452 u80 80) u98 98)⟩,⟨Z2137,Z3351,(R Z7052 u74 74),(R Z7611 u85 85)⟩⟩,⟨⟨Z728,Z2647,Z3830,(R (R Z7207 u74 74) u82 82)⟩,⟨(R u91 Z1384 91),Z2831,(R Z5489 u86 86),(R (R Z7353 u77 77) u98 98)⟩,⟨(R u37 Z1880 37),(R u121 (R u91 Z3040 91) 121),(R Z6340 u80 80),(R (R Z7477 u80 80) u110 110)⟩,⟨(R u37 Z2278 37),Z3469,(R Z7074 u80 80),(R (R Z7754 u98 98) u110 110)⟩⟩,⟨⟨Z901,Z2663,Z4947,(R (R Z7252 u74 74) u98 98)⟩,⟨(R u91 Z1429 91),Z2871,Z5780,(R (R Z7384 u77 77) u110 110)⟩,⟨(R u37 Z1960 37),Z3172,Z6586,(R Z7531 u82 82)⟩,⟨Z2412,Z3591,(R Z7129 u98 98),Z7774⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R Z7838 u110 110),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,(R u108 Z2478 108),Z3666,Z7163⟩,⟨Z1164,(R u101 Z2732 101),(R Z5316 u86 86),(R Z7285 u74 74)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u57 Z2929 57),(R Z6145 u110 110),(R (R Z7418 u80 80) u85 85)⟩,⟨Z2045,Z3278,(R (R Z7037 u74 74) u77 77),(R Z7566 u82 82)⟩⟩,⟨⟨(R (R Z485 u2 2) u14 14),(R (R Z2592 u82 82) u98 98),Z3757,(R (R Z7187 u74 74) u77 77)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z2802 u86 86) u102 102),Z5397,(R (R Z7305 u77 77) u80 80)⟩,⟨(R u4 Z1828 4),(R u57 Z2949 57),(R Z6278 u77 77),(R Z7457 u80 80)⟩,⟨(R u108 Z2201 108),Z3390,(R Z7059 u77 77),(R Z7625 u85 85)⟩⟩,⟨⟨Z770,Z2651,Z3861,(R (R Z7212 u74 74) u82 82)⟩,⟨(R u91 Z1390 91),Z2854,(R Z5502 u86 86),(R (R Z7361 u77 77) u98 98)⟩,⟨(R u101 Z1895 101),(R u108 Z3095 108),(R Z6370 u82 82),(R Z7481 u80 80)⟩,⟨(R u101 Z2316 101),Z3491,(R Z7079 u80 80),(R Z7759 u98 98)⟩⟩,⟨⟨(R u91 Z967 91),Z2667,(R Z4960 u86 86),(R Z7257 u74 74)⟩,⟨(R (R Z1499 u77 77) u85 85),(R u88 Z2889 88),Z5804,(R Z7390 u77 77)⟩,⟨(R u37 Z1971 37),(R Z3205 u110 110),(R Z6607 u110 110),(R (R Z7540 u82 82) u110 110)⟩,⟨Z2431,Z3615,(R Z7134 u98 98),Z7791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z7807 u110 110),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z2439,Z3637,Z7140⟩,⟨(R u4 Z1003 4),Z2674,Z5025,(R (R Z7266 u74 74) u110 110)⟩,⟨(R u27 Z1571 27),Z2896,Z5853,(R (R Z7402 u80 80) u82 82)⟩,⟨(R u101 Z1986 101),Z3259,Z6620,(R Z7545 u82 82)⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z7844,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,Z2541,Z3691,Z7168⟩,⟨(R Z1200 u85 85),Z2760,(R Z5324 u86 86),(R Z7290 u74 74)⟩,⟨Z1765,(R u121 Z2934 121),(R (R Z6174 u74 74) u80 80),(R (R Z7444 u80 80) u98 98)⟩,⟨(R (R Z2061 u72 72) u102 102),Z3312,(R Z7044 u74 74),(R Z7597 u85 85)⟩⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u80 80),Z2623,Z3814,(R (R Z7194 u74 74) u80 80)⟩,⟨(R u27 Z1377 27),Z2811,Z5408,(R (R Z7316 u77 77) u82 82)⟩,⟨Z1850,(R u121 Z2974 121),(R Z6314 u80 80),(R Z7464 u80 80)⟩,⟨(R u108 Z2263 108),Z3420,(R Z7065 u77 77),(R Z7738 u98 98)⟩⟩,⟨⟨(R u8 Z785 8),Z2656,Z4227,(R (R (R Z7221 u74 74) u85 85) u110 110)⟩,⟨(R u27 Z1403 27),Z2860,Z5736,(R Z7369 u77 77)⟩,⟨(R u37 Z1907 37),(R u121 Z3136 121),(R Z6534 u98 98),(R Z7487 u80 80)⟩,⟨(R Z2353 u14 14),Z3522,(R (R Z7089 u82 82) u110 110),(R Z7766 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z7811,(R u1 Z103 1),(R u1 Z103 1)⟩,Z2449,Z3644,Z7147⟩,⟨(R u88 Z1033 88),Z2684,Z5051,(R Z7270 u74 74)⟩,⟨(R u91 Z1597 91),(R u88 Z2900 88),Z5865,(R (R Z7407 u80 80) u82 82)⟩,⟨(R u101 Z1996 101),Z3264,(R Z6658 u110 110),(R (R Z7555 u82 82) u110 110)⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z2560,Z3746,(R (R (R Z7174 u74 74) u77 77) u82 82)⟩,⟨(R u88 (R Z1249 u86 86) 88),Z2776,Z5357,(R (R (R Z7297 u77 77) u80 80) u98 98)⟩,⟨(R (R Z1813 u67 67) u97 97),(R u121 Z2939 121),(R Z6204 u74 74),(R (R Z7449 u80 80) u98 98)⟩,⟨Z2117,Z3323,(R Z7049 u74 74),(R Z7607 u85 85)⟩⟩,⟨⟨Z724,Z2644,Z3822,(R (R Z7199 u74 74) u80 80)⟩,⟨(R u91 Z1381 91),Z2827,Z5414,(R (R (R Z7326 u77 77) u85 85) u110 110)⟩,⟨(R u37 Z1873 37),(R u57 (R u27 Z3012 27) 57),(R (R Z6328 u80 80) u110 110),(R (R Z7474 u80 80) u110 110)⟩,⟨(R u108 Z2272 108),Z3446,(R (R Z7069 u80 80) u85 85),(R Z7745 u98 98)⟩⟩,⟨⟨(R u1 Z836 1),Z2660,Z4938,(R (R Z7248 u74 74) u98 98)⟩,⟨(R u91 Z1425 91),Z2865,Z5776,(R Z7374 u77 77)⟩,⟨(R u37 Z1913 37),(R u121 Z3149 121),(R Z6562 u98 98),(R (R Z7527 u82 82) u98 98)⟩,⟨Z2389,Z3564,(R Z7099 u85 85),Z7771⟩⟩⟩,⟨⟨⟨⟨(R u4 (R Z165 u2 2) 4),(R Z7835 u110 110),(R u4 (R Z165 u2 2) 4),(R u4 (R Z165 u2 2) 4)⟩,(R u108 Z2466 108),Z3661,(R Z7159 u110 110)⟩,⟨Z1067,(R u37 Z2710 37),Z5292,(R (R Z7282 u74 74) u110 110)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R u88 Z2904 88),(R Z6130 u98 98),(R (R Z7414 u80 80) u85 85)⟩,⟨(R u101 Z2000 101),Z3271,Z6698,(R Z7562 u82 82)⟩⟩,⟨⟨Z475,(R Z2589 u82 82),Z3752,(R (R Z7184 u74 74) u77 77)⟩,⟨(R u88 (R (R Z1253 u72 72) u86 86) 88),Z2780,Z5378,(R (R Z7302 u77 77) u80 80)⟩,⟨Z1821,(R u121 Z2943 121),(R (R Z6236 u77 77) u80 80),(R Z7453 u80 80)⟩,⟨(R (R (R Z2168 u74 74) u98 98) u110 110),Z3359,(R (R Z7053 u77 77) u80 80),(R (R Z7618 u85 85) u110 110)⟩⟩,⟨⟨Z733,Z2648,Z3835,(R (R (R Z7209 u74 74) u82 82) u110 110)⟩,⟨(R u91 Z1385 91),Z2837,(R Z5494 u86 86),(R (R Z7354 u77 77) u98 98)⟩,⟨(R u37 Z1882 37),(R u121 (R u91 Z3041 91) 121),(R Z6342 u80 80),(R (R Z7478 u80 80) u110 110)⟩,⟨(R u37 Z2285 37),Z3470,(R (R Z7076 u80 80) u110 110),(R (R Z7755 u98 98) u110 110)⟩⟩,⟨⟨(R Z906 u2 2),Z2664,Z4948,(R (R Z7253 u74 74) u98 98)⟩,⟨Z1461,Z2886,Z5783,(R (R Z7386 u77 77) u110 110)⟩,⟨(R u37 Z1961 37),(R u94 Z3193 94),Z6590,(R (R Z7533 u82 82) u110 110)⟩,⟨Z2415,Z3594,(R (R Z7131 u98 98) u110 110),Z7775⟩⟩⟩,⟨⟨⟨⟨Z300,(R Z7839 u110 110),Z300,Z300⟩,(R (R Z2485 u80 80) u110 110),Z3668,Z7164⟩,⟨(R Z1169 u24 24),(R u101 Z2734 101),(R Z5320 u86 86),(R Z7286 u74 74)⟩,⟨Z1733,(R u121 Z2930 121),(R Z6146 u110 110),(R (R Z7419 u80 80) u85 85)⟩,⟨Z2054,Z3279,(R (R Z7038 u74 74) u80 80),(R (R Z7589 u85 85) u98 98)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z2593 u82 82) u98 98),Z3793,(R (R (R Z7188 u74 74) u80 80) u82 82)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z2803 u86 86) u102 102),Z5403,(R (R Z7306 u77 77) u80 80)⟩,⟨(R u4 Z1831 4),(R u57 Z2950 57),(R (R Z6294 u80 80) u82 82),(R Z7458 u80 80)⟩,⟨(R u108 Z2205 108),Z3395,(R Z7060 u77 77),(R Z7629 u85 85)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z2652,Z3866,(R (R Z7213 u74 74) u82 82)⟩,⟨(R u91 Z1391 91),Z2855,Z5639,(R Z7362 u77 77)⟩,⟨(R u101 Z1896 101),(R u108 Z3097 108),(R Z6390 u82 82),(R Z7482 u80 80)⟩,⟨(R (R Z2325 u77 77) u110 110),Z3495,(R Z7080 u80 80),(R Z7760 u98 98)⟩⟩,⟨⟨(R u91 Z971 91),Z2670,(R Z4965 u86 86),(R Z7260 u74 74)⟩,⟨(R u94 (R u78 Z1538 78) 94),Z2890,Z5847,(R Z7392 u77 77)⟩,⟨(R u37 Z1972 37),Z3219,(R Z6608 u110 110),(R Z7541 u82 82)⟩,⟨Z2433,Z3620,(R Z7135 u98 98),(R Z7803 u110 110)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14333 ok14333)
