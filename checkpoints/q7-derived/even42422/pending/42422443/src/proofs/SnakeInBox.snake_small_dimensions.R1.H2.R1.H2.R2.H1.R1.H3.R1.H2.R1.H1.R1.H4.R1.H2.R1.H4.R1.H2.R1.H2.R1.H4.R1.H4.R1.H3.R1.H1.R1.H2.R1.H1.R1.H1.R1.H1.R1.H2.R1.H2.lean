import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s29607 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293455) (lf 57349) (lf 57349)) (node (lf 1384489) (lf 10469900316) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 16577511494) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731139051561) (lf 140746078945306) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1278084) (lf 3342673) (lf 1278084) (lf 1278084)) (node (lf 130304007577765) (lf 17046683760) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609976533143) (lf 738665111048454152) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129856946225) (lf 972867685371740196) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88520954929301) (lf 13087801408) (lf 88520954929301) (lf 88520954929301)) (node (lf 1098979476296319140) (lf 1144000075715706908) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103053766813) (lf 6272631653468280750094) (lf 139103053766813) (lf 139103053766813)) (node (lf 2089207) (lf 13288210502) (lf 2089207) (lf 2089207))) (node (node (lf 53330676293657) (lf 1008913531397734458) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362444829) (lf 1135012667536048192) (lf 4362444829) (lf 4362444829)) (node (lf 1013431976714764448) (lf 122055723565076) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 140204578824415))) (node (node (node (lf 1597603) (lf 3178785) (lf 1597603) (lf 1597603)) (node (lf 128104447402121) (lf 11275206696) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906121) (lf 16577822828) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117020816129425576) (lf 96767761055776) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5570207763) (lf 3490145) (lf 5570207763) (lf 5570207763)) (node (lf 131404458762415) (lf 9150539907251877609496) (lf 131404458762415) (lf 131404458762415)) (node (lf 53332287332425) (lf 8707655911099364409352) (lf 53332287332425) (lf 53332287332425)) (node (lf 70926083956785) (lf 118758665027626) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 7969822186296669536392) (lf 1008913529116033048) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1466519) (lf 8265042151815214858270) (lf 1466519) (lf 1466519)) (node (lf 1576312652513853470) (lf 108861181181966) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 136904835801273) (lf 122060286967896) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1008911880453079196) (lf 109964249923656) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8523341871) (lf 1035953266137808996) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280612) (lf 8707836061681529323540) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70927023611969))) (node (node (node (lf 4764803079) (lf 3244331) (lf 4764803079) (lf 4764803079)) (node (lf 32438747504683) (lf 125356405981236) (lf 32438747504683) (lf 32438747504683)) (node (lf 1513271053890756680) (lf 1071986465699643500) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129722662957) (lf 990879885126402080) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 117108525670547) (lf 3342703) (lf 117108525670547) (lf 117108525670547)) (node (lf 62125695688745) (lf 6641602571436743295004) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311441666201) (lf 990866690986868744) (lf 119311441666201) (lf 119311441666201)) (node (lf 2023603) (lf 1062942977796210730) (lf 2023603) (lf 2023603))) (node (node (lf 2214830101) (lf 1035935127954047016) (lf 2214830101) (lf 2214830101)) (node (lf 8120639513) (lf 900812291967615016) (lf 8120639513) (lf 8120639513)) (node (lf 1843297) (lf 9445732842930482954254) (lf 1843297) (lf 1843297)) (node (lf 16846250171) (lf 140753058660456) (lf 16846250171) (lf 16846250171))) (node (node (lf 88255274414894044227608610) (lf 1035953271707844708) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8657575969) (lf 16577101844) (lf 8657575969) (lf 8657575969)) (node (lf 61029942616135) (lf 1071946878649925658) (lf 61029942616135) (lf 61029942616135)) (lf 141304358969569))) (node (node (node (lf 9740205143286557491204) (lf 3309885) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3288703019) (lf 139650862661696) (lf 3288703019) (lf 3288703019)) (node (lf 121510599237781) (lf 9127018504) (lf 121510599237781) (lf 121510599237781)) (node (lf 1648386740367253606) (lf 7969786163542802956324) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 10268893331) (lf 3416479) (lf 10268893331) (lf 10268893331)) (node (lf 97318457409704) (lf 837755300114546716) (lf 97318457409704) (lf 97318457409704)) (node (lf 9150593986187843141784) (lf 666610815545278478) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 7852564533) (lf 140749300564016) (lf 7852564533) (lf 7852564533))) (node (node (lf 105014166282383) (lf 107214061568046) (lf 105014166282383) (lf 105014166282383)) (node (lf 137451705688242) (lf 8265006131814288850990) (lf 137451705688242) (lf 137451705688242)) (node (lf 53332287299617) (lf 7305676346494193844244) (lf 53332287299617) (lf 53332287299617)) (node (lf 1153060609606975724) (lf 1071975465952673872) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 8412490009117514285188) (lf 102264782405656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 135800424103968) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 15570108442) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227907)))) (node (node (node (node (lf 286727) (lf 3227925) (lf 286727) (lf 286727)) (node (lf 57727649128485) (lf 92369580261406) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874311) (lf 2023504) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500509225) (lf 1071978764487606298) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1171471) (lf 3490135) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 7379454317788934766616) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061472918) (lf 8781388844198808289288) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926084202577) (lf 1071946878650286116) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 119307280507017) (lf 15033983072) (lf 119307280507017) (lf 119307280507017)) (node (lf 516153) (lf 7379454321087469649950) (lf 516153) (lf 516153)) (node (lf 139103053717661) (lf 738668409583337486) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926621024345) (lf 127556637229126) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10625756967207516225560) (lf 1144021520219095098) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8389042205) (lf 9150548940839411433544) (lf 8389042205) (lf 8389042205)) (node (lf 15504023779) (lf 140747421515796) (lf 15504023779) (lf 15504023779)) (lf 9445881518900173848766))) (node (node (node (lf 2483101701) (lf 3293473) (lf 2483101701) (lf 2483101701)) (node (lf 128104447385737) (lf 102266124582956) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044953874296258696) (lf 990900781685899334) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040960235) (lf 8781442900588476366880) (lf 16040960235) (lf 16040960235))) (node (node (lf 29138736029715) (lf 3457381) (lf 29138736029715) (lf 29138736029715)) (node (lf 131404458746027) (lf 6862900449926877265948) (lf 131404458746027) (lf 131404458746027)) (node (lf 66526426865689) (lf 118756383326216) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007733) (lf 129753781469226) (lf 1007733) (lf 1007733))) (node (node (lf 10404224882845128286226) (lf 900827138327379996) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1368215) (lf 1144001175227334686) (lf 1368215) (lf 1368215)) (node (lf 123710025195679) (lf 122055320911886) (lf 123710025195679) (lf 123710025195679)) (node (lf 9187586568371679461560) (lf 140751984918616) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2885984291) (lf 1008922877850550356) (lf 2885984291) (lf 2885984291)) (node (lf 12953575583) (lf 1144052852273938544) (lf 12953575583) (lf 12953575583)) (node (lf 128108474425509) (lf 8707908119275567382548) (lf 128108474425509) (lf 128108474425509)) (lf 70926889525345))) (node (node (node (lf 11208302727) (lf 3178801) (lf 11208302727) (lf 11208302727)) (node (lf 1342104577880981547) (lf 116560715481146) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14295916691) (lf 6493893499862860808200) (lf 14295916691) (lf 14295916691)) (node (lf 139104127639725) (lf 1153009474127659040) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516071190661) (lf 3391859) (lf 99516071190661) (lf 99516071190661)) (node (lf 62126769446953) (lf 6862972507520915324956) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709622493337) (lf 1152996279988125704) (lf 123709622493337) (lf 123709622493337)) (node (lf 1859795) (lf 9445777894319919530026) (lf 1859795) (lf 1859795))) (node (node (lf 10805813397) (lf 1144021519011135528) (lf 10805813397) (lf 10805813397)) (node (lf 16711622837) (lf 1026913081534218280) (lf 16711622837) (lf 16711622837)) (node (lf 53332690018385) (lf 81369229377556) (lf 53332690018385) (lf 53332690018385)) (node (lf 8658067565) (lf 972886377069412422) (lf 8658067565) (lf 8658067565))) (node (node (lf 88255274414894044227608580) (lf 126456924340326) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115691323553) (lf 1071955127537877012) (lf 106115691323553) (lf 106115691323553)) (node (lf 108203214782563847118569510) (lf 1062942977795899418) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 141304224751809))) (node (node (node (lf 9740205152083657170948) (lf 3547567) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 7315234859) (lf 123159530176596) (lf 7315234859) (lf 7315234859)) (node (lf 1098997070630109332) (lf 1062924286098096136) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140203773485287) (lf 8781442902787499622436) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10671546515) (lf 3441023) (lf 10671546515) (lf 10671546515)) (node (lf 434227) (lf 8486403079600620503068) (lf 434227) (lf 434227)) (node (lf 16846135515) (lf 9529671694) (lf 16846135515) (lf 16846135515)) (node (lf 16712114357) (lf 972874282441506864) (lf 16712114357) (lf 16712114357))) (node (node (lf 122608365592719) (lf 878304193998700596) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362559533) (lf 7896107282434980642868) (lf 4362559533) (lf 4362559533)) (node (lf 106390194929471083827036192) (lf 9445498659048394145812) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1153060609204256988) (lf 1044957166320730192) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1368103) (lf 10201464856) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 98417297195044) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 108857020432410) (lf 66527500755045) (lf 66527500755045)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678582308) (lf 123155906297886) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57729259986953) (lf 16577691740) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 90170691190816) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1215997190170861574) (lf 3162463) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 61027123585067) (lf 8264979098121896673304) (lf 61027123585067) (lf 61027123585067)) (node (lf 66526426882133) (lf 8560054936911655288840) (lf 66526426882133) (lf 66526426882133)) (node (lf 62129722695761) (lf 8707863092075386617892) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 119307280490633) (lf 16644595832) (lf 119307280490633) (lf 119307280490633)) (node (lf 93696104730989123072213014) (lf 7084324430306089467934) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1135028616763703452) (lf 7305676343195658960910) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 113643491687329514818043960) (lf 14496235600) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 123705863954589) (lf 1008913531800387648) (lf 123705863954589) (lf 123705863954589)) (node (lf 1564735) (lf 9150611991234194735176) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 9445624759837960749076) (lf 15504007331) (lf 15504007331)) (lf 70927023841393))) (node (node (node (lf 11074084997) (lf 3227941) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160329) (lf 98967723868206) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925315) (lf 130853897093200) (lf 1925315) (lf 1925315)) (node (lf 16040943843) (lf 120957017227296) (lf 16040943843) (lf 16040943843))) (node (node (lf 83418980732527781374738436) (lf 3424615) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7010555477762724118670) (lf 6862945485923151052828) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 66526426767385) (lf 129751499767816) (lf 66526426767385) (lf 66526426767385)) (node (lf 111830139851395718072385586) (lf 8117459198623085019178) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1270046982769172498) (lf 107212987826206) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1515577) (lf 810740299420041256) (lf 1515577) (lf 1515577)) (node (lf 140202699612375) (lf 140747018862606) (lf 140202699612375) (lf 140202699612375)) (node (lf 8523833403) (lf 130856648556636) (lf 8523833403) (lf 8523833403))) (node (node (lf 11476983971) (lf 1144030866671910996) (lf 11476983971) (lf 11476983971)) (node (lf 17114325179) (lf 16577003528) (lf 17114325179) (lf 17114325179)) (node (lf 134705812644005) (lf 10737680410) (lf 134705812644005) (lf 134705812644005)) (lf 70926621089857))) (node (node (node (lf 13355835527) (lf 3309873) (lf 13355835527) (lf 13355835527)) (node (lf 129204361732267) (lf 136351925076026) (lf 129204361732267) (lf 129204361732267)) (node (lf 8043744303020015894674) (lf 8707502788712033533960) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 138554371817644) (lf 93469494558756) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 6641530511650192507012) (lf 3424633) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11216124835161333678120) (lf 783712104586002460) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 136904298930377) (lf 8560289124092278980616) (lf 136904298930377) (lf 136904298930377)) (node (lf 8389599349) (lf 108863462883376) (lf 8389599349) (lf 8389599349))) (node (node (lf 120957017759892) (lf 1116999921515298860) (lf 120957017759892) (lf 120957017759892)) (node (lf 12416524441) (lf 1144006672785473576) (lf 12416524441) (lf 12416524441)) (node (lf 53332689952801) (lf 87970862596116) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224768237) (lf 8191345269503022563398) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 95119098552453) (lf 138551552344176) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197695665) (lf 12013142042) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777063) (lf 990888681219162138) (lf 131407277777063) (lf 131407277777063)) (lf 1157564759124410560))) (node (node (node (lf 756688309476966532) (lf 3260743) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7315234853) (lf 14362214486) (lf 7315234853) (lf 7315234853)) (node (lf 52232775721031) (lf 7305631303900850290696) (lf 52232775721031) (lf 52232775721031)) (node (lf 139654017663206) (lf 120957285662756) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14429642887) (lf 13087473688) (lf 14429642887) (lf 14429642887)) (node (lf 1532083) (lf 9150539909450900865052) (lf 1532083) (lf 1532083)) (node (lf 1810525) (lf 6272613639069771235342) (lf 1810525) (lf 1810525)) (node (lf 16443547861) (lf 1062946276331094064) (lf 16443547861) (lf 16443547861))) (node (node (lf 999903581619609742) (lf 1008913530995081268) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 3959857181) (lf 864793390553235514) (lf 3959857181) (lf 3959857181)) (node (lf 123710025212065) (lf 7969786154746709934100) (lf 123710025212065) (lf 123710025212065)) (node (lf 115457138711704186634616894) (lf 8191345279398627213400) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11745435815) (lf 98966515908636) (lf 11745435815) (lf 11745435815)) (node (lf 1468220762355195910) (lf 98417699848234) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 62129454243881) (lf 1062958370958917658) (lf 62129454243881) (lf 62129454243881)) (lf 3227913)))) (node (node (node (node (lf 1335431) (lf 3277083) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 102265856147496) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745161) (lf 16577790056) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835899561) (lf 6494019613846566944800) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 95668115988614) (lf 3318163) (lf 95668115988614) (lf 95668115988614)) (node (lf 131403519221931) (lf 900803495874592792) (lf 131403519221931) (lf 131403519221931)) (node (lf 53332287348761) (lf 792708306576998408) (lf 53332287348761) (lf 53332287348761)) (node (lf 62129722499121) (lf 792726998274670634) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 119309428007049) (lf 878297595049787416) (lf 119309428007049) (lf 119309428007049)) (node (lf 1515671) (lf 7379535385880762466334) (lf 1515671) (lf 1515671)) (node (lf 53332690001951) (lf 7305703364793423233038) (lf 53332690001951) (lf 53332690001951)) (node (lf 136905641238713) (lf 15838576720) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 123708011454621) (lf 1116999922857476160) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523358271) (lf 9150548947436481200212) (lf 8523358271) (lf 8523358271)) (node (lf 59930162520101) (lf 1044916484390387732) (lf 59930162520101) (lf 59930162520101)) (lf 70927023808609))) (node (node (node (lf 1105927) (lf 3424553) (lf 1105927) (lf 1105927)) (node (lf 8560118005452542083208) (lf 11677859886) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 893009) (lf 1071977669606621276) (lf 893009) (lf 893009)) (node (lf 16846250155) (lf 130852622024736) (lf 16846250155) (lf 16846250155))) (node (node (lf 86321931657363) (lf 3244399) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781505959783715618958) (lf 8264898035527627112476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 136903762043093) (lf 7969885227341442498568) (lf 136903762043093) (lf 136903762043093)) (node (lf 2007251) (lf 972870983906623530) (lf 2007251) (lf 2007251))) (node (node (lf 51129505521691) (lf 878307491728326696) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543145) (lf 7896107275837910876200) (lf 4362543145) (lf 4362543145)) (node (lf 1008928926708973726) (lf 1044913185855504398) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 16980598971) (lf 130856782774366) (lf 16980598971) (lf 16980598971))) (node (node (lf 29140078370853) (lf 123158389456992) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 1071955126732570632) (lf 1581121) (lf 1581121)) (node (lf 1099005867797004452) (lf 11006148634) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 116061638501487749844697152))) (node (node (node (lf 1122313) (lf 3408183) (lf 1122313) (lf 1122313)) (node (lf 1053944578930204834) (lf 123158187999296) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 121510599237843) (lf 8559955857719852957704) (lf 121510599237843) (lf 121510599237843)) (node (lf 69826572574823) (lf 9445498667844487168036) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7822230220957683957892) (lf 3539321) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783081) (lf 7084387479601361141788) (lf 106114751783081) (lf 106114751783081)) (node (lf 9150593986187843240136) (lf 9445795890026731372552) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 8389566565) (lf 122057602613296) (lf 8389566565) (lf 8389566565))) (node (node (lf 52229017165839) (lf 878307492130979886) (lf 52229017165839) (lf 52229017165839)) (node (lf 3959775259) (lf 7084387488397454164012) (lf 3959775259) (lf 3959775259)) (node (lf 53332555800609) (lf 90169885884436) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304224719069) (lf 990910671452045392) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 125906229502117) (lf 1144052856904466556) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231119024) (lf 806234503990509600) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407143297191) (lf 655386) (lf 131407143297191) (lf 131407143297191)) (lf 1157563659344150720))) (node (node (node (lf 900812294652502150) (lf 3211601) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11611234469) (lf 15301738596) (lf 11611234469) (lf 11611234469)) (node (lf 122610110881991) (lf 8781370829800298774536) (lf 122610110881991) (lf 122610110881991)) (node (lf 1144045712696983726) (lf 130852890460196) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 48930482233365) (lf 13087637548) (lf 48930482233365) (lf 48930482233365)) (node (lf 3557072917) (lf 9371954881531346681884) (lf 3557072917) (lf 3557072917)) (node (lf 68725718556701) (lf 8191075022739054264334) (lf 68725718556701) (lf 68725718556701)) (node (lf 1040503) (lf 8781641067768174051376) (lf 1040503) (lf 1040503))) (node (node (lf 35736342749213) (lf 878307492936286266) (lf 35736342749213) (lf 35736342749213)) (node (lf 8389091357) (lf 8265096213702441074752) (lf 8389091357) (lf 8389091357)) (node (lf 141302345474265) (lf 108861583835156) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358985919) (lf 8560289170271767347292) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 11745419399) (lf 117658213859356) (lf 11745419399) (lf 11745419399)) (node (lf 127008023044231) (lf 16577331248) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129454227529) (lf 122052099571738) (lf 62129454227529) (lf 62129454227529)) (lf 3162383))))) (node (node (node (node (node (lf 155653) (lf 3326223) (lf 155653) (lf 155653)) (node (lf 22542605918217) (lf 136349911810076) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 655411) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642313) (lf 990910671452045338) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1409156) (lf 3391829) (lf 1409156) (lf 1409156)) (node (lf 15906250925) (lf 138555109113976) (lf 15906250925) (lf 15906250925)) (node (lf 9076798002144061571270) (lf 8117306057544056471560) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926084202601) (lf 990882084149657636) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 84122774184073) (lf 13423370312) (lf 84122774184073) (lf 84122774184073)) (node (lf 1098979476296319124) (lf 9298275991627431346204) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103322218709) (lf 6493992582353198022670) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023655) (lf 118760544075846) (lf 2023655) (lf 2023655))) (node (node (lf 10625612834976808796184) (lf 1035935129162006586) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8389140525) (lf 1144019866925006912) (lf 8389140525) (lf 8389140525)) (node (lf 1153045214564941984) (lf 127553281785876) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9445881521099734106334))) (node (node (node (lf 873787397950718084) (lf 3211553) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 97318121808009) (lf 138549740404776) (lf 97318121808009) (lf 97318121808009)) (node (lf 127557845983430) (lf 15972810803) (lf 127557845983430) (lf 127557845983430)) (node (lf 1049465172316979368) (lf 792721500716531744) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (node (lf 131403519221903) (lf 8265105198911463276568) (lf 131403519221903) (lf 131403519221903)) (node (lf 66526963769429) (lf 8781442887394336833544) (lf 66526963769429) (lf 66526963769429)) (node (lf 111225898279995991999184976) (lf 120957688315946) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 7969822190145161576584) (lf 107212585173016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564839) (lf 8412616104405159706654) (lf 1564839) (lf 1564839)) (node (lf 1576329145255452702) (lf 9530114062) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 9445854497302812360920) (lf 127557845188696) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1008911880453079192) (lf 1135017070347386952) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523341855) (lf 1117018059967430756) (lf 8523341855) (lf 8523341855)) (node (lf 13134568226422340206628) (lf 8707863083279293595668) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 70926889590897))) (node (node (node (lf 4764852231) (lf 3260715) (lf 4764852231) (lf 4764852231)) (node (lf 32438747488291) (lf 12080513076) (lf 32438747488291) (lf 32438747488291)) (node (lf 5839167571) (lf 1112519965682810988) (lf 5839167571) (lf 5839167571)) (node (lf 8389533805) (lf 999887084515360800) (lf 8389533805) (lf 8389533805))) (node (node (lf 86321931657349) (lf 3441009) (lf 86321931657349) (lf 86321931657349)) (node (lf 62126769446959) (lf 6862963500321660567580) (lf 62126769446959) (lf 62126769446959)) (node (lf 136903762043033) (lf 999873890375827464) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056419) (lf 1071950177185169450) (lf 2056419) (lf 2056419))) (node (node (lf 51129505521685) (lf 107213658914856) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953526453) (lf 9150485872852442087464) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051161) (lf 8707908115977032499214) (lf 53332690051161) (lf 53332690051161)) (node (lf 16846119099) (lf 130857722298476) (lf 16846119099) (lf 16846119099))) (node (node (lf 88255274378863047984037892) (lf 125357412712548) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 70922862534705) (lf 891811142442729492) (lf 70922862534705) (lf 70922862534705)) (node (lf 61029808365639) (lf 11408850970) (lf 61029808365639) (lf 61029808365639)) (lf 141304358969537))) (node (node (node (lf 9740205152082650513412) (lf 3350935) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59926672416811) (lf 125357748158536) (lf 59926672416811) (lf 59926672416811)) (node (lf 134705007206549) (lf 891787497707880456) (lf 134705007206549) (lf 134705007206549)) (node (lf 1648379043718676526) (lf 8117360116132747804708) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 10671562903) (lf 3539325) (lf 10671562903) (lf 10671562903)) (node (lf 105564995961004) (lf 9150422815860589019164) (lf 105564995961004) (lf 105564995961004)) (node (lf 9150593986187708924056) (lf 8707529813608332689422) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16980582645) (lf 8117459201921619902512) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606352326799) (lf 1116999921649516590) (lf 122606352326799) (lf 122606352326799)) (node (lf 137451504287914) (lf 864786793483468846) (lf 137451504287914) (lf 137451504287914)) (node (lf 70925010214945) (lf 765693305882492948) (lf 70925010214945) (lf 70925010214945)) (node (lf 1153060609606975708) (lf 999920069864292432) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8412526037914533249156) (lf 109961363914776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 1112507865954451488) (lf 1728707) (lf 1728707)) (node (lf 9076870067985174806694) (lf 15838576666) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260675)))) (node (node (node (node (lf 286739) (lf 3277077) (lf 286739) (lf 286739)) (node (lf 31338833158153) (lf 94568603549726) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453641) (lf 14496981080) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835916005) (lf 1062977062656868378) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 148436083138566) (lf 3539287) (lf 148436083138566) (lf 148436083138566)) (node (lf 26941189349391) (lf 6641602569237720039448) (lf 26941189349391) (lf 26941189349391)) (node (lf 9076798001593970114710) (lf 93467615510536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926084202545) (lf 1153011673150914596) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 88520954912905) (lf 15302418532) (lf 88520954912905) (lf 88520954912905)) (node (lf 466983) (lf 756691606333358110) (lf 466983) (lf 466983)) (node (lf 1135030266232520916) (lf 7969732108252646506510) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 113643749955258445950943320) (lf 129755660517446) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10625756967207516209176) (lf 900827140743299136) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 11658630516849915559964) (lf 9150593976835685220424) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 15772459235) (lf 891794095449096212) (lf 15772459235) (lf 15772459235)) (lf 9408965512754617893054))) (node (node (node (lf 2483200005) (lf 3326241) (lf 2483200005) (lf 2483200005)) (node (lf 101716705222793) (lf 105564659515436) (lf 101716705222793) (lf 101716705222793)) (node (lf 1044953874296258696) (lf 1062958375723958342) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906726115) (lf 108862389141536) (lf 15906726115) (lf 15906726115))) (node (node (lf 46732801155093) (lf 3539301) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403384971407) (lf 7822131141761518780444) (lf 131403384971407) (lf 131403384971407)) (node (lf 66526963769417) (lf 120955406614536) (lf 66526963769417) (lf 66526963769417)) (node (lf 958563) (lf 130853293113386) (lf 958563) (lf 958563))) (node (node (lf 1270031589472165906) (lf 107212853608476) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 2023591) (lf 6641602578033813061672) (lf 2023591) (lf 2023591)) (node (lf 140202833862871) (lf 127552879132686) (lf 140202833862871) (lf 140202833862871)) (node (lf 2056315) (lf 122060555403356) (lf 2056315) (lf 2056315))) (node (node (lf 11208532131) (lf 1035944475614822484) (lf 11208532131) (lf 11208532131)) (node (lf 17114341567) (lf 806232303356608520) (lf 17114341567) (lf 17114341567)) (node (lf 130307497681061) (lf 8781713109969049321492) (lf 130307497681061) (lf 130307497681061)) (lf 70926889525313))) (node (node (node (lf 13355786375) (lf 3211569) (lf 13355786375) (lf 13355786375)) (node (lf 1342104577746755618) (lf 123157785346106) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 14698602707) (lf 78074452492296) (lf 14698602707) (lf 14698602707)) (node (lf 139104127590573) (lf 8191327234213792120864) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108257235077) (lf 3252619) (lf 117108257235077) (lf 117108257235077)) (node (lf 11215908654132681343016) (lf 7084333436405832597532) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 136903762026697) (lf 8560262102494514708488) (lf 136903762026697) (lf 136903762026697)) (node (lf 1859763) (lf 8781713122063677227050) (lf 1859763) (lf 1859763))) (node (node (lf 121506840682645) (lf 878307491996762156) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953526441) (lf 9150611973642008690728) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329689) (lf 1044916484389945364) (lf 70925010329689) (lf 70925010329689)) (node (lf 8658067549) (lf 990900775847329862) (lf 8658067549) (lf 8658067549))) (node (node (lf 95119098552483) (lf 1117019164512288870) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197744817) (lf 135800692178970) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777123) (lf 11811553306) (lf 131407277777123) (lf 131407277777123)) (lf 141304224555201))) (node (node (node (lf 110511187370119) (lf 3162439) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288703013) (lf 14227996756) (lf 3288703013) (lf 3288703013)) (node (lf 1098999269653364884) (lf 1071931485487054856) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 131407411994799) (lf 108862657576996) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14429642899) (lf 3506559) (lf 14429642899) (lf 14429642899)) (node (lf 483379) (lf 900805694897848348) (lf 483379) (lf 483379)) (node (lf 14967070931) (lf 891790796242763790) (lf 14967070931) (lf 14967070931)) (node (lf 16980549861) (lf 990888681219424304) (lf 16980549861) (lf 16980549861))) (node (node (lf 855771900802154638) (lf 878307492533633076) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4362559517) (lf 1008905280094470196) (lf 4362559517) (lf 4362559517)) (node (lf 106390194929469984315408416) (lf 96766955749396) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 2089087) (lf 1062971565098647632) (lf 2089087) (lf 2089087))) (node (node (lf 3154452519) (lf 86871887822876) (lf 3154452519) (lf 3154452519)) (node (lf 47833655336967) (lf 12013879338) (lf 47833655336967) (lf 47833655336967)) (node (lf 57731273498665) (lf 990900775847247898) (lf 57731273498665) (lf 57731273498665)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 3162395) (lf 1335429) (lf 1335429)) (node (lf 89464347790445215167578120) (lf 10604118046) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 57730333810761) (lf 14899634270) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835915945) (lf 738678305187987488) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10604372102) (lf 3211615) (lf 10604372102) (lf 10604372102)) (node (lf 61026049810447) (lf 7896107267041817853976) (lf 61026049810447) (lf 61026049810447)) (node (lf 48934106603545) (lf 8707628889501600137224) (lf 48934106603545) (lf 48934106603545)) (node (lf 62129722695729) (lf 9445804912619148918820) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101715631349897) (lf 16913031292) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515699) (lf 7084360459103108497438) (lf 1515699) (lf 1515699)) (node (lf 1135030266232471708) (lf 765690007347609614) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 113643749955258445145505848) (lf 14764703824) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 106113677910169) (lf 1026927930309902400) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592315) (lf 9150620998433449492552) (lf 4362592315) (lf 4362592315)) (node (lf 15772442787) (lf 972858889278717972) (lf 15772442787) (lf 15772442787)) (lf 70927023841377))) (node (node (node (lf 1220741) (lf 3260709) (lf 1220741) (lf 1220741)) (node (lf 6789194545579406164104) (lf 102266258800686) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925339) (lf 1112516666074136668) (lf 1925339) (lf 1925339)) (node (lf 16846282987) (lf 122056528871456) (lf 16846282987) (lf 16846282987))) (node (node (lf 83418980840616371656237074) (lf 3539303) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8781505959783715651750) (lf 7084306414808068325404) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103972048137830297584074776) (lf 130851011411976) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023669) (lf 8191246174918057443370) (lf 2023669) (lf 2023669))) (node (node (lf 1286173) (lf 878297596123529256) (lf 1286173) (lf 1286173)) (node (lf 4362543157) (lf 7379535391378320605224) (lf 4362543157) (lf 4362543157)) (node (lf 122610245099679) (lf 8560181040999756775438) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114833147) (lf 140752253354076) (lf 17114833147) (lf 17114833147))) (node (node (lf 15235113123) (lf 1008923977362178134) (lf 15235113123) (lf 15235113123)) (node (lf 12819226783) (lf 891811141637423112) (lf 12819226783) (lf 12819226783)) (node (lf 134706081079461) (lf 87966299193370) (lf 134706081079461) (lf 134706081079461)) (lf 70926620958785))) (node (node (node (lf 13355901063) (lf 3326257) (lf 13355901063) (lf 13355901063)) (node (lf 837765199746654370) (lf 138550948364346) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1744981) (lf 6051198663690790535176) (lf 1744981) (lf 1744981)) (node (lf 1135037413930598572) (lf 7305676355290286866468) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7822122132367603810436) (lf 3449251) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11216124835161333661736) (lf 6862999529118679597084) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 123709622395033) (lf 8707863076682223829000) (lf 123709622395033) (lf 123709622395033)) (node (lf 8121131109) (lf 11811815472) (lf 8121131109) (lf 8121131109))) (node (node (lf 1302559) (lf 1144021519279570988) (lf 1302559) (lf 1302559)) (node (lf 16711622825) (lf 6862999537914772619308) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329633) (lf 720657309608706068) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224768221) (lf 8560280150977884684358) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 125905692598437) (lf 139651063988336) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197695649) (lf 16576544794) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608413863) (lf 1044931877552914458) (lf 128108608413863) (lf 128108608413863)) (lf 9482770506747171569856))) (node (node (node (lf 900803497552822404) (lf 3293511) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390292645) (lf 126458870415456) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151126) (lf 720650712538939400) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 131407344877742) (lf 122056797306916) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7895918115861830975622) (lf 13087506460) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466531) (lf 9371900838335818137628) (lf 1466531) (lf 1466531)) (node (lf 68725987057749) (lf 6493974567954688507918) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443547829) (lf 1071953475720052784) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140627843072142) (lf 107214464221236) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8389091381) (lf 8412616119798322495546) (lf 8389091381) (lf 8389091381)) (node (lf 141302345490649) (lf 8117360107336654782484) (lf 141302345490649) (lf 141302345490649)) (node (lf 115457138711701987074490430) (lf 9445723876413158424664) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15503532199) (lf 102265050841116) (lf 15503532199) (lf 15503532199)) (node (lf 1468229558448218118) (lf 135801095192618) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 66527500754985) (lf 1153030364848504858) (lf 66527500754985) (lf 66527500754985)) (lf 3260681)))) (node (node (node (node (lf 1597575) (lf 3293467) (lf 1597575) (lf 1597575)) (node (lf 128104447402149) (lf 105564391079976) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906183) (lf 15838576691) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108474212521) (lf 93469226123296) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1204243) (lf 3342687) (lf 1204243) (lf 1204243)) (node (lf 97318524477583) (lf 9150485864056349065240) (lf 97318524477583) (lf 97318524477583)) (node (lf 66526426882121) (lf 8117360100739585015816) (lf 66526426882121) (lf 66526426882121)) (node (lf 70926084153425) (lf 8560081977201117233194) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 6789122479188201341064) (lf 878307490654584856) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2023609) (lf 8265006123018195828766) (lf 2023609) (lf 2023609)) (node (lf 69825498701855) (lf 792711605111881742) (lf 69825498701855) (lf 69825498701855)) (node (lf 136905641107641) (lf 15972810832) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 123708011454617) (lf 1135014321366990912) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341791) (lf 9150593983432754987092) (lf 4228341791) (lf 4228341791)) (node (lf 59930430971941) (lf 1062930883168305172) (lf 59930430971941) (lf 59930430971941)) (lf 70927023808577))) (node (node (node (lf 1006706695) (lf 3457321) (lf 1006706695) (lf 1006706695)) (node (lf 8560118009301034123400) (lf 138550143057966) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 893021) (lf 1112519964743286878) (lf 893021) (lf 893021)) (node (lf 9224444023324234498218) (lf 140748226822176) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 99516071190675) (lf 3260783) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959233624260750) (lf 8486258964412544385052) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441764505) (lf 8191246156226359771144) (lf 119311441764505) (lf 119311441764505)) (node (lf 2007219) (lf 990885382684540970) (lf 2007219) (lf 2007219))) (node (node (lf 1946378261) (lf 954870334661230632) (lf 1946378261) (lf 1946378261)) (node (lf 8120705081) (lf 8265042157312772997160) (lf 8120705081) (lf 8120705081)) (node (lf 1144037465621479582) (lf 1062927584633421838) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 17114816747) (lf 140752387571806) (lf 17114816747) (lf 17114816747))) (node (node (lf 55528357437477) (lf 1117015865977405536) (lf 55528357437477) (lf 55528357437477)) (node (lf 70922862583857) (lf 12013649934) (lf 70922862583857) (lf 70922862583857)) (node (lf 1099008066820260004) (lf 891802890870751258) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304359002361))) (node (node (node (lf 22541666164743) (lf 3522871) (lf 22541666164743) (lf 22541666164743)) (node (lf 1053944579064422562) (lf 125357211287616) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 119311307530389) (lf 8707529810309797806088) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856897071) (lf 96768029491236) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7822230220957885309060) (lf 3187075) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751766697) (lf 7822257242551085383708) (lf 106114751766697) (lf 106114751766697)) (node (lf 8265118743802991411352) (lf 5903624714399380570126) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 8389566549) (lf 127555160834096) (lf 8389566549) (lf 8389566549))) (node (node (lf 52228882915343) (lf 954870335063883822) (lf 52228882915343) (lf 52228882915343)) (node (lf 8254873643) (lf 8412616112101741101100) (lf 8254873643) (lf 8254873643)) (node (lf 70925010313297) (lf 738671708118220820) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224653533) (lf 999917870841004112) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 125905692565637) (lf 94568200896536) (lf 125905692565637) (lf 125905692565637)) (node (lf 1153027620231119008) (lf 12013797408) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9076870068535266394310) (lf 14496235546) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162371))) (node (node (node (lf 900812294652502148) (lf 3244369) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130303739125925) (lf 15435956326) (lf 130303739125925) (lf 130303739125925)) (node (lf 122610110881943) (lf 6272631650169745866760) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129856946281) (lf 140748495257636) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 48929945329673) (lf 13087653934) (lf 48929945329673) (lf 48929945329673)) (node (lf 93091568007182266614972436) (lf 1035913683719208988) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12839492374438441811996) (lf 8560009904213916385294) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 974951) (lf 8560289146082511536176) (lf 974951) (lf 974951))) (node (node (lf 35736342749209) (lf 900827140340645946) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362510381) (lf 1008911877164236864) (lf 4362510381) (lf 4362510381)) (node (lf 123709890961569) (lf 9932767252) (lf 123709890961569) (lf 123709890961569)) (node (lf 141304358887647) (lf 9445777921807710224476) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15503581351) (lf 123155772080156) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575462789314) (lf 135801497845808) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 62129454227497) (lf 127550328799258) (lf 62129454227497) (lf 62129454227497)) (lf 3211535))))) (node (node (node (node (node (lf 286725) (lf 3178773) (lf 286725) (lf 286725)) (node (lf 26940786663433) (lf 138548935098396) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 1466448) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 1044956066809085978) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1409180) (lf 3359063) (lf 1409180) (lf 1409180)) (node (lf 15906218149) (lf 139654620758136) (lf 15906218149) (lf 15906218149)) (node (lf 9076798002144061571222) (lf 8191093033839028895752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 62129856913489) (lf 999889283538616356) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88520954929289) (lf 14228676692) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002839869819446395028) (lf 9372062967922403770396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709890928797) (lf 90169483231246) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023639) (lf 120959567364166) (lf 2023639) (lf 2023639))) (node (node (lf 10625756950164884652056) (lf 107214866874426) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 3557138461) (lf 9298276011418640646208) (lf 3557138461) (lf 3557138461)) (node (lf 1153045214564909216) (lf 129752305074196) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 9445881521099734106302))) (node (node (node (lf 1089541) (lf 3244321) (lf 1089541) (lf 1089541)) (node (lf 128104984289445) (lf 95669054717996) (lf 128104984289445) (lf 128104984289445)) (node (lf 118760746303624) (lf 16577839214) (lf 118760746303624) (lf 118760746303624)) (node (lf 1117020816129196200) (lf 8191147090228696973344) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 945853788350218387) (lf 3375461) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 131403384971431) (lf 9150548914451132366872) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332287332377) (lf 108860778528776) (lf 53332287332377) (lf 53332287332377)) (node (lf 111225898279995991999184944) (lf 122057199960106) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 7969822190145161560200) (lf 1116999920173121560) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564823) (lf 900806794409476126) (lf 1564823) (lf 1564823)) (node (lf 123710025195735) (lf 118756785979406) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445854497302812360888) (lf 129756868477016) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1008911880453062808) (lf 1144024269602144328) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12953575611) (lf 1135043453861691504) (lf 12953575611) (lf 12953575611)) (node (lf 13134604257418583777316) (lf 8781650059574266019860) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 70926889590881))) (node (node (node (lf 9597689991) (lf 3309867) (lf 9597689991) (lf 9597689991)) (node (lf 10994520702001000833058) (lf 105565599039546) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 14430150867) (lf 639585915622244360) (lf 14430150867) (lf 14430150867)) (node (lf 68727060930605) (lf 1044923081460154400) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339658901) (lf 3457393) (lf 99516339658901) (lf 99516339658901)) (node (lf 62125695672361) (lf 7084324429206577840156) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709622493385) (lf 1044909887320621064) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056403) (lf 8560280135584721895466) (lf 2056403) (lf 2056403))) (node (node (lf 6241394717) (lf 1116999921246863400) (lf 6241394717) (lf 6241394717)) (node (lf 12416622761) (lf 9371846801737359360040) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329693) (lf 738671705165348884) (lf 70925010329693) (lf 70925010329693)) (node (lf 9372081034554964132026) (lf 140753327095916) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88255274414891845003001860) (lf 1117018065000661092) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 70922862469153) (lf 98416223453204) (lf 70922862469153) (lf 70922862469153)) (node (lf 61029808136231) (lf 891806189405683738) (lf 61029808136231) (lf 61029808136231)) (lf 141304358772929))) (node (node (node (lf 79791760605869319544422404) (lf 3440961) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3020251173) (lf 13422690376) (lf 3020251173) (lf 3020251173)) (node (lf 1098999269854716114) (lf 74772159610888) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1648386740367253550) (lf 8191147092427720228900) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 10268893319) (lf 3359103) (lf 10268893319) (lf 10268893319)) (node (lf 105564995961000) (lf 9371783744745506291740) (lf 105564995961000) (lf 105564995961000)) (node (lf 14967087323) (lf 738668406630465550) (lf 14967087323) (lf 14967087323)) (node (lf 16712114405) (lf 8191246178216592326704) (lf 16712114405) (lf 16712114405))) (node (node (lf 122608365609119) (lf 1135014320159031342) (lf 122608365609119) (lf 122608365609119)) (node (lf 1126004372998078634) (lf 7084387492795500675124) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 106390194929471084095537232) (lf 8560054943508725055508) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1153060609606910172) (lf 1071977664975962192) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8412526040113556504708) (lf 123155503644696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1859779) (lf 12013830180) (lf 1859779) (lf 1859779)) (node (lf 1908841) (lf 15972810778) (lf 1908841) (lf 1908841)) (lf 3318163)))) (node (node (node (node (lf 1161947396767268868) (lf 3293461) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 57727112224777) (lf 95668115193886) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745223) (lf 16577658968) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608659657) (lf 1153049056546455578) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 148437156880390) (lf 3227993) (lf 148437156880390) (lf 148437156880390)) (node (lf 61026184060971) (lf 774702706307989528) (lf 61026184060971) (lf 61026184060971)) (node (lf 1777753) (lf 7305676339897124077576) (lf 1777753) (lf 1777753)) (node (lf 62129856716849) (lf 8117540260117842952228) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 119307817394325) (lf 15436636262) (lf 119307817394325) (lf 119307817394325)) (node (lf 516135) (lf 6641602572536254922782) (lf 516135) (lf 516135)) (node (lf 1008927827197329564) (lf 8781388847497343172622) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 113643749955258445950943288) (lf 130855172161606) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521357631641) (lf 954870336271843392) (lf 88521357631641) (lf 88521357631641)) (node (lf 11658900736126495326236) (lf 8486529204579442917448) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 15369789603) (lf 8191246162823429537812) (lf 15369789603) (lf 15369789603)) (lf 2105473))) (node (node (node (lf 1122437) (lf 3178789) (lf 1122437) (lf 1122437)) (node (lf 128105521225897) (lf 109962706092076) (lf 128105521225897) (lf 128105521225897)) (node (lf 127557845983368) (lf 122057803939920) (lf 127557845983368) (lf 127557845983368)) (node (lf 16846266603) (lf 10738073632) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801187861) (lf 3359079) (lf 46732801187861) (lf 46732801187861)) (node (lf 131403384938639) (lf 711654510547943452) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332287234073) (lf 122054918258696) (lf 53332287234073) (lf 53332287234073)) (node (lf 1007715) (lf 140748897910826) (lf 1007715) (lf 1007715))) (node (node (lf 1270046982769180699) (lf 878307491057238046) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 2023575) (lf 7379472340983537303592) (lf 2023575) (lf 2023575)) (node (lf 123710025162911) (lf 129751902421006) (lf 123710025162911) (lf 123710025162911)) (node (lf 8523849851) (lf 127558113624156) (lf 8523849851) (lf 8523849851))) (node (node (lf 11476967587) (lf 116561319690324) (lf 11476967587) (lf 11476967587)) (node (lf 12819325103) (lf 806234502379896840) (lf 12819325103) (lf 12819325103)) (node (lf 134706081112293) (lf 9445795896623801139220) (lf 134706081112293) (lf 134706081112293)) (lf 70926889394241))) (node (node (node (lf 10134610055) (lf 3244337) (lf 10134610055) (lf 10134610055)) (node (lf 1342104577880973346) (lf 126456320278586) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 14430134419) (lf 7305550239107557474312) (lf 14430134419) (lf 14430134419)) (node (lf 138554371817700) (lf 8191345248612301635616) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 117110136316053) (lf 3375481) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124826914795126824) (lf 7822203199355556839452) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 119311307448473) (lf 8560280116893024223240) (lf 119311307448473) (lf 119311307448473)) (node (lf 9224480056518695862450) (lf 9445795908718429044778) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832378013) (lf 900827139401121836) (lf 14832378013) (lf 14832378013)) (node (lf 12953526425) (lf 1116985074618597416) (lf 12953526425) (lf 12953526425)) (node (lf 53332690018337) (lf 1062930883167862804) (lf 53332690018337) (lf 53332690018337)) (node (lf 8389501021) (lf 999907975236288582) (lf 8389501021) (lf 8389501021))) (node (node (lf 99517413499043) (lf 1135033563021803622) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197744801) (lf 1466394) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608643271) (lf 891809487940616218) (lf 128108608643271) (lf 128108608643271)) (lf 141303956119745))) (node (node (node (lf 110512261111941) (lf 3211591) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926672416805) (lf 138552693194836) (lf 59926672416805) (lf 59926672416805)) (node (lf 1098999269854716052) (lf 6051252706886319079432) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 140203773485231) (lf 11006509092) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671546503) (lf 3277185) (lf 10671546503) (lf 10671546503)) (node (lf 417811) (lf 8265096193911231774748) (lf 417811) (lf 417811)) (node (lf 16846151899) (lf 78070694494222) (lf 16846151899) (lf 16846151899)) (node (lf 16980549845) (lf 999895880608383024) (lf 16980549845) (lf 16980549845))) (node (node (lf 999887088878010510) (lf 900827139937992756) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8389140539) (lf 1026919678603984948) (lf 8389140539) (lf 8389140539)) (node (lf 123710025212121) (lf 7305703368091958116372) (lf 123710025212121) (lf 123710025212121)) (node (lf 70927023726687) (lf 1071978764487606352) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 6912548903) (lf 92369446043676) (lf 6912548903) (lf 6912548903)) (node (lf 56629748359175) (lf 16577282090) (lf 56629748359175) (lf 56629748359175)) (node (lf 66528037642343) (lf 999907975236206618) (lf 66528037642343) (lf 66528037642343)) (lf 3178761)))) (node (node (node (node (lf 1597573) (lf 3195163) (lf 1597573) (lf 1597573)) (node (lf 89464347826477860678582280) (lf 138549069316126) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 48933703852041) (lf 16577708126) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108608430249) (lf 7969732118148251156512) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11678113926) (lf 3277151) (lf 11678113926) (lf 11678113926)) (node (lf 97318524510375) (lf 8265042148516679974936) (lf 97318524510375) (lf 97318524510375)) (node (lf 53332287348809) (lf 8781415865796572561416) (lf 53332287348809) (lf 53332287348809)) (node (lf 70926084186193) (lf 96768432144426) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 119307817394313) (lf 17047249022) (lf 119307817394313) (lf 119307817394313)) (node (lf 1564857) (lf 8412526032412612132894) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 8707628892800135020558) (lf 1826911) (lf 1826911)) (node (lf 141303956283625) (lf 14898937936) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 106113677893785) (lf 1035935129564659776) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592303) (lf 1117002666804641864) (lf 4362592303) (lf 4362592303)) (node (lf 8634112179769926238370) (lf 990873288056635412) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023841345))) (node (node (node (lf 1351813) (lf 3309861) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123428) (lf 105564793733166) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15705260226) (lf 1062970470351863900) (lf 15705260226) (lf 15705260226)) (node (lf 16040943787) (lf 127554087092256) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840616371454885892) (lf 3162479) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8781442908838841073806) (lf 7379454319987958022172) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709622509781) (lf 140746616209416) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056437) (lf 8560181056392919564330) (lf 2056437) (lf 2056437))) (node (node (lf 18143888236565) (lf 878300894658461736) (lf 18143888236565) (lf 18143888236565)) (node (lf 3825639449) (lf 837761897184313384) (lf 3825639449) (lf 3825639449)) (node (lf 140202699612319) (lf 972855590743834638) (lf 140202699612319) (lf 140202699612319)) (node (lf 16980599019) (lf 127558247841886) (lf 16980599019) (lf 16980599019))) (node (node (lf 8338730055520019054755) (lf 117660831318102) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325167) (lf 98415418146824) (lf 17114325167) (lf 17114325167)) (node (lf 1099008067021611234) (lf 765702099425329178) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 70926084087873))) (node (node (node (lf 13356032135) (lf 3522869) (lf 13356032135) (lf 13356032135)) (node (lf 1053937981860438178) (lf 139650460008506) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 51133264076821) (lf 81372987424776) (lf 51133264076821) (lf 51133264076821)) (node (lf 138554371768492) (lf 765702101975515172) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 7822230220957885309074) (lf 3473785) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 97318524526761) (lf 7084360458003596869660) (lf 97318524526761) (lf 97318524526761)) (node (lf 136904298930329) (lf 9445732839631948070920) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121131093) (lf 118759067680816) (lf 8121131093) (lf 8121131093))) (node (node (lf 18144022454287) (lf 878300895061114926) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622809) (lf 7084360466799689891884) (lf 16711622809) (lf 16711622809)) (node (lf 53332555800657) (lf 8191075026037589147668) (lf 53332555800657) (lf 53332555800657)) (node (lf 139105067180253) (lf 8560289158177139441734) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 99517145063557) (lf 1135043458626453624) (lf 99517145063557) (lf 99517145063557)) (node (lf 141300197630113) (lf 130853897093146) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526599) (lf 1062946276330831898) (lf 131407143526599) (lf 131407143526599)) (lf 1157564759124213952))) (node (node (node (lf 900812293645844612) (lf 3342663) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11879686315) (lf 15033303136) (lf 11879686315) (lf 11879686315)) (node (lf 122610110882003) (lf 8560009900915381501960) (lf 122610110882003) (lf 122610110882003)) (node (lf 139654017663150) (lf 127554355527716) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1253401) (lf 13087522846) (lf 1253401) (lf 1253401)) (node (lf 1466515) (lf 1008892085954936860) (lf 1466515) (lf 1466515)) (node (lf 53332555767837) (lf 87970459942926) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443416757) (lf 8117540266714912718896) (lf 16443416757) (lf 16443416757))) (node (node (lf 999903581552427150) (lf 1116999922052169780) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 3959791645) (lf 1144016568390123578) (lf 3959791645) (lf 3959791645)) (node (lf 123710025179297) (lf 8560081965106489327636) (lf 123710025179297) (lf 123710025179297)) (node (lf 141304358985967) (lf 9445732883612413182040) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 11745419427) (lf 109961632350236) (lf 11745419427) (lf 11745419427)) (node (lf 127008023060679) (lf 1071955129014272042) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273269289) (lf 118753162035226) (lf 57731273269289) (lf 57731273269289)) (lf 3293449)))) (node (node (node (node (lf 1335443) (lf 3326235) (lf 1335443) (lf 1335443)) (node (lf 97318121824393) (lf 109962437656616) (lf 97318121824393) (lf 97318121824393)) (node (lf 119310502125705) (lf 15839158380) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835670185) (lf 765699902952259616) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1543675923) (lf 3375457) (lf 1543675923) (lf 1543675923)) (node (lf 131403519221927) (lf 7896161310237346398232) (lf 131403519221927) (lf 131403519221927)) (node (lf 48934106505241) (lf 8191147077034557440008) (lf 48934106505241) (lf 48934106505241)) (node (lf 70926084153393) (lf 108863060230186) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 7969714099905612644488) (lf 954870333587488792) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564851) (lf 864777997390446622) (lf 1564851) (lf 1564851)) (node (lf 69825364418591) (lf 8560081961807954444302) (lf 69825364418591) (lf 69825364418591)) (node (lf 141303956185305) (lf 17180917840) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1008894837821505688) (lf 1144021520621748288) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8523341883) (lf 9150593984532266614870) (lf 8523341883) (lf 8523341883)) (node (lf 64328745918501) (lf 1071938082557263892) (lf 64328745918501) (lf 64328745918501)) (lf 70927023743073))) (node (node (node (lf 1543577607) (lf 3162411) (lf 1543577607) (lf 1543577607)) (node (lf 8560118009301034107016) (lf 102266661453876) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7584096337) (lf 1071984266676387944) (lf 7584096337) (lf 7584096337)) (node (lf 1941613) (lf 891800692518862880) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235091) (lf 3285391) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450033) (lf 756690506821730332) (lf 1450033) (lf 1450033)) (node (lf 136904298930391) (lf 8560181037701221892104) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056439) (lf 999892582073499690) (lf 2056439) (lf 2056439))) (node (node (lf 51129237069845) (lf 1008913530189774888) (lf 51129237069845) (lf 51129237069845)) (node (lf 3825541145) (lf 8412616109902717845544) (lf 3825541145) (lf 3825541145)) (node (lf 1144037465621446814) (lf 1152999578523009038) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 17114816731) (lf 129757942218856) (lf 17114816731) (lf 17114816731))) (node (node (lf 55528894308389) (lf 1135030264486920288) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362477601) (lf 135799618355220) (lf 4362477601) (lf 4362477601)) (node (lf 1099008067021611172) (lf 90165322481690) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 141304359002337))) (node (node (node (lf 40134926082057) (lf 3178813) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 12885819456) (lf 1417261) (lf 1417261)) (node (lf 121510330785941) (lf 738665108095582216) (lf 121510330785941) (lf 121510330785941)) (node (lf 69826572574767) (lf 7305703376888051138596) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2080579607) (lf 3219847) (lf 2080579607) (lf 2080579607)) (node (lf 864788446912544936) (lf 8264979100320919928860) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9150593986187843240088) (lf 81373390077966) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 8389566517) (lf 129754184122416) (lf 8389566517) (lf 8389566517))) (node (node (lf 86441664369572614550765582) (lf 1008913530592428078) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 104466155454634) (lf 9371954890327439704108) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332555735073) (lf 8707601874500905631764) (lf 53332555735073) (lf 53332555735073)) (node (lf 139104664527069) (lf 1044953867785797712) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6641602578041397330052) (lf 95667712540696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1153027620231053472) (lf 16577200160) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9076870068535266394278) (lf 14764703770) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195139))) (node (node (node (lf 11611119749) (lf 3260753) (lf 11611119749) (lf 11611119749)) (node (lf 15906218155) (lf 16643981424) (lf 15906218155) (lf 15906218155)) (node (lf 119311441649815) (lf 6493992579054663139336) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926084202605) (lf 891802891542118436) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 48930482233353) (lf 13087703092) (lf 48930482233353) (lf 48930482233353)) (node (lf 134702322458773) (lf 9150620974244193681436) (lf 134702322458773) (lf 134702322458773)) (node (lf 139103053766869) (lf 8781370833098833657870) (lf 139103053766869) (lf 139103053766869)) (node (lf 974935) (lf 8707863098672456384560) (lf 974935) (lf 974935))) (node (node (lf 53328528793625) (lf 954870335869190202) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362510365) (lf 1026926275673751616) (lf 4362510365) (lf 4362510365)) (node (lf 141302345474209) (lf 118757188632596) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358887615) (lf 8707908159957497610334) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15503515783) (lf 125354795368476) (lf 15503515783) (lf 15503515783)) (node (lf 963880284776317062) (lf 1112519961656279088) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66527500738633) (lf 129749620490266) (lf 66527500738633) (lf 66527500738633)) (lf 3244303))))) (node (node (node (node (node (lf 155655) (lf 3195157) (lf 155655) (lf 155655)) (node (lf 26940786647049) (lf 139648446742556) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933703852103) (lf 974928) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129453998121) (lf 1044957166320730138) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11544002692) (lf 3473751) (lf 11544002692) (lf 11544002692)) (node (lf 1062946280693907620) (lf 139654889193596) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076770979996205891734) (lf 8707601867903835865096) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 62129856913457) (lf 1062939679261327396) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119307817394327) (lf 14362894422) (lf 119307817394327) (lf 119307817394327)) (node (lf 1098977826827436180) (lf 6346436652957855711262) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 139103322218653) (lf 7305649321597894688782) (lf 139103322218653) (lf 139103322218653)) (node (lf 2039929) (lf 122059079008326) (lf 2039929) (lf 2039929))) (node (node (lf 10625756967207516225564) (lf 1116999922454822970) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8389042221) (lf 8265105225299742343240) (lf 8389042221) (lf 8389042221)) (node (lf 6913040483) (lf 130851816718356) (lf 6913040483) (lf 6913040483)) (lf 9445881521099733975230))) (node (node (node (lf 1409359877) (lf 3277089) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160357) (lf 98967589650476) (lf 128105521160357) (lf 128105521160357)) (node (lf 127556839325832) (lf 108863664291910) (lf 127556839325832) (lf 127556839325832)) (node (lf 1117020815994978472) (lf 8707655924293503942688) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1220629) (lf 3391845) (lf 1220629) (lf 1220629)) (node (lf 105015105904783) (lf 9150593950447406153752) (lf 105015105904783) (lf 105015105904783)) (node (lf 66526426865737) (lf 9127460872) (lf 66526426865737) (lf 66526426865737)) (node (lf 111225898279994892218925104) (lf 127554758180906) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 32437673631771) (lf 878294296783290396) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023615) (lf 9150485867354883948574) (lf 2023615) (lf 2023615)) (node (lf 140202833862875) (lf 120955809267726) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445854497302812229816) (lf 130856380121176) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1335331) (lf 963886881576763476) (lf 1335331) (lf 1335331)) (node (lf 12953575599) (lf 1144050653250650224) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132963) (lf 9445732846229017837588) (lf 130307766132963) (lf 130307766132963)) (lf 70926889590849))) (node (node (node (lf 10134560903) (lf 3326251) (lf 10134560903) (lf 10134560903)) (node (lf 1342097980676988962) (lf 109963645616186) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 14698586323) (lf 6051171642093026263048) (lf 14698586323) (lf 14698586323)) (node (lf 139104127639781) (lf 1071944679627030560) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 117108525703317) (lf 3482023) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446957) (lf 774704905331245084) (lf 62126769446957) (lf 62126769446957)) (node (lf 136904298930389) (lf 1071931485487497224) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056371) (lf 8707863095373921501226) (lf 2056371) (lf 2056371))) (node (node (lf 6241361941) (lf 1135014319756378152) (lf 6241361941) (lf 6241361941)) (node (lf 12416622745) (lf 1008898683024703528) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051105) (lf 9932324884) (lf 53332690051105) (lf 53332690051105)) (node (lf 2072701) (lf 140753461313646) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414894044026257412) (lf 1144039662764933220) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96718788228421268019740704) (lf 135799618797588) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 108203214782563847118798886) (lf 93463857414170) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141304224751841))) (node (node (node (lf 9740205152083657170950) (lf 3522881) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 59926403964965) (lf 138551887888456) (lf 59926403964965) (lf 59926403964965)) (node (lf 990910679573217428) (lf 1044909887320178696) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13503584177088541540398) (lf 8707655926492527198244) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 14429659287) (lf 3383707) (lf 14429659287) (lf 14429659287)) (node (lf 105564995944616) (lf 864776897878818844) (lf 105564995944616) (lf 105564995944616)) (node (lf 14832853203) (lf 765690004797341710) (lf 14832853203) (lf 14832853203)) (node (lf 16712114389) (lf 8560181059691454447664) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606218043535) (lf 1144021519413788718) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362559541) (lf 864790092018352180) (lf 4362559541) (lf 4362559541)) (node (lf 106390194929471084095537184) (lf 8707628896098669903892) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1139548161054703836) (lf 1153042459476590672) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8412526040113757855876) (lf 125354526933016) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 16577232932) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 17180917786) (lf 62129454243941) (lf 62129454243941)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 1106053) (lf 1106053)) (node (lf 57727649128457) (lf 105563719991326) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933166964745) (lf 14765416540) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608659625) (lf 6493992592248802672672) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 148437157003279) (lf 3195229) (lf 148437157003279) (lf 148437157003279)) (node (lf 61026184060943) (lf 7379535382582227583000) (lf 61026184060943) (lf 61026184060943)) (node (lf 53332287348821) (lf 765686708812726280) (lf 53332287348821) (lf 53332287348821)) (node (lf 70926084186217) (lf 9445705833427346587684) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 101715094446217) (lf 1597552) (lf 101715094446217) (lf 101715094446217)) (node (lf 319511) (lf 6862963501421172195358) (lf 319511) (lf 319511)) (node (lf 1135030266232520860) (lf 93468018163726) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 113643749955258445950812216) (lf 140750776959046) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 106113677910173) (lf 963877535526600768) (lf 106113677910173) (lf 106113677910173)) (node (lf 11658900736126092673052) (lf 1026930673720262728) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 15772475619) (lf 8560181044298291658772) (lf 15772475619) (lf 15772475619)) (lf 70927023841401))) (node (node (node (lf 10000343173) (lf 3195173) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289417) (lf 11543642156) (lf 128104984289417) (lf 128104984289417)) (node (lf 1794243) (lf 135804584968272) (lf 1794243) (lf 1794243)) (node (lf 15906726059) (lf 118757993938976) (lf 15906726059) (lf 15906726059))) (node (node (lf 83417800140907063963435012) (lf 3408231) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131404458745999) (lf 6420223628153316507676) (lf 131404458745999) (lf 131404458745999)) (node (lf 66526963769369) (lf 127552476479496) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007699) (lf 891806190077001770) (lf 1007699) (lf 1007699))) (node (node (lf 1270046982634954770) (lf 1008913529518686238) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 9076653869361316282518) (lf 7379508369780556333096) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862815) (lf 130851414065166) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389615675) (lf 129757136912476) (lf 8389615675) (lf 8389615675))) (node (node (lf 15235063971) (lf 1117009268907638868) (lf 15235063971) (lf 15235063971)) (node (lf 12819325087) (lf 12013600776) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132901) (lf 9445804903823055896596) (lf 130307766132901) (lf 130307766132901)) (lf 70926621089889))) (node (node (node (lf 11208351879) (lf 3260721) (lf 11208351879) (lf 11208351879)) (node (lf 102816082665643) (lf 12483166266) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698569875) (lf 639585919246123016) (lf 14698569875) (lf 14698569875)) (node (lf 130307833233580) (lf 6494019616045590200356) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 117110136348821) (lf 3408249) (lf 117110136348821) (lf 117110136348821)) (node (lf 11216124835161333678124) (lf 8264925057125391384604) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 136903762026649) (lf 8707854069482969071624) (lf 136903762026649) (lf 136903762026649)) (node (lf 2007157) (lf 9445804915917683802154) (lf 2007157) (lf 2007157))) (node (node (lf 14832345237) (lf 107213927350316) (lf 14832345237) (lf 14832345237)) (node (lf 16711688377) (lf 1134999473396514856) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329681) (lf 6493974571253223391252) (lf 70925010329681) (lf 70925010329681)) (node (lf 114852675792889672658419804) (lf 1062958370958999622) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 99517413531813) (lf 136352529055856) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115288670369) (lf 108863664209946) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777095) (lf 96762392346650) (lf 131407277777095) (lf 131407277777095)) (lf 1157564759124410592))) (node (node (node (lf 110512261243017) (lf 3227975) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315267629) (lf 123159664394326) (lf 7315267629) (lf 7315267629)) (node (lf 1761367) (lf 87970057289736) (lf 1761367) (lf 1761367)) (node (lf 140203773452463) (lf 118758262374436) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429708439) (lf 3309953) (lf 14429708439) (lf 14429708439)) (node (lf 1482931) (lf 954848890426392604) (lf 1482931) (lf 1482931)) (node (lf 1126021967399051474) (lf 1062927584632979470) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 16980549813) (lf 1044931877553176624) (lf 16980549813) (lf 16980549813))) (node (node (lf 999903581619609750) (lf 954870335466537012) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 3959857197) (lf 8265006138411358617658) (lf 3959857197) (lf 3959857197)) (node (lf 141302345490653) (lf 792714903646765076) (lf 141302345490653) (lf 141302345490653)) (node (lf 115457138711704186634747966) (lf 1153052355081388112) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 6912598055) (lf 95667980976156) (lf 6912598055) (lf 6912598055)) (node (lf 1468229559387750471) (lf 891811143919124522) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 62129454243913) (lf 1044943972181000218) (lf 62129454243913) (lf 62129454243913)) (lf 3211529)))) (node (node (node (node (lf 1204359) (lf 3244315) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678565896) (lf 98967321215016) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 57729796874249) (lf 15570722920) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899593) (lf 8191093047033168429088) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11678236815) (lf 3293535) (lf 11678236815) (lf 11678236815)) (node (lf 97318524510351) (lf 8412616101106624823320) (lf 97318524510351) (lf 97318524510351)) (node (lf 66526963769431) (lf 96766150443016) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926084186161) (lf 7305703380186586021930) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 119309428072601) (lf 878294296514854936) (lf 119309428072601) (lf 119309428072601)) (node (lf 1515687) (lf 9297969747952281223198) (lf 1515687) (lf 1515687)) (node (lf 69825498701911) (lf 96766553096206) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905641238745) (lf 15570108496) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 123705863938201) (lf 107215269527616) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362592287) (lf 8265105231896812109908) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 999880487445594132) (lf 1876069) (lf 1876069)) (lf 70927023808625))) (node (node (node (lf 11074183301) (lf 3408169) (lf 11074183301) (lf 11074183301)) (node (lf 8560081976655523119240) (lf 123156980039726) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 761937) (lf 1062970466325332060) (lf 761937) (lf 761937)) (node (lf 15772442795) (lf 129753110380576) (lf 15772442795) (lf 15772442795))) (node (node (lf 83418980840616371656237060) (lf 3211631) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8781505959783715651726) (lf 7822176177757792567324) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441764553) (lf 891787498379329544) (lf 119311441764553) (lf 119311441764553)) (node (lf 2007267) (lf 9445624771932588654634) (lf 2007267) (lf 2007267))) (node (node (lf 2214830107) (lf 878304193193394216) (lf 2214830107) (lf 2214830107)) (node (lf 8120639541) (lf 7822320299542938452008) (lf 8120639541) (lf 8120639541)) (node (lf 1144037465621479638) (lf 999877188910710798) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 16980599003) (lf 129757271130206) (lf 16980599003) (lf 16980599003))) (node (node (lf 1351717) (lf 1117010368419266646) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 135798813491208) (lf 17114325151) (lf 17114325151)) (node (lf 1062977070778040484) (lf 792723697592205338) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 116061638510497148122693696))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053944579064430763) (lf 109964048269376) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 102762974726248130400632852) (lf 666607517010395144) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1957999) (lf 8707628904894762926116) (lf 1957999) (lf 1957999))) (node (node (lf 7822230218758660702340) (lf 3506553) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751783085) (lf 810733702350274588) (lf 106114751783085) (lf 106114751783085)) (node (lf 136903761928345) (lf 8781713103371979554824) (lf 136903761928345) (lf 136903761928345)) (node (lf 8121131061) (lf 120958090969136) (lf 8121131061) (lf 8121131061))) (node (node (lf 52229017165851) (lf 878304193596047406) (lf 52229017165851) (lf 52229017165851)) (node (lf 1531963) (lf 7379508371979579588652) (lf 1531963) (lf 1531963)) (node (lf 70925010313305) (lf 8781370836397368541204) (lf 70925010313305) (lf 70925010313305)) (node (lf 141304224719085) (lf 9445732873716808532038) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125906229469349) (lf 1144050657881211000) (lf 125906229469349) (lf 125906229469349)) (node (lf 869299194036617376) (lf 135805658841114) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 127008828350631) (lf 13288128538) (lf 127008828350631) (lf 127008828350631)) (lf 1157564758855778496))) (node (node (node (lf 7379454317793297612932) (lf 3178833) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304007577771) (lf 138553498501216) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311441748167) (lf 8707583853505326350344) (lf 119311441748167) (lf 119311441748167)) (node (lf 139654017630382) (lf 129753378816036) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 18143619751945) (lf 13087604776) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339638464533) (lf 9150593952646429409308) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057693) (lf 720654011073822734) (lf 68725987057693) (lf 68725987057693)) (node (lf 991351) (lf 8560280138883256778800) (lf 991351) (lf 991351))) (node (node (lf 1318945) (lf 1144021519816441908) (lf 1318945) (lf 1318945)) (node (lf 8389091373) (lf 900825486107148352) (lf 8389091373) (lf 8389091373)) (node (lf 141302345490593) (lf 8707655917696434176020) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358985951) (lf 8707908156658962727000) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 15503515811) (lf 116558702215196) (lf 15503515811) (lf 15503515811)) (node (lf 127007083520135) (lf 12013928496) (lf 127007083520135) (lf 127007083520135)) (node (lf 66528037642341) (lf 120952453726234) (lf 66528037642341) (lf 66528037642341)) (lf 3326217)))) (node (node (node (node (lf 1597587) (lf 3359007) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 125355600674856) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147913) (lf 15838666860) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129425608) (lf 8781415878990712094752) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1812111379) (lf 3440993) (lf 1812111379) (lf 1812111379)) (node (lf 105015240155279) (lf 8265096191712208519192) (lf 105015240155279) (lf 105015240155279)) (node (lf 66526426882073) (lf 8560081958509419560968) (lf 66526426882073) (lf 66526426882073)) (node (lf 62129454063665) (lf 11409162282) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7969822190145161576596) (lf 963877532842246168) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1466535) (lf 7896107270340352737310) (lf 1466535) (lf 1466535)) (node (lf 1576329145255452758) (lf 8707655914397899292686) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 141303956185273) (lf 120960775323736) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8265006124671624773784) (lf 954873085252239432) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4228243487) (lf 1144037459111051360) (lf 4228243487) (lf 4228243487)) (node (lf 13134604257418583777378) (lf 1153002877057892372) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 70927023743041))) (node (node (node (lf 2617319431) (lf 3195179) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 105565196386356) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 1112519965414375528) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727060930661) (lf 972865486348484640) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 99516339626131) (lf 3309935) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416622121) (lf 9150341751067296202780) (lf 35737416622121) (lf 35737416622121)) (node (lf 136903762043081) (lf 972852292208951304) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023651) (lf 1044928579018293290) (lf 2023651) (lf 2023651))) (node (node (lf 6241361947) (lf 1026927928699289640) (lf 6241361947) (lf 6241361947)) (node (lf 8120639529) (lf 8486403086197690269736) (lf 8120639529) (lf 8120639529)) (node (lf 1144036915530088606) (lf 8560280120191559106574) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 17114816699) (lf 130857453863016) (lf 17114816699) (lf 17114816699))) (node (node (lf 88253503491431971867082756) (lf 1144037463741677664) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8657575985) (lf 12013699092) (lf 8657575985) (lf 8657575985)) (node (lf 1892455) (lf 1062939679260966938) (lf 1892455) (lf 1892455)) (lf 141304359002305))) (node (node (node (lf 9740061028098481635332) (lf 3195197) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26941055131685) (lf 138551351017536) (lf 26941055131685) (lf 26941055131685)) (node (lf 134705007239381) (lf 792708304429334536) (lf 134705007239381) (lf 134705007239381)) (node (lf 69826438291503) (lf 792723699739787300) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5838725143) (lf 3391869) (lf 5838725143) (lf 5838725143)) (node (lf 864788446912544936) (lf 8412553052910864777244) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9150562459341049888920) (lf 7305577264003856629774) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 7852564565) (lf 130853695766576) (lf 7852564565) (lf 7852564565))) (node (node (lf 88521357582479) (lf 1026927929101942830) (lf 88521357582479) (lf 88521357582479)) (node (lf 1126004372998078634) (lf 8264979110216524578862) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 70925010313249) (lf 93468420816916) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445872513900345131228) (lf 1062968266563715152) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8412526040113757855906) (lf 98966247473176) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1153027619828400288) (lf 98417028759584) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9076843046387410583718) (lf 14898937882) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3219847))) (node (node (node (lf 11544002692) (lf 3293521) (lf 11544002692) (lf 11544002692)) (node (lf 11879686309) (lf 16912449648) (lf 11879686309) (lf 11879686309)) (node (lf 122609976631495) (lf 90169080578056) (lf 122609976631495) (lf 122609976631495)) (node (lf 62129856946257) (lf 9445624768634053771300) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 84628054252200188107210772) (lf 13087752250) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 828761849185206420) (lf 1116978477548830748) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 121510733455517) (lf 9445453619753585475598) (lf 121510733455517) (lf 121510733455517)) (node (lf 2040055) (lf 8781650074967428808752) (lf 2040055) (lf 2040055))) (node (node (lf 53330676293663) (lf 963877535123947578) (lf 53330676293663) (lf 53330676293663)) (node (lf 8389140533) (lf 1116998268758130752) (lf 8389140533) (lf 8389140533)) (node (lf 141302345441441) (lf 120956211920916) (lf 141302345441441) (lf 141302345441441)) (node (lf 141304358756543) (lf 9445804944504986124382) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8486285992611741450374) (lf 126454307012636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035937878814244998) (lf 13289021510) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500738601) (lf 130849266335770) (lf 66527500738601) (lf 66527500738601)) (lf 3260687))))))
set_option maxRecDepth 524288 in
private def p29607 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x79e113832e83bf079c00981dea1db013c1568094a1d7139c36650e9884201ca873d0ab0ce14396118832e90d31f9440d485b862221a442d50bd8e3a138a40ac8dd1029390615590c0904f42f44134db39c8204fc0a28db29c83390409b8df6a1430d2c1eb46378c6e4282871c20f00cd43861e28a5ca1bf0f8c21a50dd81fa103c0304f9385e23e4a86dc73d0f0d4366022802f00e1435e3be82af0ce90d8617883af06c143561d490d387ae0c640b750d181fa0182867c2f106c1121e3828486a19b422c0c14813902602c446d880491a70ef416748b191a622c2429c86310a5432e22286cca19303d405750c78ada118428650c5841e3f42861c5732161430631a8674a14f0aac31a90a6a17f04dc0a08d48a17b22f43f9506b81c641aa403c7ef00d32374403406780d2000403350bb864a0f5a3f8c7f111962132822c705208920264658808a173234444f44b7a0ee14e40498445096e013424350b787ca18dc21a50b5830642ce40988db104142c638e87cea15f011404a505789ca415a856c045005a01d2415c863105542ae31986310d9942a61de8186a14f096c00c8098a14b027c05750a381ea034a850c1b304b5427e3bd8674810f00d413c8086a13b10d484dc3e50d99425e31a9096a13318d421a509784f23faa84ac84b10bf237442f5093869a0f5a41ec38d107a236c42e509184f23f72847c035035a09e40ee508d80320252845c8bd104d422641e88db1091223e46e888ea10f41ec0078092a10b139429d508389ca1dec2b7853aa1031bb43b0507f808a024a83ec63504b541ee0a68080a0f3214443f50778e0a1c0429f50758e0a1c0429b5073863e1b2c2ee47198e321b3240cc8bd103141c678f85611c613dc61e683d3065d393617a82f30045392e72585550ac23932725cf710aba392a837c20105a5214644c8850a0db18bc21a506b80ea01cc1a8811ea0d3057c0b0832ea0cf10cc29c506581d6121242bc7010762215a3c3c7010f0d418e39c8760a0c31cb437c87910cba1dba82fc2ef018a0d1c181435d85e20d7282ec08b20b701843fcc7f911b61fb282cc319062a05d282bc5710a1d0d761d7835ca0ab0eac1ec505391961fc280dc4530a15239680d88e49f5f1bfc7d7505186aa3eba827c3a907ad413618c831502d5412e47388e4a093056c095504783320f72422c899108a0922822c0ef088a121a821c32902d5410643788cb0ff940fe0458007025540f60888072a0770c5411a503987660ac281bc15b1b6140d60f985dea0671bb423550318b4e1b32817c0d70156360a816cdb102b638ca7fdc6ff1ff540ae23c8538a05311643665027876a19ca812c0cd0a19408e37b86d51f2e1c44442d01b110940861d583da90ab0d341ed47e98fd2215280fc7010e661e0a441c8e1110540761d483daa037239c4665013867e1bdc809483b918e20ea1b2c2f10e7e0d9280cc6ed0ec5234646988d0a02f1bac3b150158dde403a3f3c7e711ad0c1e1778306a0130bc48045013842a1c44808c83b118e2352807c2ef06860c0a806c3b702d505c623080d882db05b41928170a0171bbc3b148678fd2219a407c8d3101d40261d2835ca00f029c07f50058dfe1b947ff83170e49400e37f86e906921c92800c0ab1ab13ffe2c485de90af1cfc3c347eb8fd6215c188483991a620e2456c8e711593ff639c83649ff71b8c39248c5918e2312363c6c7065d0a7638083b50f0e1e24363829d065d3fe6210811500ed3fde37588118e661d8a3f3c7e710213fd617887010e7e1b32180c2ef06010c1617783049fe7044403b4ff1884201d27f7c8e711090ade3998784856b0ad419182b69fdb18bc7f5c1ad04a93fa60d581fe901722f44054fd7888a11a23b4c2f106be1af419742ff85de0bfa3b2c7690d6a1d925d3c2f10e720d8a5d2c70501ce111424245bd85e20d722dbc6ff1fad0f7e38181f70b221772092c5b70d6e16f208ec125063204721eec3df062a0f7211cc35102460ca411c479596fe2e943ca8ba69fcf048c0908fe582923f8e01980809fc311e41fe4fdf850a3f7601a80829fb70c8c1ec4fd98066053c04043ff87c20ffa236c34b06a2068a233c4670d7211b211ec6b50d8a119211bc237062e08f2550c3530e512a7e54f8aa1154a123c5534fd786aa1ca254fca9d1546124454f4a9d892e128c54e4fd58dca1c8a7e9c093012a01d403980ef07660d447ca4fd188223eca7e7c8db107920fe14c86728fbf1f7c41f82469f9b09fc0414fcb82aa3f26021808a9f8f00a410680628fcb1f944224fc58c5210d241ac89910693f0e27586cc9f8318a43274fbf9f32091a7dec8dd107d3eee01d808c9f73010c7dbc28f01193ed60468f999f3220fa7d9c04100c53ec614682469f5f1b8c3934fad80263eae13e80829f530d4411a48c991c22322435c8db10d53e9e11180749f4b010c0464fa3845201d2061c3b70e66030a7d0c8db0ff13e7e082832e9f3b236c4094f9b902a3e6646e87fa9063232c41848a1914622827cbc44308e5030e380852f0f7a1e1a05cc0b90186008a7cac70303e60cba7c9c3b10e7e0d821cbc34d032a047a0bfc39702fe0f1a7c8c7010cde3e3e0fd85e29f1b179c2f58b4c9f17120c24580e709c53e262f385870b413e1e07384849f0b08b410f832e9f07014c2014f818b0e171a385c6f70e15) (q (ReplayFast.packedGroup 6 0x18a415190ed229a193a8fbc1630a7547d6013905322e947ce166808f23e33e8442451ef8ade143a8e6c28b1f423f3c7db8009239947b67cc8a9c802f005c03b51eb82663f8a87cc26321f147a63148674a3af1bcc8eb50e5a1ca0b5407190d8a1d3044487451e78b2e1d1c32951e58e72433a87dc40f21f502fe01180bf03c9478e10082e0a3c343cc0b3c1670125477e2c486cca3bb13b431c8434a3b7108403c50c789ca053c86351d9900646028ebc1d9060147563bd8670a3a741fc1d990aea3a305a483f51cf851e023a8e6c263048d237602583ff11ba0ff28e5c04b07c210747f051c98016091a8e3c3370e1947161498fa4a3871fec40a812aa383139423c91bf086a163c20151bf88f246642ee8402a37b143c28686ed0e6a1b328ddc41b11d919a627284790ada100c3348536a3330f8420d8fe08e7f027c8cc43b18e7e0ec43c251b985263ed483951b78506020a885c293221546d60ac8547231946ce13a80829f7f0a4c0d482671f7e3e928d8c041004e1044811912122e946be0aa808f0cc622fc40051ad804e00ec8ba87ed1f42461289ec815227941ae8358072a35705547cb51a9a312023a886c04302aa1f7488651a790320032872c04521e6239c87251a58ada142a8d1c32f21cb043c86c509d81de122208cc22121c9042608c8109065d1d56272856d0a1a143c22f84590eaa457484e50f3812643cc04a51a1868e0c0a8cfc2ad055e0cba22ec45d22b946760b38169065d43ce1d990f2a1f70c44020847121f5466e04d812aa333055c09551978af2142a8cac04d009e0cba1b2c3b106c9464e8598184a3233e64047518f87c23f128c6d181231706148c4d08b0ffd3fce0178ff2a30f0154197518582aa022a8c1c09f016146060ac808aa2ff00bc069c4610222034a8bec47508a145ee149808ea2f31d7423185108b2b06cc2ca5177841a3f42030c0fd007601828bac0f700c145ce0f882b2a2e30a2c04640a98352097c0df80a90fc145be142803500fd45b61418084a2d7174c20051699012205a8b3c6e906921c9a8b2c15b011d458e39c8360a2c3058c83f515f8afa143a1f7c5c107dd4576316915b8c561b328acc0d101a61bd418051578de60c1a8aac75b0ca1454e1f982890b7e19ca8a8c47107e141ce0d49072a29f43ac366862d086945367ff8672a29718a47e95149a1ea1fe402f40db846e287206ac3f320823e92008c0db002203528a3c62f04ee0952323c647086922be45788a70b41451632690df8eba1d5487590df0d99450e2d685a721d6143c2868755205145060ad808aa27f1f94406513d9126148289dc00907e544e63ab86cca26f1d6c3265135868a1bd418151338fb21f5c399878aa2630ec439f878aa06316b4818512f85163e92896c05122570a5c04a5129812601341974f9f8b2e193a089c1131f3d449e3f08817025144960d68258a2470eb486748718a422254438512190d61fb288fc03504fe01fa224c449014944763bd8536a17b15fc85e511b813e04f409551198e860d8288bc32f222b03a40768022a2273e84045511190321ffc045510f813e04aa886c7fb0115442e7df8090a21309d442c801300fd441e0d4824690b309d442c51058b9e0fea881c04b0045440623c83faa1ff069c1ab8258a1fb0d1c18050fb8fda21ac1f850f985163ed454e4049809201c287ac03b1f6d16a60d785a8a0e70a4c1235065813e04ba811c5c107e53ff615180949fa7173c3394f978076022a2d4c5a90b9616527c6c2a3012d3e2e02880989f0317440ff4a9d85160922477c15b2092001c04548ed8b9e0ffa473c21d04560cba470c0510125237e02583e121e923760228fd291b71c147c548cb8922408a463c4af15391bf637d8f808b931bec2e445c78df6171a239c6fd08e51dc637e8f968e1f1bdc38747138dee1c4a386c6f70e191c4637b87108df31be43b847738df21dca3b7c6f90edd228e2f48f8c85f70ba417d486385e23ff2423c863108d2076431881c9007218c40147dd91ba1f72417c8dd105d222645188889153231c45448bd91c2237a453c8e1114d207e473881e9133226447748619132218245ac8bd11d91f8646587e0911b232c446486f919621ba3edc8db0fb5224646d88b48fc7236c448400d8fc600323eec7dd00191f863f0800c8fb71f6c00650518dfe4142830c3a120c140d63819034a00b113483242b78e020ada305c60b20093ffe3818ffe9fab1bfc7ea4aa18dfe2a82201c3e108050fee1f083fa9f070f847c147838e021e0a1b1c2f106c51e2e380878a8f0b1c043c2435f85e20d7a228c3e308a11ca637f87288e4b1bfc39247238dfe1c8a3c4c7010f11029617a80a48e4f1bfc393430385de0c0a2efc7030bbd3e3e3818f8e8bc71c0c2f145db8e06176a2eec7030bb9178638185e088030f8420043fd87c20ff22cac3e50b2906d617981b49f0f1c147c344838e0a120a245c70509151216382848489131c1424446c18d8241ca5d2c4bb17493fb613d8feca1ef199429188bb112b22f444a4feb84e63faa875c4e921d543d601881ad004543ce14d832e917f226445f50f18eda1992877c2a30ce501260238049065d437601380fb00c123260a687f7805a020203dc8630fed01e603c800f00f5216631a829904a91ac607e855903150c4602090dc844f0c4435888c910b1) (ReplayFast.packedGroup 6 0xbc402e84cf09ca041c18e823b055605d40a685130f920682090c8ef00ba0d5439486ff029a2324090832101c643ac2e58dd5034123be3ac86e7029a144a3e9cf9d1f4223ba348c81910f919e67c992370fa516561ea87d889fb3b640ad8d168963082417c81c8895b0be466e405d829a0172255c5a721d5127604f8de2892b0bcc0d990ea847708ec5a4405da4ce0172206c42b198a334465e8ccb0a922e6c2388b8687a7175420143af8d261a7c78c423b88661c0c380867880bb067488c805c83a31bd4182405d9a3a0204272819d00ba446482c801303a241f415282990fee08ca0edc0e900450176040819d0866004c02e80eda232096202ec1db00ba06742728013075e05d4077832d064203b421988c9034a44643df87c320fa144c54f8f830b2a1884875842708be0f4c79141db833a139400983af02ea0cb41908433047643ac2c481db0b4e19cc14480331729076e13e81da80bb13940ce8013075e05d419683210866017411d90eb0b1219c211dc7590de2144a02ec19d09ca004c1d7817501de0cb419080ed086619d4338920d0532017427e875921d6172c0d287c909ba231c11d405d886619d4144920d0ce2139482c85130f9e1b9c6cd90eb00f2172c3948461195e01745118a211a8618fc50f405d881a360c02e8d430d2227a2206ca6714ca298c31f8d42875f0ecc1d7907c87a70f4c2068495152a125c54d4495893e12645c5440d87a62e1c54984af17110f4e1e9840d154612ac552440d896212b45ce43d3892a126c24e8aa684773ddc21c8f5c81db13940ce9059086610bc2f2823b0a261d6488c926907a605d41908329065a03b407490eb169206cc9358299004609642068b930bca2e8c3e481a4a4db412c44e4ba389ba108a5c9c5e50866136c39481a50f7e19c42c485f8881b074411a43d3864e0ecc5a4423b834a2e8c0ce84e909ca10bc1e6923724d205d4190832d01da03a48758b490366008c27283cd02ea0cb419090eb24d60ca41ea83d309fa139c20687f707aa0f4c2f2823b172549ae2ea8f829727179421384e11baa16245c991c7a38e329c2088f00a38f102420b8ca49727287453285fb14c510362f2872908d22a7c01780371f0608dc216840d143a2e4c5324ba389fa067427286b708be1bc437387d907a60f341ea8175065203bc07685e5010e232411a842d07fa177c59f4b8f9e2a056c69145f98bf22e3a348cba3013e1a42705c20f0412321a6a1cd431c153df636b91c6918723444614efd8be62bea5c9c6050be22e4a6fec71d084213826f8c7030e0219c259fc40d167d374e0148d1f8076018a68ec43300fe004c12c4cb780a60ffa5cacb95196e027c6c28cb9887235ea5cacb95196f378c5cbc4391bb12e565ca8d851e6e374c6964b95887235ec09d8f151722348a348ccb7172a2e5c6e98690996f49b434c8d1d1df6374c6ba4b9b880e102c665440d973632dc2068411197d32de5cd8f49083232da5cdc409082e104c65c4b6989ca2da468f8b9a96d32da421c8dfa96d310e46fa8d491bf237a46328dbd083211c417c8b6883b7076c0924dd588661f0c3384d9b8c22132c3944d3b813e2e425cdcdd519de2e6c6f84d1f89ca347c7058dd50d3e37f268fcd431b36027c77e813b1722347c34f8d3a9dfb3bf434f8f6a9b3735dc34f8d9a9a8736a47be926b1a8549b669c8d991ed249ae04f8dd382762e425d1cdd30d3237ea5cdc2cf23e23e92348c6910d26346a5ccc15b1b012e5e34886931add2e5634886931dd92e468b28b4b9f3641225a4d07d0c6e0bcc8754a9f8cde1f3a463ca9f0c021826304849909262e6a304cb99094a2e72300c4a9118e127c5cb45f98c12180430385f9169518063048b4d0c022e8a304c6030c1217f45a44b8fa4d62e445c785ff17292e462fd8605172149ae5a08b430bee2cf2934c70509ca03bc0ba9119063a0ecc31b90eaa4cf13a41559267223241f4009907aa4cf067c91b90a6a4cb01447f05263805a01ca930c04307e546be14791aea4bf03b407180729f5301cc03a81f11f514976039807520d607c4084525b805a46da92cc76d0a452116422881aa4af11c492ac04307e1494e3178258a4a301041f8524f81ee04d404f80b1100a3e848d54aa18c3a132c550524d8da61c2a925c05d0c1212c48095249804639340fa832e8977111425d84868e6b1cd439b8434a48f0e843b752458bd21bf2921c2af02c2025a920c28d049148fe20f804b11d948f60a6850ca4771f5c3ea86e315413fae31a8feaa4731b5c3885237874a433a91ac051012948ce396876ea463128c387522f8dde417a5c6c0ab01fd2cfe5c68b43167e17a459e4b8da45e17fc2f98b8ca45f2e4c2f58b90a45b18a432847878e661e1a915c4e5086948a688c907ca44f1ce412c52258af247f2911c50701093f3601a8fcc8a6f419c29b83b70f0948860b181a2a43f139429c521d8866193a41bcf89114e20da90dc56f22394866019814f00fd45d60139174a42f116422f915ca42b05348b64117822e041c1975113a2261fb2909c6ff0c4148460d387dca2b71954327873522b5483e0b18092a41b1d6c2be850f241710cc32652098512025a903c153210548160d487dca407200c440510d813e443203dc07b110148062728536a3ff1dec29e51fd8eb6142a8fdc1a9038547e6437887aa29b))) (q (q (ReplayFast.packedGroup 6 0x43a295dc3b305654ae60188229035a16bc0f040178222005a95bc11508454ad62b080f903094ace2b08b86a56309d403f52af84fa01fa956c83110814aae05d8022a20b11e420d9104a37701448dd52a9807646028ccc0512331426e1f1909aa54f054c049473f826a1cfa952c63504ad460e07b813523054a8e5a987eca3c70a248f1483f8c6a20fa950c62f04a94a7e103803b00524a6c031529d84ea021294dc7ed25333e848b850238812408a94bc41120454a560228ffca31b05648c65293849e0eb4431466d8cda10d27f5c2991fd5468628c8770819b1bd406691a0a52307bc32d86fca51f0cfc386528d867e1814389528b88c20c0a93dc39d24f52a863738aa0a5131b44302870ca50f0d0c93b4aa38f920d3c7d746d78dae2a8a942c3b50f111cb639686f8a5070eb433a528182722e7293fcfcf049149f611282e6a323464483947318e621be293dc7310a361be2394c6e90e5149e61a483028e530d24394500f86921ba418040cf8dea033c80748399072084293bc6ef060149d61f083e30cdd497e4848022a0ab0d3c3e19054a4bb15843468440821f0ecc039807524be497408781f1065d40f6017903ca4e71dfc0b2853aa4e33ee402190412045200e401889aa4df0d6465e88692481034e1a8832e802f00bc00b80d2a4d7023c8f882cea4d3108479e526784d6234a932c1a91f61495e0288022a41706a4125520984d621d284bd0971d5147f687a828f23b347c416651b38d9a42ac1f2922aa3533f946c25187806a02028bbc3e124c934761df8d1ca1af435c797510f826a443a8b5c163210d454e1a382fe8fbf1f7c425466780a2199a82dd05b0119449623c9200a243012c03a511386b2092a884c0450fee063404c50fd8066020a0bdc09f00d2205442f80af025205ec1c550f7854648d25a4c2751691435e21b8f18a0fb05546f1505b900222fc3324fd180320f7c1ff487390e622fc3304f87805245da7c1c663108f211c460480780960ffa032c065100e02ba7bbc1550259375600780829b3700b40414d43808210447e8912120450876022822b043a41a404c4d1d8e960e32665c81b0fca092a65ec359027e04ba609c8c9174710dc7974b9d82aa46a40c34b9b868a0bfa5cac14521512e4e02888ec843308640d581dc8b5716cc2d586cc971b024c04a8153051243da333c87f10ee22fc3f185230a3e054c237809908060a242df866687370a4c06542eb85d60e6c42d4b8b82b208ea5c4c02d23652e1e34f844096d309ec8924b658c5248ac86d843496b316bc1428fc096a7010c7d0886b22a602325a4c2970106003c04a4875877a0b4a438d2570086476443a43f1881e0104238887107e12cfe7ce8fcf025a09140a99208964f0114857907f23a649721f9c04107e5094e0d682529643024c0d1804d009e3dc258fc5af0ca92c662b0841501fa2b1635f84409587058c4704ac184ba020a553c4e50ade47f2552c4e520d90cd619a8b8c8ee3037c3b84aa3866e1c3a54fc05522d50d6e0299186844f0d6c1134a9ba312061a00ec01d0026035a549c21120221c42221c44308ad299e7928cb1082a3c62531c07b0881287e350844094230f8421a48ef8282361235fc07b00cd19e602883fc8cdf039c2434637808245422fcc13b05f227c2128c2510869165650184a313f513560aa8128899f056c7cb4495829a0212206c4d520a10e0629783b70f110dd66828d2d0b3634aa154c381070a0dd45b2412182420a94560836715890a96090836b06e22d5211dc03b2226018a0e8c15b06b22c620b8c2ef05ea05c20bac5cf0ce60ac4028840307fe106c242412195862d4c1be8b58820f10542078f0082033c0c02ec40b1e21015e09087590a02017404390fd1fb2048428084e900ae48dc88c81a080af04842808087221223243ac875b0202015c02e84e51a3a08ec12e8289054a0aac154817503a21c0c33790eb0fae172c2c485d507723dc411b842701ce041c2fc8caf084e12520e8c4e500ba04843ac823b05560aa40ba8501086619c43df81a082eb038c0ba41218202015c02e84e709d2165409084ff0c6e232404386791a3a09f44778fe50102004c83e82a5046607442348107099a3dc435f87010b7642c42fc8c1883a3048427f805d11de020400784e5174a015c2748637010e074433c801320fa2a7c201859511920a9411982891fca064c84383b91a3a09f412e845f0de2109459f8627081a125679184cf092a2da44fa8127148d23be02b87d883a303340e8463780ae01741a687d8899f103c784449596422c9c24b8b1e81c3039407080228243015c02e8513032a1f62080c6bb05e208ec155805d09ca0404090810d180a0c8418e817517762f346098c0b02b61524508412185e21aec11d82ab05320a2407a84e5177600ec04687fd20a62fdc5e68c13177e009c04f805f1722081c099808717c904064648bae819700ec82d808c817b305c20b8bae80af017427384e5086610bc37f835511de1254090814b0216043408087291f0e133c28980cb017a008c31b8a6300ae173c88286730c2e287c9058c0514cb10e460e4a6388660aac86b8b4905e20cba31bc4330ba20a9433944cf88661f243dd8e410cea0aa40ba81a082431bfc477805d06aa10cc0908107099e43ac50f86371f2619d250fc2a505520cba267c8ef0242) (ReplayFast.packedGroup 6 0x4e2e134938aa77721a409453b9805a0114470842301060b5403a506b808a48d404c842320d5451e14b9146a5730f9421892b8a76f2054449852280f3454c03c4c438ca2195431585b898833104621832ea3470f542be81a48207040c8d14f758af21d6c3ea46c78aa23dd235ec6bd0d8d4ed6022809905ca038c1a6811ea76700ec8ba53b189ca40aa9d7c89121e14eb692481f9065d016e0df800700b602ba15dc3170575489e91391229eeb158c7ba42bb862a0aea9d5c6e30ec54ea641781bea22706a488952c989ca052c96453a782ae33b2288c4330a214e961d282e4a74706c412d53a18512441a9cfc41f07f94e763a886cca4b3056c92c539b82b23f229ccc3ab0ce94e5e7cc8248a70310849c053958cbe1eda9c9cfa50cb64982170cf8505c14e4610691faa71f1d1c1c7536d85de4db29c6c29921813fa60278fe8a7170d64125800b02514ade071811aa44301c495b8074a0d30bc4179825a97af13bc21a43cfa5b20a7c2ba81630e32483c02783ce95270cfc54943cf822e41a41e7922097ab2f545eb832ea7130be45135387809610029c2c35b0902100a82ec03b20b94d760a98128833f04340a5846126ba067a9c1c6ff0e021f5a65bc1a501c60682476c5cf11da32dc9c18f84a2671c748995121883e4482476c5cf11da189465b80550e3e0cbc9c1c2a10efa19da41fc5cf107d40a622f9028a7031c74313537f808a42bc087907ea14f3e4c85353138a9a4c4a9bec2290062107c46f80bb00ed4dee1ac927ea50f107446e419f8af611842894011821a15ec0a58513033e4a1c00841af87ca06bc01153798ae611ec6fe52cf8d2e4b3a8ffc57323fd4dde1558098a6eb122c26c537391ca1dba222c44509154dc6088846109c54c6638e9318a6df18e412a536d86860cba9b5c56308813e8e0188fa28e431c842705369a46a07ec95d413d81f604f405841e78b62079a920c35924814d9e26181a28e331c14380853c83cf0cbc0f387190c414d963df82b6a6c7033418186ef0a254d86362878aa6bf0e9c1ec535da4ee0042852c13701ee0be4852535b877e39229abc15726ad4b7e09b92df21664c3a9accfb121124caa851c09b214542d60ab90b50e7d4d5e09b8182a6ab1834201535381fa03dc6c9530181f24c029a8c5790a1d4d3e845884ea69b2974540934b87561e22051c45b014546ce3a9875923654d2623a86cc8e831d041b153478d122a629a2c1570a454d0e28584b90f9d4d062ec8402a67f04dc96fc35925bd45f609d90648147028c8be533d89ca4cf2998d33108594cf62b7850ca6770d64096466987c219a299cc3bd26554cde14692faa66b11d488e50eb88c215e4875850ca6670d6409b8ad8a3df13948f7533188f2100a997c5cf08054cb60a78510a6570a3413082ce8cd319a491548af8b0e22bc2e3532988360ffa993c35904914c96192832905654c8e1468a38908b21140944189878a158c0c45321839e2e6a98fc68d121d4c76016828701054c6e2e092f8a6331dec2b987d6a62f1a849674ff388423fca98ac2ab01294c4e23892fca623038c19748d384de234a987c15726114c3613391069c97154472552fb84c24bea985c56108814c2609b90a8855f05a41578f8aa60f0aac85753058fca20d48fd82c1220d4c0e1e28553030d174611085d10c49430e3bd90c283cf086c0f353018282062a7f4c5d11fd1204e07b873f026a027c40952ff84c204dc1ac924110d24b7a97ec1570a414bee1de8359059e49fc42452bb91c24aec91a52f9851a198a97bc3c505a54bd63318891109143ae97a875921d54bd6287851308be43aa877c62921dd4bce1e08186a5e30a7c04b83a905c5059e0268166a5df0f842138902a5db10cc32850f3809e43ca975c05111c2057c87952e98e061c1402884028d830a042d782252426077c17786c0a5cf0a7c0b080988d831b0414d829f20d24b961e7822d05cd1b0604a809705c201340b08f84845718bc13b864e83b71c0c201406da46a0a7c4709295008a08bc11581db00da0ffc1fe86c101de3e520edc22b045e48d414f829b11c20f8494a80451c9a237496a84030e060f7c0ed52e38c9a10cc28552e198ae319439f8cc2a5bf055c09652dd82a61dac29152db8af6450a891c2592246095296cc163012d077600a802103b94b5e3798300a2531ad436185b8a0d341a489452d58e0a03bc19752138e06484a877c5cf21dd4ae632785b90dd61942948c7db0fd9076e02288e700da076a081c10321b14a263b68a80a4df038c08f512b808a44aa258c02b096112de47084b6a3230a4c8c842a984c249ba152c2a9054943e602190f89eef04e47bb52738aee49ca083c7a325110406083810080bb103c02e524f804e493a300c0f50c01015e2be8056a4631b5491851a184f64ae2247c48f23411cc62f39290843300c410c439d873a1cc291cc337247145f6275917ca00b04f48324b698c5e2da2206c7c7081912ee07384ba8b5318c42d44a878e0a4012542cf9b026129865428a610f4e2a1a969c7db0fda018a968c29302b24642967c3c5059d4b361d382b8a5971f843fe4fe187c23f82813d0270ce10f261e481a0a59315c428652c790122092962c80b00194b0e016807ea583105486e52bfa27e02ba95ecfcf04950fce20583f2a34b13948d24fa780623e9a874c02f008a)) (q (ReplayFast.packedGroup 6 0xef41378a45145609e45f5835917992fbe7cc930c97ab04d495a4bcf881645d25d0c62f17412f26428906e97870bc41778a3f148a0dcc52f4bb9a3e2234a5d9ca1b037a28fa5d0c2f305e209f412c40bd817a29925abc1a9161f00ac872488b805a222a121c02b2219048e09180d0817b090c5ed80bd17ed2a2e17c826516ad29e61ac8b0e817b496c5d78ba1086e101492d828314f20c4c19082ef17d602f4607921910e62efc08d8be505f2099407b8a8a9743496c1418bbb175e00ec5d08f97086e1ff46079053243245d45df4ba182aa2f3253cc2f305e209dc929424384862f6a4eecbaf08162ffa121cbf714f23ff40078243177e46dc7ec8439086e30d2121c24317ed166617c83591479090e03683210626029c08d8a791ffa00e4151923516922ebc178802701ee27844ee8bcd17fe2fac04f840b0486166253cc06d0d960c7c18e831305e60c8417a8ba102de29e41f08051237e008c0918033006a0bbc5d78be5177e277e07b82f913bd29e65a4806d06260c841788a79177202745e78bef1792046c5d98bc297933f6421b8c2897730c7c18e831306422f545dc8fd9086e30e25dcca7916922fd4036831306420bc408d8bc9176703dc1ac89e097430c7c18e831306422e84049800f236e10e46204ba191c20274049800f236e10e46154a7980da2ee404e8bb2945f0a8c314867291170bcc17a83e12205221e2d6914e90e7089414085af163e077c313875d24f11c7e20a90d08dbf32a42098cae8cf7105c20a8f228b8b083403345c3904206122c7c3591d3d12ae3ec87d50e3e1dfc197448581de1212058d1c9016111ce2c785dc85ef10e463b42ed887238da148c5ad0955071e2038ca8813b027401991b71fb2044c0e3420b8b822e84341876d10e50276036809d18de02746a88fcd013a384401480411692386c132820a848f10dc718420b914636c204ecfcd038e2d24036809d145e082c1488caf08122d241f3806d084e322c1238cb0852301b463f420b8416093420583e7084e3cf4753824785060994516420b9ab246c473a409d9f9a071c5a4867b145e02740e2c06d014310dc655409d8bca027421b8d7e813b102c02080f7004e45d43f787ed20a601a4417886b10f60fcc92884370df617142e18e711d4606a412387dd0cb60a4417680a1013a11042b0855108e6221c44588a910b60bdc10581bf038a09742cf86df18060212123cfbd035209941234a2f8872071a33dcfcd038e2d241f3806d0cf6102c21c8a2e8cf73f340e38b4907ce01b421c867b145f478c62a8c7f0cae04cc6308a2f050629e46458265271128be9df8c928cf719ec6ac83e71b0a0a0c6a38d5f04ca0d645168a2f145210943448f930b7a36241e58f748cf701048ba87ef00d219ec0428283225519ee02091750fde205403487f5004e482c8958283214a19ec6e1520b826639446dc835920c9478e0428283196119ee17c82650cf544ee3a391a4a257009c73b90a51bc5228e0d488a2838f3f340e38e6ca0d70d1c9b14d438ada11d429b4c078af21d6c97192170c99300e09980b697471d6c32a4ba180824a5a5b6c157276e1cfa53cc3070de6403c18382ff068a188435b83170bc5239e2b18689088122e63448cb48a3f225428f48a3813e0d643f0884124151f6e13291128b331f6c3f69174838f071c0368f191c5a329c0208b4905063a7c04181a9006616646bd467b835220d43f281bf23c6441a2ceca2722a6276a2ccc0291bb2429404f92c4849b00a41068d42838f071c7ec8202844f002c12641c79c5a01b47368d7b194e01045a4912b038d080e21d8f12838f2d2474f806d194e00ac6038c03038e42946ec41c785f206a4015880d100a20d43f287db038e06fc986824b014202742cc859d0406082c148822684230cfc10845e18dde0c1a24ec35918c1017602e8ca686ab198c45b88b91f7a21bc89d824680db3f34036429f902a443a036c06d1812496c21c8c20843b4bf439f406da52a01b492d8f4308723c6a036c06d043a3f6492d8c0f0876307210ec2ef008a2f945df8c0524b600b460e8e4d0cfe0be44b9411388722e8a036c29f00d9043e789843b1e3101b6022806d25ce00b4087811300e1043e02292e7043a239a036c06d24b639dc03684391cd901b6016925b0bc201b49438f0b08723c02036c67b093a4ed40168b4924b60114092810f20d63c646c28ea911c201b4144868500e249bc1a3834d06aa0b9c12e8f8311460be45b6467b893a4ed42cd867b24b6049453c45e1a4b6127402293b517423c6404a86850b820f9c94a829b0bc229ea5d0c49d276a17041f3925b024a011433d859b012a4a5414d85e117414ed692d8f1708723cf2087c02d008a108c835810f27714bf697e881d903a226a884c071062e49ba7c1cf83220d1276022822f005a01c424e92e70227044c14d9108893b00b4560849ca25739b41338e9e893b08bc022802d00e203d49de8b4924b644ac6c28e771d5238dc9da81a90512091c4208809093a4f0e0158141278515562b085551c6144ae21c912aa7870be4057512b9c5a39b46bd814116923a7c83f912b1bb2054c421809f06b22064094512ba25642bc9d08e9ea78304ec9dfc359199706a41328ccb20c9439617c81c6853f42bc83f8d9b053e439210ec02d06420cb410e82d501054ef611784212159) (ReplayFast.packedGroup 6 0x4eda56ec05526812b6e56d8ae309462b7257ecafd018a3f348a94c71868e48da57fc42f0a192bf688f8fe322a52bee0f58a9295d7027463847718a3a1dc2574c67b1e2d2aee7c2862692571bfc38087ce925316bc31349278e961d247974607995e3c242058f168bdf17bc5758ab5125217c45348ae88bdf17bc4958abd14d217d457d45ef8c0e17bc4938a6915752afe55f8afd157617b455e4afd8c0a3bf255fcabf15fe17c457e445188a21d1436653c78e020eac9b653c5874e1c0c0fd936ca46f0654062811a8bf7165c91b85faa76f0c0c35c80a494d307dc53452378bfe17dc4a145fb928a273c2fd89c484e70d1c13993b7060129a60fe92aa89ef13e427b8a688d7b084436886bc8ed31b6431f865f115d1af6808870a852b0cfc1d04273874a16f435e8347074a4f141eb876904e60a549b792368d7b0d1c1d286bd246d4f160ca83a5010e16f29dec04f01254ee639c923689eb281453684f514ed19fe2438edf0cfe3b4a243c6990d023c6a1fac3f5090d4ede35a92368ed306ac0d68768a5570324955413d804e115409e51db822a476a89ec46f22794ed608a804b083a498a9c3c1350b8705543e985c28c6718cc21a502b90f61102390c46f0b7e4e1a0b2c4791fc240ac0b28720a74b0a140f052c988c24b229cec14d24193f56813878684f718bc13d81ad153f489c32847238e463f54371864c8e432a7c1ad81170e414e460ac91ce81a70114876807300ea310407280d2a713215c33b52a585324a929b1c1cf24fd4d4637885b8a6871bbc18153298316208c44784fa874319743cb83a10e1a23943b952018e761e0a806c1f105713fa63ad851280a715b427284791fc240ac90080532019398e3bf83b30a7533363178256839307248ae87570b5a19520e4c64f0ca216b42d3939c838300a402f4005839200140e04c9b8e86448a641cc9b1cc63fa46414c9b99363bdc1038ccc993708241068c9aa2274cfc40d87e522254c161ac8de288530f8421452fd9d4e0d646f052f79b720d6472852f18d921b0c2774ec980524e425ebcdb106b2386a244c6b50911164e01081b50d921b0c2c98bd69c0f05640aa8e06950f184c81a44898d8616ea1fcc6571f1d03c6543802307f203c42444e0d9c1a0d6476452eb8b7a0eb49d252e383ee16440da52d38cb63cfa962c323062a08ca94bc28b179b45c412f8bcca52b056c11d513da27a446a8fcd1f908814a2e22f91a4a50f04b44348244a4ff0d1493b526fa2ce0d24945524d8bee4932932c1cf201d495e020840b25a53ece01482071f65464e1038fe9841e39d23cac15723251afe10786be8dbf1dac3ca42f385e64a1a33dc67b0dbd086e10d8fe8802311840085253831e413a409c0271025392e0bb8e4a8c134ba497546018c02182246ec2f311b9477e2b891dea453097c932520b80a24ca25efc281163d041e19f8106964f02f45ef417b828205ea032c02700c902fe0168b26806f00dc05f51bd886646f231bc40f0c6d478e12f9304a3bf139491e503d883a40f206ac0430ef619d433882890b7e03528c9c73f0aa204d407b919280c700a41038062910f169c4434dd3840e374a8eccfb1000a0c42170c41b11d901367fe804d05464bc4170514d9ffa01448a640ed84fa18bc0418435002603b235fc69f082e03f435f930a97871a1c5e150db8ce2409c86d51c98d3a4bda866d3150c6a0aac00c801b086a48a404b429f853e1fea822d0cd0ffd2e16820925489fb13f46e541a3874e0ecc0d14795970a1e548e49044970b1e5c3cf8791170947263d8879b0f4e2ea28dfc2d906964d7a8dad1d901192eb61458bad22e146ce0a191b4a34f056482e4f9b82b6446c7cd8fc8a2bf0154239514f82ae2f54859873ea2571d6c8af5103880e21c2872c75b26a142f63469336a113214416744758ade139488e877b08ea46cc9a150798106004c8914ad989d613b4219877b245a193c338875723bd2b56022809895a70d6493f885d07150dbe0fb85910bbd0a963028f7c82430484152836f15a60da456a436f86f60dbc56c40e581c6039404950458f1e297a224c4b909960ff2074c0e9018211227e3c4e5223a41148414f758d1a3edc63bd2030881310604a83b30125149e293843498731d6c916444d82921fda075c44d01d6029261ac0bd180930ae1d28744985310e43654c1d80a20ffa607c09f03521f8440b8cbc977f06a41ac802b013e469c80246cb983a1b2c5df80bc979b3e648834bbf9fbe3f945f28bbf0b322f320efc281044a16bc0ef4c03a4064712179c2f305ea0f8492b4bff8c5248aa5fac115084242f25f5c23500e12f6e20a802701f6032a02dc00900b52f6620b8fc696570be45954bc39f620a345ddd0890599166617882ef0b312ece83c8440975b47c41654bab807645c2532c97306ce261205ec0bd14ca1b2e5d08bea817b02f4365823f057a0c7c18e8bab17760ac41458bdb057a0c7418983d7077a28d25d5cbdb005a0af418e8313008a39341eb8a5b877a2402262c4c508c91b2e05e8bf50d960c4c18f82bd04660bc41778a5b077a2f641038a1706ce286252dc0bd17ea1b2c15e831d06260f5c18f82331436081c5f246cb857a0c7418983d7063e08cc36586bb05de2eac5d6826b077a28ac5d98bc314b6192c2dd4bf5817a0af418e831307ae0bc47ef8bdb183a)))) (q (q (q (ReplayFast.packedGroup 6 0x78a52ac7510eae426a529d2c52141294613e862f05564a8412b80190042026488c906c910b097c4424a4d840e00a439645c5882e1712525c735210129262a99258890b14cc2424a3b83d60b0410846fd83de197c37e40c5818a454a1d1c493074528ce1df826b059d2856141807e827b027c09e4a0784da081c08f4531889614c42774a05869607c41194a0382b62a1426749ff899e056c04f91c293f31fec4fbc815025927be219917908b927ae3178b691fda16bc1d691e50ca503c601680f091d731040b745d980aa17641ff48898b8222161468f8290730a243f5c27d25410d5614683548ee30a1490c4769977648a23a2c27d1b351cb601d8d1f0ff23eda08fc68123f90386070811e8e4f012c20e8fa68df310b433c46db8daa12443b888850e1d1abe1d991168d530ecc988451d8dce12e439344578d521abc22b43a38a3a0e8c3b8872d111223aa19ac6e924f10c163748349060905f625280dd02fa0cd2359d201203e194232ec02d045e4482303c62f04fa488c32845ff80664aba2f7c6cb1809166628184648ad7222c61345678eda2db228ccbc50b322f42289c5ed121d13e62b88163210913de2cb8b0e89eb010c8114451877e0b3a214cc2918090e7e21c8c04872330a45e8432b9f4a47c49674295807646d2139c28b17de44ba0fec39f01ba1faa0eac745213506be0858a1c835719442dd41938de616ea093c6730f09042e8e38606819b0ea41d38ad481770cac879406b868e2bf4035832307ae065405d8fe322a6073c0ea807e81770d1c57e806b06460f5c0ca80bb1fc64052064c90f11f60b0447b40bb82160d1c57e806b06460f5c13980cd052a1ba480790550606043405d80c9024e06ac19581f9035d049e1bc8a19149e0b0451940c9868e2bf4035832307ae04340d5819503360334289832b04e60de40d7923703fa19dc27b8a55149e28cc32e8ef881770d1c57e806b06460f5c1398193032a066c06685130216294c05d84f5019102ee1a3806b052a1ba4181900f035602ec51140c99ba2049c50a40bb81760324035832b122629fc01182c1246e28ea14ac34715fa01ac19183d7032a066c066851304e60a542148a5304e62944085827314320d1c57e806b06460f5c0cd827314962bf41a3806b06460f641eb817709f21b6c3c684a30722233446788d7115a22f4450856b08a23bd40868d7288a30d1c57e806b06460f643c681e904e6293c302869905821a343a78a330d5a4f142e38a4c8853042c1bc834715fa01ac19183d7033629dc1a38afd00d60c8c1eb8193142a042c1398afd068e01ac19183d7032a066c066851308520434541442995fa0d1c035832307ae06549e54295819a29b40858273019a0a521cbc51b07461cb214ac3791491042e1a38afd00d60c8c1eb8195019a27dc1a38afd00d60c8c1eb81950336033421487470a260e5c08583d90f1a064c0bb8273052a27ec2288a0309e6128c38588cf11ae22f4450856b13e628044f5872f087e14643a789f513f21a642608ef488a31d1c14a878d02ee13cc50184a30e1642e42b34429872e042c57e806b04e60d1c19183d703260f640ca819b019a28143df89fb0d6611421cbc10b068e2bf4035832307b20f5c0ca81e9065609cc06686e9201e41543e48303036e06ac064810d0e5210a40d792370bde0e5c5028a0113de281c4fe876913fd17be31191d700fd10a608681ab065607f40d7410b868e2bf4035832307ae179408586e90e520434181410b82160d1c57e806b06460f5c0ca85fe82170d1c57e806b06460f5c0ca86f30606042c08685e50e5217bc55f842914d11ace4fb86d51405165632e924688a327cc47289f71406281c1cec4a30f3211421cbc4d70c2e1ca214ac6d50db62c0a0e6d04b073901ae77e8afd019a0a542ca8195245e417c0628c7107ba1ae43749153072e00c42bc91a5232e10bc0359341039a020a035c04b00d64dd22cac2951fb24f2a1c8c33f24610a569e686b307520e449b693c704e603341a385950dde48bc93b81b722de1d943b3878d0f961f243958aa915721be414a8aab159a2bcc5788aef156e49ec0f5833f0582181441c88e895732be45678aed15ee2bd455c86d50cba4dcc302928e852b1654917834724ee45bc3b287c90f961acc9e683a926da4f1c14a4aa9a45e0d1c93b803526c601fa37ccaa915ca2b6c5718ae10a361be447488d1249a4a3456f81d715610a561a39277245e00d403f91d726c6280c36a89ef140e239450089ed13fa17dc14a4595a79a4f1c57e80cd24ea0f740cd8195160a27dc24691670b292c161ee8195019a27dc1ee819503364aac502916713f613cc5828f72a55704349e54b058f4a1e4c582527585de1acc1938f71255649d47f145ff93fa280c2ff89eca5570bbc35983271ee24f2c93ac0c502a123964fd89eb0a36281a228c70b05fb23941ce41af85fa02ec06482ef255606bc217843124ea11429e8d3d11c6204dc6ee53d1828a04fc6d853cf85164bea9e6d1eb02664f2e8c3915289ef04cc27b84f49ae735cc09d8dd0a793051c09f8d48950704cc5298a6d09ea2a0c09384a31c051ace1a38afd0d654db657e8347074e1ace1eb936d032a1acc7f18302a76f024c1585341868e4aac01191530062046a2c8c59107be106c2f14ac985262b2291bc3a703f24db277ec3470176) (ReplayFast.packedGroup 6 0x17ae687828d1a2d16ae76b8ea30516349a0c8cba70bd6296c8cb827b0be21c6c93f919714b6240445e83bf1cb606443da8a64832300540408fe5032216ac6b5471b803602642188901077e1c6c74a8dcb0c260d64339898312ae261432d87ba8e370efc74a8dcb06b2261c3d889848bd709ec38d85af086219341b282f114b6218c39c832721361b8c2f5471b84f617c438d85af0862193c9b187ac92373a5468b8edf1b960a4c1ac8956917b0efc1e08e208f5b3744480472586ce23f238dc5af0d7710c4326465f886219cc307864c8be323dc1a591970be20f622fbc4310c32193a2f8d19708620f94010801b07c20c8c1d383ab07520e9404c825b23d2178c4878fa70f7623ea2f5c90f12221e5c48a45ab85f225c213dca5b0bd609ec2fb83b9069e0d2c2f885ab128d17de52d89d5246e17d64a189390f56251a13dc5eb04f6049c8cb8edb182e306452d843107ca005400f90df077e17c43458f3f0ce21ccc80590190bea24e44b5898d06a240bc48d45f5802a007c1a5834d126a24ec81789168be3250c1a589968bd709ec52d8127232e3b6c1df85eb132e1a8478b45eb824e465c76d8a5b086200849af83d90ce60e9479f825b0d164bf44c245ab8f46251213dc5bf024e465c76d8a5b0b560efc13d45ab87ca0f842ef83f5862e3f6a13dc3e507c2265481a893883bb12f42958482824f049c2f2919714b610c41f283e104f6243c34e868317ee3b7c0ee87230e4a0c5c1a7871b0bbe426c33889950e661eac4e641dda32e296c487869d17ee179413d812707ca0f840ee89d522323fdc12090350bf616ac4c94241939617dc4e041dd8bca465c52d890f0d3a1a0c76f8241024e0f941f081dd062e0d2c2ef89411395090621883e507c20fd20eed19707b1049e0ee85eb2142296c0ee85eb0be616fc8cb8431024e1a742f692231332409c1a583d8824f296c2f2827b03ba17ac2f985bf232e18f44e189cf132e0d2c09385ef0481049e52d84310ca227440e9878f225208d44e9832303e2049a13dc4311be2197a120c64b129e4ae4375843107c2426c7fb91bf04f61ce445e89d312c209044c245eb8bca1c9491b834f132e17c449c41dd8bca296c21892470dfe400c39186bb0e4a48dc38d81dd0bd617d42f887ab127e192c4a345f58bd6270c4a1864b0bea27444d087ad09a226e22f5c5e70bd6250a923c5ab214317a42f389ce8b570ee48cb8a5b0b56428291bc3530e4942862f283e3139e27544e2869d2232192c5fb8bf9214116ae1dc85e50c7a296c1f187070f621e6c4ea89c313a6192c3808733257217bc2d552318e02258e399909a92b3258c4ac522387c23b7c2e08ed08be717cc47b520d8dca16e28adc4d700e1197e1f083e50bb6300460c8c250b821a0c4e442418482197c75541dd87ca0f8c0ee85b922b51c962188ffb0e4a471e372864c8d770c4c35d87249fef10c41f290df1fed470e03a810aa32f0a0c88b519594b6402c80787332231445e00a808292a310c41f1864f12a21ccc818449d893a322a4ead11713a2273c3d389968f4b1e944dd89bd0f4626e23d2c7a513a21ebc4ea47a58f521e944e75179820232946548407194d26964d289a30f2226828bbd11913a61e6c4e7495392e21e844bb495192a6253c3cb8950a23344643cf87b113ad44664ce87971331445e88b899b0f46266288bc7b10f562752879ca5b218324443d18912a1730d3c1ed50a1a5721ccc2d55093902a3ef49c55085891a0f8c1f08911095e125c478866f120d420601080150036007c92f505f8de224122f9c5f31221413e00d8094a0473e844359392928318144a04fe383e6178a7d3c90d0cb224527b9c6ef03c53d6693f834523ae193277ec6f311f93bd64b5837312f1031e28280c70992119a725c9c3127e18144e24a5b94b63c7257ec0150101296e00a8a5b1dc246dc7254a5b95fa38ec15e8afd14b5392e21c8f4494b70f7452d4dd191fa35ce1b388fe98e324044898c2986fe23f2613c021002a16bc9d24bef8bca108c4814afd95fa3c725ddc1150842498a587c20101ea01c257ec01520f62bf2582c1a91607081c92b4afd886e3cca57cc3e115ef042c9774af5935226bc48ec3e307c212bc24b891d0cde269a319c4ed0c652bce7258f590a8e3d6a578c04b273d2bbe3bd90c095db010c0ac808b15cb46248544219862e0c0c10c49658d363b8245ecab71ffe19c2454c67b194e106478847bb9dbe2a1469743f58646177c81340e781ce13041fa46a986a21aa22d0c7330dc61eec3b04457919e22f444188d511521e3431f85f70fb21d3c1a186ad08ae168405381b705fd1d9e39c876692c725943d389628a7f039c071853e95c71b443d2870e940b0b645024ae1832a424a56fc34b05b60f5a56dc34307ad2b3e127835c8a1f13942874acd86b6100a3f3d19501311bee37d81ef03f90bae06e82ea81ff48e43f380fe957f0d0c1ec4ab9a09a413a55bc67103f619d2555c36f0bbe0f9401146ab8c5219c226dc4e309b61c5c9a445a5877e09849ac42818eb60a04603865125da16cc8ae84592449168e2d186ab0b492aa60ac91f2839b073444e4a8585160a3c75549ef94da3f12029d17700a51aa60f886a88a2327bc2884a83883a17544034a77a2560a4490641658af613940b2417386320c540b94a6d89ce221a534c3430696)) (q (ReplayFast.packedGroup 6 0x3c6a15bcf190d123d0a13dc43b1db9096e00a801f01a2132406c40d780ee296c48780d70d1e1a5478b40d79e7a1a6c78c40c38bf6392a03bc0d700ee030c100919707ba085e00a801b07c2488457b4191874e0aca093c4371ce1035e31e85ef0862035c32685ad024e01dc37f919721360d3c218842f20aa30ac1ec412781ae01dc8cb8a5b0f4a0054823808081af00540418077018608048cb8a5b08620f9401083e10c960fd406b8aa3069e41541ec935f074a413c33a825b0bc617ac311896112ce13443ce895c81af465c03b83f5018608043259213024e18f452d843107ca008400a83e10c42035c2f191e9074e4d7c55f831306620d3453490df04f606444e389c30f2e27120c8c3e3037a1b842d18e711156229c3f488cf05f6029c0c89033042d09ee4b989750f2e25da10bc9af135a1e5c4d8419181561154388892481af030c100864b242601dc0c8919708620f9400a801f07c20eac3998f91157e0f6415b8313069a437c80c80d704f60b044e189731246085c4d6427b802a007c06b895f12aa24644ad8217837a4002109cd9b18fd065e2c78dd880ef01dc4804191886206440cb864c83bb085c1858212832f06448cb8bf917ee049c76d80770186080421883e521be065c4c9899703ba309c72d41dd836e06f48ca896a832f465c5fb8bf907ba0f9421890df0322049c76d80770186080452d864f04ba065c1ec83ab074a07720cbced70e8e0f847688021002a0d3c1a18a690c42396c2df8197081a09ec64b8d6b1da60fcc0a382f910da217c1c741dd8862008400d83d926be0ea412d86750132246a0c8d19717f22fdc0938edb00ee030c1008a5b086200841f185af2062396c0c8864b0e72096474a8265129625441ee8617098a25320c8d19707c23b4403b8191061e266c52d83e307c227544cb860b0f521e444ca8991133a0fa40ee898e861f465c0618201024e3b6c26283dc8323296c03b8127232e3b6c0c8830f1342269482a90f2861f465c0938edb07c616b452d83e50c2e43cc4e789d10f1e274c1d58ff5157e26141b989728323262c30b89d480ef030c1008127232e296c1dc807703223b6c1878491098a12e44ea87ab0c2e268a262ced307c23b442058407192e103476a44b993aa185c4d0449180ee1aea187d197117a296a0c8c191018501de093919714b601dc1df8eda80ef465c52d8077061e0bbc377849121361ccc1dc917689230efc5fc430fa32e296c2cf830e881b005400d8ff8861f030c10082b700ee465c52d843107ca22f41df8bf91cb6437c0cb827b1ad60be44ba87b112e509ee00a801f021a052406841979dae0f8c76a855704f6065c3768464832f00541f1801f07c2035c06c866f032e26ec57a8491136509ee76a8ed708ce09ec6b54077818608048cb8a5b08620f9400a83e3003e1bfc37180771f5e459c8288313056e437c23280d7077e3b5c76a8d6b1cb609ee22a82f912dd01de061820100ee309c80741918592243a03bc6e30dfe030c10091970c7a296c00a801f04f60adc03b84d109ae035c2f7909b0e660efc4a98d6b05f2396a03bc0c304020adc13d8a5b232e1eec00a801b003e064420680d700ee0efc7698c971ad6396c20582f912d90ade01080150b5e078a0c8c6e30dfe18f40c88a5a84f71b8c37f863d14b6131c0c8c5ef2136197c399895303221e841b3898883230d9c4c040c3a32e18f452d827b032217d415b80c30dfe1b8c18785f10b0e131c25c84cb0bde426c32f873312a61664262893c8b33184c2cc45878be21eec2c3893b0c3a184c4d6899f13561ed41f489a9097a269a2f8c6e30dfe0bbc84d87330be225243cf89428be349942fb45878dfe1b8c2c386130bee4a4c2cf909b0e661aac1df8ed31dbe1a24532459f877e2fda2ccc3670f7625ec4c183e912fd161e00a801f126a131449e840d122e035c05583bf1ad513163da8942861f17d406182b71f5e459c1898353126a197c1b3893681870adc2fa819104f6049c52d843107ca0f8c1f0830f0b0e3e441da864f0c42187c3c3929326c614542cc833b0f661ec44dc80c30a5624c44da80df119626b43768503098916664c3836712e9161e15b85f122ee296a187c2b70be2296c8bb85f504f618f41f187010e6617bc81842b78bea17c413d919714b610c41f18939056e17dc4a587ad0e021ccc32785af20622f941358bf6856f17c449c85f504f6296c1f08997056e44644ce861d06a6184c3ce898b1f5e1aac4ca89910cb212f478683e9131d0ade2f885f512724d8c4b5864b13261b844cb8191024e18f452d83e507c21c047c883b50e66265415b87870b0e195c2cf88a5114e22b446785c706160c3c2cc89990dc617bc84d45998a2a0f8c3d7923913221234295898f1196263437685988beb17c413d8a5b0bea1c6c4ea47bb87c20efc76845f58be217d452d41918be2296c0c889390f76296c8cb85f1032224e443186ff12661b8c4a1879f058625245fb896290c724e44a187b112891eee4a387ab1285197e37f843107ca1ce486f93aa832309ec21883e500420644834825b0cbe1bfc30c871b228a1ce49d5465f832210c4010825b0be2296c32f8f930f5b44644cb465f8be2064452d9177086200847c9825a832317c413d919714b6064432f871b12b2413c2f5471b8862186432645eb8f7617ac54282931d29) (ReplayFast.packedGroup 6 0x3e9c32d890911f615cc16a83b50f161ad40d542d78bca243c055878d07ca0f84485861f0c7e178c32b86a4844703640dd822f122607f424680ab0f1a179438e89110da21c2c46a88c5119a22b448782bd0c361854485890d0c7e1cc435288fb0cae3e9c16a82d911f21f641bb8573226223fa0ddcaf907c20f9406c9035121a243c11181bb0bda179c4888491121506ee06c83e107ca40d4489890f086206ec16a88f90ca2191479e41bb921a243c21888fb0ce64b4a06cc2bd11ee244c06c81bb042b244448781ed820e1814466904b03d6085402c81fc83d702ac3c683e507c20c340f581ed091e23ec48689151f1e195c9194211920207fe1b688fe83770af40dd81dd921e07740fec3e1084a45e448141dd8bca23dc00a801b00b201d430b86111216243436c863f03ba06f447e81b7201d077641b81dc8377005400d83e115f2108c03a40d981b206ec0ff891083d3005400d81fc8377244c06c81bb091a02ac47b82bd0e0e1b4448787d10c0a123c0f441bb891a23dc0ff89110376181448741ff802a006c57c81fda2b601d20ddc0ab07a21e3447b82bd0da24a3c46a883b03760b5c47d81eb03d3404c02c8af8837723dc010801507c223e40dd8e75042207840f481ed1ffe243206cc91301561e3447b82bd07ca0f842f2871d121e244408388cd11aa412c46280d903fa1f4448a906111f60b5c47c86450d4a195c7c78fa6837706dc0dc81bb11fa4b5c48541fd81561c741f283e307c21f1448082e506da3e4447f86211fea1bcc61440d9922623dc055890f0e3a244408386d10bca123415e8021002a006c00f925f0fb21f3c1e8844311e20364481848f152606dc0fe860d121606f447e83010dea2414279845683fb244c055871d0fb21f3c48886d1091a0af447b85e5091e2a4c25188fb0036025422188f107960f541e8890f020e233419f86f7085210c4010890d0ce607fc32d8c2303fa12ac47a44a3836e23dc21883e507c20b5c7c888f90ca218840dc8efd0b75123e1f283e103d607b447d8f911219036648888f7057a101492580d903d623ea221c91301561c743ec83d507a2008400f80150036497c47b890f1222041c4678883119a3fbc36884a30886240c21f810711aa23142f282bd0961110e24684cd0982241448384f3091e110c47a80a7256d12c6055878d0c861a9a255c71d0f9e1c041f283e307c24b540b684dd21861ddc2f186cd0de21882251c01500363fc210ac33f042a4044083449187ca483214ec4e705391216219853684b70c8412d40ad875602b2206c48d15e90fd6251891c87d3098492043db84f227aa1ecc60514750e5e3c9839683ef07dc2c843a98ada4ec210dc2ad04350e16225848486d70eac9b240a9a70612aa02dc83101510006000805a866f099445143318cd2470214ec6c51a85096e18c9384845b15bc7e341ef80964df20eac0292149065609a90b4831f09ac25840ff87ca0f8454340d987ca005400d83e11f2218948e140d783de23ea068d081033223ca056c431085e0c9c1d281d48157035c0998afc8133351c09b8d5080ef08b404c8077032a035c0558a5b12020bbc37792310f360dac4c4409981ae04cc0558a5b002a007c1f0809901b2034437684bb015a118428180ff131e264424b8799181630344b1899c815b035c0998015003e036437680ab00ee296c1f184650ebe096c3998331031e264204cc0ab00ee0a744b5876514b602ac06b8337133a1e644c88503131a02b41c28371129625e494987390036351c1b08137125a02646a88cdd0ae22e6219bc3711f2625e214eca5b07c61ecc3cd87b1053a1bb4235850313710a7603b876501ae04cc52d842f0a1a0a741e0837d06d635444bb89690ae2215a14ec29d1f260dac4b480ad12f90a764d880ad12ed08b606b80ab133208b41be8974845b035c055899900ee06541b58986832b1bbc83140ff8f661ec44dc40d7845a03fc06b88f30156296c0ca89d50f621ecc28389b8832b08b407f80d711e6296c0ca8507066e26ea0cac195045b03fc06b88f300ee296c11685070b420a743da879f137d08b607f8a5b045a035c21786e9066a49bc996422d845a244a19bc7b50f66273a198c331137e1e6c4dd43318f661e844eb429d93a61e844dc422d8f560dfc4b941959222296c07f87a71225063e3cc899c81ff02ac48040d794b601dc493891300ee1d92055c22d0156066457e40ab866202ac14e807714b61d9449389d1137a1e744ec40ab845a2bf40ca818f02ee035c2f2807714b61e943b2814b0a12405407f83a9137625c4490892f13520cdc06e84a901550ea63d7891081ff26e44988923139e26b44b980dd066e128c055c0ab01fd0a761168afd031e01dc52d842f069e168414e82b72696274429c89270a3a142a14ec22d20aa10a403b85a1069e0eac57e8195031e035c52d842f053a1474285892712250a76380842f0042006c00f853901e60a741978f851f010cc6116801520f508b6116890e85f7008400a86eb1ee508b603b8a5b056e0c3c85c8a5b00ee0adc18784311be230d417d83dd01ae008400a801b003e0f841ed876510aa0c64116911705ae01c433a87870e661d843758abb084a15b448887af24bd0c3e21883a727310bee52d90c107ba01dc52d834f056e0bec15083da85f70d3c21890210ce90ade15b86950cfa))) (q (q (ReplayFast.packedGroup 6 0x31c06c935f074e0f5c082878d0192041c06383e507c223dc4898af903fa1794246871d0afe1f3c488848f1f221af431081b725ad041600a801b00e2041403540d1818e23da064c0c711ee244c055878d020e031c06f834301b210c421780150036243c06482c5074e23e456d91d70c9a090448581b90db223fc1bc872f11e60344067925315c2066448288f500e223c428584f3067a333c3a78c37040a0bac47141b9849e16f2083c107018e23dc48782c511f2037c06483a711fa244c06c843100360dcc47f81ff049e2b3c04993b7156e0ad2083c2170422031c06c81e303da06dc47b8913121e244447e82230372041c478834118e20dcc57083a511fd041e06388f71226041c466904b03d6235446288f9067e1e8c92589030c1a243447e82e91226179406c83e507c60dcc47f82a50c7a16b43528ff51f4d0a96244828706c2093c47a86fb11f507b610b85e50422031c47b8913121e244447e90c1054a07b4466848d209607ac35e4217869e031c06f801500362be4038834d042e03641eb83a701910d3e06c8edb121e0d3c1088910869f031c30288f68683244c47e838911e50c7626987d88617031c00a801b00e22be2108c211018e0c2c05582db85b62be2185c6e5002a006c03a807103d2185c2db42118422078e0638021002a078c218864d01b20c2c1728e668617031c1804211818e008400a81e301b2037c1a7905501561f34040925304220c0647b88fd037a242a108c4310c9a0844172c24112250846217853b0036008400a801f1d22245492f81d38a3623d20e7c431002a006c00f83e103572adc555867081bf23dc48782c91201031e48980df018e073c06f81ab1225073e0e98240818f244c05580c703e2036400a81cf140a08cc1a987d1010607fc10841cf81be18f448980c701b2005400d8083050e093c0e781250c3601cc10883a70375073e489824101bd06ae487864511f1064e1f2819281bf10c40e7864d0ca2037c1a291d681bf031c21881cf0ca2244c05582e50c9a037c3e881ab03ff093c1b241cf81b2031c0e7911712260b940ff828685cb031c0f880d9039e0d2c11a8a0508620b94326861b074e005400d81bb00e50b960f8834b046a28141d38015003602040dd813307ae01cc0688bbb0c3a421479241cf9226073c0e981d711f20e1c47e41cf92260b940e741798d1a05e20e7c90106fe23f40e7838311f10b96218864d01b20b9476e8f43263e3c62172c0c7074e0d2c0db8913015607c406c83e507c2242c17285df01fe3e4411487cf03fa15fc1eb42e58db2243c32b80ab0862008400a801b003e19c448687c30f8a179c7c4891124be22bc45390850616233c57142db8e3a07f20ffc901049e07fa0d5c1ff1de9066e0cd81ab139d0906485863f121d06ae0cd89c90bd2270a0cdc2410bce17b44e241798cfe3b72063c431018e19d407980d91226245447d890f121a02ac3c8906111d222c446887311216037c3e887cf12221b442f6870d1efa0d0447e88f105de1bcc0cd80ad15b5037e30c81aa818f031c1d580ab0efe05e43e0891301be24020bcc701018e0c741f283e3075602ac3bc86cd0efa244c18088fa818f244c05580c70f8a1f0c0bc42d785ae0a3c1468d1285af0b9468d417981561e34380801b0042005400f88fb121e497c48890850da20b5c0798179121a14543bb865b0bda1c2c46688d7115a2284398890b087a02ac3c683e507c630c42b286cd09e6417a16bc6d1121e02ac3c6843107ca0f8432b867303e6177c2f286150c1e1c2c481890b11aa10fc31f88c50d4505e636880ab0f1a0f943c591310d6a23fc079890d0cb617b438588cd11aa22b4462873112160ddc47c81d3225216ec30d863d120610fc35140f387ca0f847f140c7922602ac06c84310042005400d801f120223ec48782c305b6031c06f80ff0f8219cc486925f0cb63bcc2a88efe81bf23ec48782c301561e3421883e507c22444368833b078e19cc0f985df0bca1854307870d11860b5a063c0d91202243c1618bf701561c041f2801507c6006c28a877b0eee1b3418087c10a5e14ac2b9891111ea241c07981fd067605e406f8073120623cc06386031196241216dc0d911f6240448782c317ee244c055870107ca0f8c16d877b0eee1b3418085771c410c06480890f058602ac06c842f0042005400d801f0fb2497c07f86e7121a142c482865b09e63be216dc8fb1202243c1618395015610c416d83010fb203fc33983c7a26207fa180c0ab0f1a0f8c1f0857f0f82120c48889070da20cec1e3886511a21c3c386849b17dd0b6e06c8e2081e71c0400d801f07c2108c21282db023201bc297852b01e50b961498e9885b70f843ec861d08450b5620682d5095212944dd42d5891a24841fa8924843f0b5410f89b3095e26da16ac921124a125c48f422f87c60f84077848a84471b743688974843f127c24c89ba8377005457080808303008400a801b003e240492f818111e106ae21883e509221b940e986510b69036606c82bd07ca244c055878d121e06ec2f28225043e08bc0fe848d0e3a2444368870b11aa231411182d7035618f432285bb11f21bcc16d88fd06fe24020d5c1bb01b20af448980ab043e08bc0fe871d091a1e342f289110da21c2c46a88c504460b5c307890d12060894487843107ca1a9c352843f0cae) (ReplayFast.packedGroup 6 0x8160f48283243207cc0db81991692355c70f826505f236c4513835917364bac51441ff99f6093467e41fd84ca2d5a026cbdd009a33d20fbc4e520ea11d20f9c1e91f9a38420f6c4e5243507a617681e91c4107ae1df82d283d307a471580d90fde20bc1038029048e07b434686a103d638e20f6ce2b048e07a406c905310f6081c0db840b00b211040f68427046e2d020f6c01501b21fbc7de87ed03da38e49148e1b04fa2a943178e330a9e455471d41ed802a2f7443580bd17fe38cc31b854f1c5e38ec4f78c0683d738ec3148c39226e097413e859723f6386a0f4cfdf1c21078e832886907d1077612e827d237238620ecc1e1125207dc31041d7802a18a44f7914483a71ae427741bb89d61dec0dd85cb0d55073e1358b2a8377430c0dcc7512271066e27180b709c1066604e8e2a832701b45758c7883030a34103825f0ed105fe45a884e829707cc3078ffe820f32a40368d2481ff1a6c9b540b78de2432a059ced51dae11546b54003816e000c05940f3802a0ec45ff885681bf0d140eb92d681b3102c7d940d7882e2e1a068c4371e61033e138826f1cb5032621b8ea2818f10dc79540c3886e3b5a056c4371e3d02ae21b8f0480ef38d42a88f3480eb10e4658406b886e3cb2010c7772061007e18c90ba8037046431340158156005403a806b08620f941f1878d0f8e1ef4064801b0b7e19c400f833b00ee0bbc3778021015a243c48a8fa70732033c52a86cd0e561ce43b788ff11d20da446888f9018e030a067c31b17fa30fc93b822524fa076431040ad8b7e0f942f285f30336075c2dc402180ee03240358075004101de00a806b0f7a245400f801b0f1a01dc47e80ad11d223442898f7c815b03241cc801f003616fc00a806b0f7a1e344878fa711fe17b43b78f7d0d5a23341bd88ad11f2171c94980d680ef1c94064401f802a01ac3e389108037005403587c71222243c00d890d0e06007c03b80c900d61e341f283e311fa23dc7be88d506f6374441d88f905e21ce494986cd11f61bac18083d880ef007c064801500d61ef421880f30cea01dc47e837b11f101de064806b25263742010c0df26c6034200fc01500d61ef406487030dde0f941f182ef0d9a1ce407f872b0f1a0f8400f88cd209624542ca876f07f223ea00fc06b0e061bbc1f283e305de1b343a980c906761e3438687130daa123411e89048037005403587bd0bca02b4486401580ea240401080150036007c92f8077019e01ac06c8509120a0f941f18a5b0eb21d4c08388fd06660d9c47f82f122c63fd436688f5122a1c1437f89070db6244206cc8f301b2296c083837d11f9041e03580cf0ea61d6403a83e507c60bbc366870506361bfc9a181070302087c0a5850908c206945f1414b8dfe1c1410f8aff09ba052c5f14107885e48bc81240cf819e008400f80150036497c03a890101060204035890f0f6a296c9c1810711fa0bbc377922f26c648c403882db0fad041e03a890100d6041c0bf86e30325041e00a808306ce041a0c9c075120201ac1f283e317ee1b341b3873911fd033e03a890100d600547e691b7019e403c37188fd0ece35ca061c0c31215033e010801f002a006c92f807512020af403589110f66296c0bf88fd05de1bbc067417f80ea2404488833b0f66421403586d711b2219c0bf836711ea458c47f410780d623fc4879293058623ea082cdcf06b23a6207fc3990726262206cc0771211034647c82c7121d033e91887d6819301d448040c78da617a4386407780ea24043da890e80eb005404080ab00ea01ac3e5890880eb01ac1f180c71fb201dc06786ed08ca123406493b900ea2452064c7bf102101d6487879d11fa01d447f82fd019101de03b8904818f01dc03589050dda031a064c06b14b61b5c3e48910818f0f8c284846a815b0f941f081cf0bb501de0558077040201ac1f28021002a0f8c00d801f0f7e1f2c3e4890f122a497c4888605067e1b5403a83a1073a23ec47f82f10e724a4c47c80ad14aa1b3437586ef05f6242c18086411ced02b648a8021003e005400d925f00ea243c218842f20ea37c41f283e11f1e3e9c61d407580ea074a03bc06b07ca008400a801b003e23dc03b836b01e624344878fa701561e343e587c924be244484286d50bda1c2c46688ad209602b448586eb018e186c61e8c3f14aa16d2063c06b0042007c00a801b0f96497c1b58fa7120610fc78d40ad81e62434035836b122a006c37e924511f60c3416c83a7201a1dcc03a809280ef23dc1a5845300d610c42178021002a0f8c00d801f07c2243c18780ad039e19c407f86151222240c03b84a70f96497c21f8c051e223e5426c84e30a7e236a056c06b0f7e02aa03ac5150a2e08bc483406b818e0f941f18107019201ac055878d015a123403a88f71226243c4808af90672179438e87d10fb224442b9871311aa23141b688ff1fea44c4379865705ca1a9203ac0ad00d602ac0638015003601d403881e9063902b605681070e52032406381dd122502b606480c70159030e0ec8192815b244c10a88f680d7030c083834305de031c06c83e507c20f5c1928323015a0c3c03586f30dd2178c310830a8187445c05583cd020e0d0c8eb80c7020e04141a180c901b2005404081bb1fca033c0cc82ff066a0c0c06881b701860b5436788fb15f62442082c1070686)) (q (ReplayFast.packedGroup 6 0x18d417b83a487c3101c98543d980864a5a110c40b04410e4e7dc828f17710e2e6288355813a335a06ac43701a908c607c8a9881ab035492d80d506aa00341188f2d050648b47e086eb017a18a42d383771ce23c7c65583d11e5508c600682311a4e32ac73880290716102c7988f1f04431584188822108810e2e43b887b1f42414c7e583111c050d5606a800d06aa3cb405e836b050648b47e086eb0c520e4c2d38cab1a4e102c1bb8f2b255205643fd87fd0ffe2054437889524c2148c2df876b1bba19dc99f82991d450dde18083a486d70a0c0cc4355801a02f41188f2d05063cc46088cab1a4e102c1aa88e71e6607241b58f2b0aa24aa40ac84410ffa1ffc43788950a461964930436b814635fc8d68ddc86ab21dc7d08fcb1bb908c604e8f308443408c3f640d5886e0dac110800d017a0ddc78f8561080e08c477b83551a7e21c47bc80d51c0a3dec7e586a118ed08c62b080bd1dae08c41c58d2686ef0ddc00643d1805243ea1e6d2bd10b90dae110800d086e0daa1bcc20716310dae1b58f1f080e3cc476b837924b90d3e317827d0c9d0886110834f00d50f2e01680451f5242ba1e3c55115d90e2603d8a1e869f00341a7838887630aac12a43ad8e7e027c10e881707d61f821a7c437069d0e966f88fc305d90e8627b9380873b1a846c443458c520d121ccc3dd072b1a8452e434f817a1084314834f0726349c76b838ba7a20e2a1c9cc110c52158c2a88f33068a3caa1c5cddd1f9605545724389886e0dde3148cab1dae39c406c87f50fda214443583f30b7e081c1de826b05960a24339422180d60ddc00680bd086e0882084cc25005a108402290e9215a366c03981091b0d08867988ed71ce21a341108d27070f3ee4147837f900221449334221982200b4210804521d242b46cd80731afe0426110932102120ef417c80cd147d0df613582f90e960e3a1bdc02d008a1fdc039813301ea0ef40c5437990f23ef47988ed71ce248a43a28ea286ef003421b836b9dae39c47988cab06d31a3406c82070fea0d86428920886ab30cc3a2804520fe366c3fb90ed1d8a31041ae8e0502a2040c1de835915be29121a7cdf101a700b4069434583760bb21a0c2770ca10cfe9bb92dd1c81006e210871d0ba2042486181bb26f20cfc00d4015802a18ca19fc0150c8d0cf600a8a4a8677005488a4339802a4eb2070c01501c10cd600a906c81e300540784333802a3f12076c01501d90cc600a8526864b00545ff4323802a221a18ec0150cd90c6e00a8aa4861f00545b2430d802a4262185c0151c990c0600a873485fb005491542fb802a492201bc015006d0bde00a91dc85e3005419842ed802a10d205cc0150171008e00a80228447044486c41dd84c20d5203cc26520e501365cd8078801b00340268c6f24b60bb2006ce2b087200320c9cd511c66027c16d400d848e088c3fb81331b6200b40c981dd19ea003471b42db96964502006c0150086020c12e8fd91fbe2ffc7d58e1b05b606a4178802b013e00343f088190ffa41248978e2485e3353c0f48d5485b7383c70b81e98516002a0eec247044600b4041819305b633cc71381e91c52010c0ee42eb8d120ba6328875b1dc104c6203854923f24542005c35902b645943fd88151f7a002c09842db85da0b6c0c982e91c360a2c89782610ff63ef49938db085d300b413e862f255e48641748fed16d2193c1d685b304320ae2174c27d0c5e04cc90c8e1105d636c402184071c7235447178fb9051e027c01582f90ff62e443ee80691c66069c05a84e50ada0ba2175c62f1b6204cc0218e391aa23ee41478f75013e00ac17c87fb0a822e443ee80691c66069c05a84e505d3489c80d42e584c221e443b8fbd1f423ec40048fb685b7064c67a40d58c52035216cc4eb2061002e005824485ab0ecc82182b8858f326c12c4205a22204b20c9c04d040a01b40c98ffd001e46dc17b42c5a776092a15fc35903524a1a102c205044641fc857815305120aac1238fd91b361fdc6d8825d0266386c6a88bd7054b027c4224251802a474c022802d20fe43b47ef8bff02de0c6419680e503ae2faa118c015215e0aac8e9802d20fe43b46cd87f7050e05443148df1020608c48ce85930d5d093e3a18362840b10e41024241802a366c2728251215d08f617c8a42840b081411187451c6d088e0268c6e840b01341238e1b18de08143fb81331b3609746d88045005a3f6471c82231c4108be40c935c84470a3434683e910823f3c4048849059a38446a8820100560be404f90c900e1087e15f838a840b3f7c71b41ff9f5a1faa0f9c62f153d075e00a86291f8a2ffc0eb8a6d0b96193489b8fd50d5507a67138fdf1c1d013621c804c8117010427290830ade44740a9846f0116410492841999baa3ff2026c247009a38dc00a8059084e07cc0db81e91c56102c1418199011207fc9168fc117fe1d742dc858d1b6205b442c8ba71c66074470d41ff9c6a093471c419983d20a0c90c8059084e07cc0db8e2b081606649168fc10eba16e4183858d0b1221645178cf11516336a0ccc1f303d238ac0ff81991c7101361238e37002a07a405e8283243235441028bff009a38cc6d88217827627fa102c01503d22f740f98e2b008202f41028e3919ea087c536906d042d087e11582178422386a10accf90a9e33fa108c2652371) (ReplayFast.packedGroup 6 0x34b47a1809d1dba1a340988cb11fb23cf46c28421215a2e6c11e41319dba0da47a1410980c61fc42654017829e005a05fc00d021202fc317827d026245541094231877a4c02109c00d042608c42b0840704fa48643a2811d18aa109418d80f90b0a2a52118c7451951084e13e9219001a01642058041023a084c2b080fd084a2a5418d8584842700347948d250ac60e245a48ed4826348648aa8e79042639bc203804106f502fe084800d017e04c42588283094a115c20382310936038419c44c99db63cd475392df1bc113161468ad2846332cc141800d1fb2047464b8c55084a1a341184457894a04c42588283001a32a424d80e108ad129609884b105060974006840b008200a42528561062243ec3f787ed20a63ef4435887b07e6110426284a30cb6441c74a44c580b200347ec811d00b2131479c44a585063c9c7ec84a50fde3ef426444c78aa24b7a258cd9b098e12c42639219023a003420580410052134487d84c51e72027469444d19e4e027469244c7a432047400684c7195232cc64b8c8b18aa1a3412f80f91519131e006840b0082131c01484d121f6123c79c44d1a43212943f78fbd09923c9a265c68d040e4822264cea124523b52263d219023a0034262c56f00521094262856101fa2a52262cd7d1d420cdc6ed44a58082102c06c91751ae104c600684a505060f74098849b01c2161425b8a590ac21b1a25bc3bd07823b8224dcd25080e345c697868d261621e47de92291a1d04c609884a50506126a070c02d23a23f6402290af056645cc18b81f501c201c2252c131094a496c258c4ab013a32ca255d25b189512960988d9b093510c668b85eb1a1e10c4674449b996611ae65a8c8b192e1a240d485a48263003409882830935115e7908ea11e4e3b5497f8dda8263016490c811d0082102c0068131084a115c66e8d2f1a62349407c934688af02746c38f27075b03e44f14131a43211aa05fc109001a0eb40988213050631fc05f8456867341fc85791d3264a05ba05fc2830eb602f4272856f154e47bc495814f017e34346808d0b056a340c2b0828d146d02fe016804523a202fc0b384b7012a03a41598317067104c602c840b0082129414184ab1cde39e472d8e730d1a04c2255c2fd0e82109497b8a46894b102c02c800d2432047473c8e6f087e109407e8e5b0d1a2a621d6c00d075a084c14183dd1cf231fc2178e7b0d1a4382244c6490a210eb6084840b0082016400683ad050639e41ee8e7b084a1a2445e8b76875b486473c837b9cde39ec6ac848925810426006810906f60eb424cc62f04fa455221ac041081603648ba8d74875b00341d6831b086a0c6c3a283ad04fa48640068cb3195a32d462a876d16da31821d6c27d243200342058041063612ac24c8491075a128a248c04108163b84473887b20a645d46b544358ac615443a28cd486f709f490c862f22aa356473c8e7b0e8a31fc205804109150426006843509220dec3ad8579098a04242a88f350e3a34a42588cac821302f400684b9021215e42638d2b1db612942028ea7195e0a3401680451f5228da252c68d094a1102262c0bd097200342058041098a13242a8848f9db2123c75244c9817a12e426384a31db5131e25c85790eb61c743ec87cf1256301c1d585a707ae0c5c2f182b314ea29cc32d8a36898b00a425c8edf00c61fd4829887b098a154479c44c58af21d6c220892b180e165c8f18eaa897315e43ad828325da194449592170a1512c62108d9b0fb242b4257c0cd15bd0dee248800d06f6496c2558cb3013a312a255c2832432102c02084ab013a33748ba905310f6239c69844aba432361c79c83ed8f2a37921bdc491001a126c1bd83ad8ac6154479d437b817a04241bd8ee1192e3b6c76c8e9507ba22f47ec84210352295c6b583ad1b950dee34684a5088210141bd8ead1fb222146c48de707da12a6015833686f70f14254837b1f9e3ef442488b7095634a42f590f0895742b46cd820104ba0b4a1bdd22906f6343c41490ad04d62f22254ccad19160a3491484a7908e43c2252c87911023ef4415922906f7322c7538d0f08420dea084cd2f1dbe3cfc0848cb28947018c3468a628937102c0208fd908d5126676f84991e8e0e261c480628933158c2a88f7e8923003405e849709320a0c248875b0042310a248c4970921126605e849900423a9c79f8edb217a378224cc497017a124224bc75d251512462b684e520ea0bb414ec29d22b9123e346818088d711ac7708d6b1dbe122e8ba848980f6239a235c4890ac63ab423581811e8d1226031905310f6110450f846b80523b84346820700c609ac7678daf0fde06a4232c2f9275110d621f800d086a115e73c8e511cb636e497f8e72888737049958db4886b10d421fce79013a341221ac56d017a39d401084e5218e0f7421a8db71c9e3b842b183c106b20bb43a08b6e886b39d405e843f088610d41e2856314b1110e6728c5d1796108405f40218ada1d6c553871d12561f3c22c8021180d10fe2058db9086a158c50f88791cf2394421ecfbd07d110d672c90bd1d2510c634692fa81ab0354089434386860bfa1d6c02b075910be682806d1cb510360168045215e41fc1448153059a2c3c0c243f98232040a1facd771712359a1f5c3bd24122c3c0c543e59a5a01b476e43e3805a34b4610937e85ef))))) (q (q (q (ReplayFast.packedGroup 6 0xe8400b43d1828a0ef435843a19fbe044a1cecfdf1e790e6621b8310864f37943468dca86233cc43468ed6853b0cb4193816b20ed084e17c8b6a826315e410940f38ada139483a82ed01ab125c010829c802f035400b843901e610d40068131073a0e842b091031e6e0c44656925b1db20ef41e88d81046220841cc8fa1187244bc13e8ea487a30ef40a785ff1bbe3a9409b828b17390c46314840700524a8c18843a180863c84792855127361ff43ff905321160e84654925b1daa4c3c6ed43a181b22f3c76a8d7d050648621cece6f220639ca098c0f3086a003405e8131017a12442b083a11a563cd41e8839c874302f4248849907a20e8415e80bf07c90e8605e849907a20e8424d8d2c893330540eb8f3689233c9405f8f2281e710e407982fd0c6a0c94006849104873aa40d48fd91b0a090c6f140f3887210d42488325001a129415e80f307cb0f9465840f3801a3f6424c840700b203f408e80f2894b126417e8635064a1294255d31d196112962038561064a010401483110fda21ac928846f094a0e2476e44a583da0c947a24499864a3c92248c3251ced122e3149136886b10e404c439d995e01b40229315099108866b58dcb0f2a3b6204cc00d04423f6404c8d851cee0e7479b939b0ff6205439f8de287e70504576439d805613941868ea9035244346f14099817a0c941f98099086a3cd49cd87fb10021ffc40a882f10a2422c245839d24b6316439f8c6689171d6c61c85791256301c12e827d0b2e360c5ab8ea6886b026405e843527361fec40087ff102a214484583e1073a496c62a873f18c10f863ad857912560f821cec1590aa20e7425b8141030d0e760ac8c551ad636241ce802d260604cc9578a330516357a1cec39d1ad510d619280bd195a305492d8ed9077a0e643ad857907c10e6676c83991e750266014840b017a10d42a881592736469c5c587ff1f4203dc103908b112a21dc2918d6b088212e46c480990f3e061a21ac40b064a36048d68dde87e739cc6ac939b0ff6205439f8db887c7301c148922487c3301c85885a705221dd48149224844302f411083e307c20dac25543e3996249a41f143e1817a0e846958251195d0e8605e80be844300341108fd9081601041f083a11b0a45d43f783691bc50e86192836b07410e1e1c38d2887c30104205800d04423f6405e83e11dba361403187ed10d6494423780630fe6422c07b818903ef3cdc3ca8de2831315b490f81f702a606247a243e1801a02f405f84350fda21ac1f985bf064a18a479a85510ce21dac6f08b6d1b050e866948cdd070f1e54674437b86b2291a12bc359224d088605e81319cea39dc5f381d6817f18a46f881d6802f10e400b407b877a065200bc0d5001a02fc00b807b1e85042603493c280f7010c73b8109196200b41c38edd171201ec04141098086102c5268edd021236148d68de2821300cc0a79219256201ee12e8061a3723aa200bc0d5017e003400b813100c201ec141925b24320474654842518aa1584203910301f232b454a8a990ade22e203dc04300f604242b084071eea084474a862f04fa0bac220848b1b9504261c38ed480f7396c737868d1f72480c1f04061801a016420581090506486408e82570052018402c842506f50186205806100f608821bdc0431afa45d407b87ed20462a6212bc2832432102c02c80431cde0dec2128561220603f454a856f1ce504262058059001a3f6408e8109149a10946b583ad1da904262058109001904c6006813104ae496c65942579e4e3b7c2b083bd1fb2361c98088211f423f2c6f24131881601640068fd9023a3c9c07e80f3884a278a00bc0bf008600340798131002e095c92d83a1195d122e9018fca874302f492d828317620844645862f069e19442d390de84af003400b8257070e3b6a12bc00d002e02f41aa825704fa0e849618133096e0e1c7708dcb0ac63f2c0aa8a9a8743325c1c3c68d070d095e00b804301120ad42f58fa5100222fc12b43558eb615e4010871d12561f6410987cf07564d84191425784ae158c34490f107ba12dc5b0856d04223a9212bcead1dc2097c8dc40179e7e32cc92d802d1dbe005c317827d255e45540998de51e8e3f2c0aa856315c9005e1de826b0842010c04485eb1d563e940d48bad0ff62004100882f10a2005c98b8d8707423d1a098cc7f1cf2496c72d868d051e3ee440083bd10a20b3c995825d1ca24b0c31781331b7245545ce85631cf503ce05f800d017a102c098802906aa12e424584910c5e0a0c90c840b008612648ba80f70fda414c8d3905d019621ac811887b02a60a2492a88e70882095c2378f3b0a8203cc29e44999b12158c473868910fe21dc32888991f4221ac3a38fa524c20f049ca449185064864014840b008612446c48d5f1806239a248d17501ee414c1cd887b11ce3ab2245c2832432361c8d68de486ab102c021800d1fb20d5452684910422126474a43558086022476f80630fda3e847d2828903fe17aa109c75b1256301a098c40b008602f473c8109050612e490c8e7b09163562084c0431cb63ee47ec87fd23ea356205fc00d017e04c410981091a5a126c03683548937115c1438f2519623f641208d851bc6453c79b44579b3632c2084cd2d0082102c0068f43013a042476e436980d20752109c0bf1ced04c605f800d1cee) (q (ReplayFast.packedGroup 6 0xc946f2417b87ce036400682bd025e078c12a817b006a0e3c34f837b03ba3f7c6588f37077a01146cd87f714ba474456f8ae100e10e3e09780d903c609540bd838f04f23f7c22b438f825e03640f1825502f600d41f3800d057a0e3c7ef8cb11d523cf41de8359098e01143fb82291e6e01c404991d115c20d74522438f825e03640f1825502f607767ef8d2c82f70f9c006801703ba05ec1bd838f0a6e090479b438f8e8a0c6c656437b8aa2167c39f417b83ba0f9c00b800d1a5a1a7c13e862f1a0a00ac104826b05f24824425882f02f643fc0df41dd87ce005c00682bd07b612ac1c783e7002e1a7c05e800d057a0e8c128837b1cf217040ee437b8d3e0dea1d1c69f06f631fa1c7c3e7002e1a7c0068135013e02f415e8c8b1b36094412e8e511d5600ac10483bd05f2170443a884b10922144034881510be21ac448887f221e19849e180b5071e0fbc07f83a287b7343c34f8d0506f708242d0425583c603640978255033e3f7c6c24255833e31540168cdd04aa3eac6c242559b3609741f380170d3e02f415e819f1abe0a1c1288d591112361a0f1c0d907ce00347e581550ff6205488783e701b200347e587fd10de495423787ff21161fec40a8155025e067c0f1801704aa0ef409b93090a4e060c2a085630ac20dec07a846507b6360a232cda91b4237f46d6437b833e357a12acfdf18b5078e021819f24e2148c6c38d81064a361206cc43903c6378c0f1812f029a232415e83e722de03642f2869f084e08dc630820f16810366097814d09a20954097814d22de078c06c8db908ca370a06cc12f029a45bc0f186cb1192067c5de8d451a96075c06c4255825e078c4648c6083c7078c09788c906f6095429bc69f0bca0af41f382371c1614ea1bdc1e306f604bc0a688c90bca0f9c29b437b857a04bc46485e5029a45bc11b83e7084e067c62a820f1439078e09781e304ab00d483d41e384aa027c097814d1192078c1bd907b004a32c473b8b051d5243347a1868d0a7304ec500437b83c604bc464837b047e32c46968e77149a1642251c63505f90dee6588ea90a7234b20f1c2550d9604bc0a688c9057a0f9c1bd916b092a09f429b80bf08d6128c7288e7925ee04ec0f144a3808211945f68eab1d4a29dc251854f1d5911ae6598c7f176229dc2354537884e04ec4fa437b825e05341bd84d1a55e09f400981f286f7095404f812f11920dec68785371a090dee1bd8255013e04bc464804309a244bc3fd8fbd0b2a0fa473c44d19ca23aac645868d09a10dee12a812f029a23241bd8d0f1a0a027c464853780562c14625437b864a1b2c1bd8e751ca244bc7d08be71ce621dc53b85371cf50dee021809f005615940158ea50b1e322a12ac12f029a067c12a916f1b0909560cf8d85025e095424a86cb1192067c1f3827d06f6356406ccd5f18aa03643f78fbd2452361a1bdc49504fa232405f90871aca109c1ae837a84ab067c66e812f1192067c2d185b304aa316c6ae8a4d1b55095631782548b67067c31a82551b09163e103929484ab04bc0a688c9033e4abc13e801304aa0a242c78fa48b4704bc464819f1abe44bc2c7c7fd20a6163a2d0c25f005621d417c835902f6212a14fcfcb02aa0a7a2cfc691170d13de0158043066d09160138041066d087e17c802b06b20ccc92185bd066e28f401c8307241e1ae435a84ee825f10dc6ee819f1afe13dc21c802d013e3cbc92d8fdf1f56020c3fb8ed71ce23a8c12e813305f20d6401581a9025e206c41a87e510c206fc10f824489ef10dc6558439033e10dc6bf80270082377479784f71fbe39c42cc83371d4516668db8013050607ca27bc19f086e35fc0138ddd013e3b5c2cc8ea3160a13da2cccddd033e35fc04f84f71dae067c6bf80271606081c06c81a70fea1fb43f588511f420a247d28d2714a20c4413582cc8b2b00ac9024591996239dc7a18ea91ba618d4951458f9ab2036462a4081805a0544040458d8c5e09f454f4587884e287216dc04305b5159689781a9259514fe0aa8fcb06b227e229dc427168114e694f8e768a6f153c50f452f90a2154443f8b868a57378c293c15506b204dc0964523a30215447d08877170d14760a78033142a325a28dc14f22de00cc9578e508743053c01992af1915067e7ec83a080234b240089059033d119601381a904be036410384650fdd145e13e862f1f5a2a7a1d0c3a1006646dc08944f380822f643f7882f1d910e8608984371dae13dc1f384f31a4e3f9400683a10d3e08241359209109221348298f8719561d143fb8ea3026637740d48359167d13ce279811286c30d8443f44f3806646dc279451385324a947c986768a230554286c20d0475142610492088a071a7c51044f3874210dc27984f79fbe39c2279ced70d3e010c0448033041209ac8da85ab255e05241238ddd241247c47e543a1886e0e8479644e18c522d4a206c7f71b3604cc12e840c89b310dc69344d7802a0ddc3b185cb23a9134e27682ec89a329340c08d0e87430f9c2f28fe50741132e21b8ef882f33f340bc44c9902a04a20bcc00d1fbe12c484884391d523d0c146817925f6378a25ccf2509223612258c4391db907de65881f71b0912966ed8f2707d23a8224dc68d0d423d1a24ccea5266e377a206c881105621fc428840c8923158411844359f4a44bc14490968743) (ReplayFast.packedGroup 6 0x101c04c8bf71db6325c6b58ed51192003400b8229028202f48568d1708723b741aa91a11dc212dc2f58563173a372a05ec09901160f9c2048edb025e102c64b88c9002e2d64258409981161024202812f033e0f9c04c80d31192003400b8439017a08640228fa3073902f621c812f011610241f380d31192005c0068099080e067c04482210266090c2f581f70ff6200440a8fbd10a2094c05e84a484a71a3419385271d5502f6464800d04a602f499c8ea6817b23240068253017a0ef499c8ea91b860d545ce85631d59094e75592fb1bc9090e04481791e7e3cf46c18de11f722da40aa809f0ff60d5c2644221810e45bc15a85eb1e8623bc3468ad0843334bc2188d2b02f306b413c802d0452078484785b10606086418a82b926de433c12940d38132022c205812f07ce034c0bc814d22de01d2069c08b081602641f389dd081232bc0978017029a10e4658849504fa11aa04cc08b0812101409783e70132232400680bd002e034c110832516b245bc6958f3502660f1a069c04501a63e8c60c4221833e04bc045840901320f9c464800d002e10e46968d85086a1fec40a8de30e7e149c79b84a31d5107de7e5912f1b8502660458409081604bc0cf83e7038e2ec465789dd18aa07dc31e8629064a0f845ac8099195a32d463f814d0af61a842a791430c9a1d74109c307042507de045840b00e9078e2a78ed882f7200414590888213109c34f8b4081b315445c3408b887205ec7e681e302f60364045812f033e0f9c0848243242a07dc110800c848736fc6778d4d005608347c38b490fde372441781a905f209940df41f78bca0f9c14181d11f820dac673859703ee3392084c17b011604bc1f38109002d078e06c808b033e0f9c0f1800d04860954110c2211a8d09560458de307ce078c00680d90082022c0cf8d47179e13843f6424387ce078c006825502f508868d88de483ef099427941e382f6022c0978109a42a378a06cc08b01b204bc084817b03c607dc92d806d19dd07de6348c4506d6027463541e382f63f340bd83e7025e03640458109001a078c92d8b89048636fa0f1c08b18c10746141885906de144a0bdc0d90116372a084c8c9029a317c8b68c68811710e4097817b03c60884084808b013e04d40e8806d171234b47e582db0ff61ff47d0881510de21dc29384f524aa03fc7658ec71d9a11bc0f641d18116042411081e302f605dc09781d103ee0e2c8d88f4283ef04bc0bd81e30212022c0e881350442067c12b8041179e1fb4829886b10f6494407f846f1e8a07b40fb4257813e31447e68b491ffa3e346438c930072054c01581a904ad074609a809f1f9646b416d87fd1f42334c437887709ea495407f8cd708de07b466c408b821208840f1817b01b204bc0cf808b18b601b43fb83f519c604cc29f408b82ee067c0458ce31f9a2d2404e8d5d1ace36ac7c38f8d0fde04dc1ac815313ed022e0cf8fcb0ff61ff47d0881520a621bc43b8f8709ea03fc6ae8dab1b5a3fac0458d67267e368a084c1d1013e0884141925b03c617940bd8177025e0f9c213838f070e0e8c7e6809d145a0f240208bcf01ee1fbc084843e87932d24644826519290e8e92d8283071e0e8c8d88d2e8747496c141838f18950e1e92d812f06d60c941c38c4a871f04d404f8fcb235a0b6c3fe8fa110de21dc27a80ff19660c9461c8cd483a308840bd8177033e07441c78cdd013a361a1c7c36b19b907460f185e50442496c1f38427050605ec0bb812f033e3f2c3fe8fa110de21dc27a926101fe16fc6c38089064a48b461c851302da2e9c6b481d11b4d0dee2a8873f0d221102110c0d91dba3f7c0bd80d9044204dc0cf8d6b1cb61d149df8e94844305ec0f180d91dba067c06c8d6b025e325c8d88221064a3b7a0f1c17b03c609561f381771f9a005a0f1c17b02ee0f9c00b80d903133f7c76e417b87ce00340bd812f029a036488f916f1db905ee09783e7001a05340bd8189253a036476e812f03bb09f424a4189831204ec097814d11920f9c0f181dd242a27d4212857b04aa0d644f9835d079216f212acd1522d63b1a0eec0d9025e077412a82451a0645ac7324255919232748b58c4883c7062409d812f029a23241f3851503c641ec90a800f13ea109c212857b13f6153c12a835913e63e4c1ae88e484ab345476692e71ffa0f5489941e3825e03640ee88c9192e091472d41dd81b23a520c4c13b013e04bc0a682db03124a7406c8edd025e053406c862f04fa4abc76c8013244e415a0c4c13b013e0b6c097814d119203640cf83e703120d640ee89f513e610941ae85bd0af60f220eec1dd1942091473341dd86b204ec04f82db008602240ee82451cca415c1928ba7056a2b2473441dd98fa327413291b9064a328a0c4c14d1d2a485472b8ec705f2477c82b89f10dda0c1a0bdc19f025e03641f3800d1b0a48546b540d9887205ec0ee8fdf025e010402c80d9017a0f9c006819f1b0a07dc07b8bcf0fda1fcc435908b24a212e4237818902f107760bd80d900b20af41f38017041e179411b858682f707740bd8fdf1bc507760bd8c611bc600b406c83e7002e02f400682bd025e07746748d9b008a1fdc3a282510266078c2a085511bbe139417e80e10c5a18ac3249075205246920f1c69f170e21fc440885110560ef41f5844283bb010c93885231bbe))) (q (q (ReplayFast.packedGroup 6 0x1cf4326860f0ce1048e00a90311f81036e314801520620ec43264011802e3b4c00b83e7074600445f480bf01b50046008862907460bf400b83e702e20ccc27484e106c6081c0918f5b185a37e475e840f017e0d6411b842b1665048e1f380170746004431482fd02e210942708207066613a41b184e70906075c0a78033024602fc11b842b094a090c59c84711be9048e17a82ef06420c4c0914171802218a41d182fd002e0f9c19984e906c613840b88207185a37e475e80bf06b208dc26d4171802e0e8c0088443066613a41f3836309c2081c0eb814f006605c405f82371bb2090e05f83e704860d6455881371c8a10442694243817e0f9c70e8ebf026e10442138ab483af0f9c00b83a304862f4c5e881d701b5090e1f38017074600442708041040e13cc01483371aa62f145e3933f03ae205c12183c889e7371c5f88bf31ac638740eb809f02760be407b810b00c9138619984e906c62edc5da8c65191e075c1ac8237071e136e08584d3884e2cca221c0110746005c1f384259fca036c05f851917e10046314801107460bf400b827d187248645288d3703ba313c67b8ced1a7a338407b83c503290e8e00880171a46094601688c9008a0c2c1284011802e0e8c31482fd1dda397c02180891b9e45043fd87fd102a21bc2128c99005218dc77485171d324cfc19b8e23002235ba212c8c91c461cfc6b7933f029e17fc74c43a38886005c31484d305fa10947ec83a319863d6c6fc8e431b2e103c8d643a3802e18a417e808902da12e41d18fc904fa1ffc61c8a0b211613ca212c6290886134c17e8017029a136c6618e851eb600a4103840f1a3e4a7c3f68ebd1f42109495744db8886134c0ee83a3802e13841d184da89c3010c00b84dd22821ff443784e109eb097c0f444e19d7218dc64744dd802e3762269c443002e232426e84b91f921ffc44a87450746134c1ec84da89bb005c31482fd119213d2269ce1d1b8e4c4c75c43f38aa60fca221c62905fa005c26984dd071e08dc04484e102da282425c84431ed1138626e84e08a1b09f408584271659137631482fd002e232426e84f59bf2390c21f87fb102a149c3a28ebc89e709ac6de8e131d1604dc98144dd802e232425c8fc90ff620543a284f289b713746de44d3864a005c78a8089064a136c270816d002e12e47e484d30ff62054279ce2d1bb24cfc74f44e18086022400b8011029a13446538e6d1d3e35ec014805a89bb07a472a44db9192022400b863d09ba12e42f783e109b513760448e43185a37e41f0815509b705b426444d3899209f461c44c987d60f7450744b982b240da255c0171e29129620784111eb911ae1ee8a1a88c338b48c08f14886b10d471f445d9f7a4e8202dc20722e24a6c02d87fc843f005c10f8f12874b00541d2421f843e005c769846108d6005c22e8f151f36376222ec1ab0c52005c00a8df105da13ac6029031069e1172235c1ab16b2118a02dc05b00bd11963f5801380264aba22ec3d91d3d0ec63b190190d6e136a10fc01708ba11942308d23002e118c0158ca71bb23b4c020809f040e0ec43f7805f01ee38b4866821f1d3d0ec601586290b2a1f7474f81a704fa0ec2232c45d002e348c0afd30702be0cca05ac0b522d232f2231c0171cd9118600b8d7a88bb2d640d54457802e3c4a227c0290a19110e00b8cc31bf23a1472180290822144221fc043002e46047e58df8835706ac1f3925b084e042c00b82831fbe39b42cc8a2d04ca3a7a0d5c1ab002e3b4a21acf5b15e62bb2218c0171ac6371c7cd8ebc83573f7c15e801707ce036c0168fdf03563eac00b8e9f07b239b2212cfa5002620e2211c3c50abe2dea0bdc17b22e106ae31e81aa88170a2c12f91b4881344a41f744078a8e2bb21fac4ef0b26113c01143efa5e213bc35c85b887971ef43c3417f8d3a0efc3a585570e1207ac0bf87b886fb08240a381eb077e42541be43c78ce6409c1584387a1a2209c35841ab83560e1a111c64d03a70c040e98762835f151c96f41ab835606ba0f5c69d03d506be00b8f1883570f1c1b580171fbe06ac1c7823707ce109c0d741ab86663f9401990af079641fc8e987f7055a011431483e708460444111823506320d4c0b785350a5214cc26e80e903550fae25b935b1c450f1e1e3828322990f6e5118a1706e628621e4c0171cea3bbc6628ebf1b3239146fd8207005601040d480f7013e4a440e043c794a20ccc00b83e71fbe057c06dc42702160e3c06d415f808a42bc83f802d0fee0ab40a8916102be164c011844f01490e3e1c78ca6874709841358e54871f464c777820d1cbd0e2e74f82611da50e1e00b8d2286df18b481443278d423dea16dc4210e3a15e49b842b98d423d0214bc87f04af214499c425588c61172129c459154d090e82990c4847b18b4269422b86c21102110d08303da054c2378b851f9106ce314829904ee08ac950922d18721bac1b781b3038d086623081f78af23fa20e3c299254a0ddc9c441a5813e04ec05a419fa28e0a5c846412fa14e3902069c16115a9006e0dd801a813318a484f401b8c5215cc84f8e630035022e350823c802f02647e6808b07ce034c00b408b825e0f9c0a68017802e102404540d3825e1fdc0cf808b081631fc0e38c6118aa0be42bd813b13e241ac05ec34303490266097819f07ce022c202840b0812) (ReplayFast.packedGroup 6 0x11bc063814b112e2144061869f086e1424738414b82b2154429040d9886e3cac06c8ed6827f001c8c24115809640f2088d2e30805006e00d8114808f05cc80e401b802234840088e6b0072011c31e86cb0296006c016925b001a00440e8827d255e48b408883e10a0e04fc1ee84b702da06ec58d4111808e00e431e86cb0296006c0e8827d245a00b4957813324b6004400687471da209f40888f510aba07240aa8dec822309f40ac85510391006e314832505da13ac00d81110101074600880470072003492d814b0c7a1b2c7688e9d18020a2c12f81d11e0e0d141928f0f1e0a375c1e285632501074631e86cb02b2154404788010ffe214484593171e1e0f845ca8f04829700e431e86cb008e00440a5827d069e48b42d685a705ee39ac3a3802d001a496c0088ed1255e04cc13e8f031e0e15840ac81c984d60ef485488231042217c7d0838d0392023a0a5c039001a496c00881d1064a07ac74e8f0705163f640ac808f1af21ffc845814a83d7496c0088ed083a30044768800d1d3a3c0c782855505160ef40a28b9d1bad06ee0aa81591bd9052e76884911e0504fe2b185511ead011e08a80111a42004473580110072011c09f8ed104fa00340a5826b077a10dc7a983251872381c0b683dd1621052e0088ed1005a4abc099800d0d3e08241358875109210dc782832503763c1a09fc1d1008f011c08ac0111e01011e01c800d24b6004408a80111a42004492d8039001a011c7738eb5051604fc7a983251eaa131c6f7413f877a15749408dee816b0c5c1eb40478072004492d80b5001a3a7405583251da2011c78341159cea39746838dbb1ca61a7c9e740e7882608aa05ac0b51cba098472940b584ca09ac74b408b8516056493540478d3e08241458aa880730044314925b005a23242268fab0106097405a93b501ce2eec8ed8039008e08047ac8115011639746838e7f1ca60efc5d6408b827e3d2c0458ee2827f04fc0458de91b1612a4757408b8296022c67584a91a21022e0f5808b1d6d07ae20586a1095237ca0a5ccdf1b223584350840a822b04545fa857f1bfa052c22240e7816a4ed4016808304ba1134464925b0022039c7358f051da23c246bc837d1e1d04fe6e68d6d177e3a5a073c0b5276a0454016808304ba3eac92d8011029634840fd8ed0816b00b4041825d0fee3eac464925b016a48fc07381eb1a46065c74f8ed31e3a3c4c6ec828b027d07ae09380c3086e37747968f330b563a8c10481eb26f62122073c629142248fc025824309d615dc04c877b02963ea4355818d01ce14f2121c629142210243268751043f0fd4277844b15b902d63fb8133005a3eac22688c90022087c73e8de91e96362c7578f4905f2027c01584550169087e4648205802202aa0fdce9d1bae07a478341f3851202620e4c28906ae33320e3c69f12c906ee3e98dd683574dec6f541a3808a310418c80e5046a01220a5c5770c52427c3bd86ab03f6068c158413f84c204fc68e937b10b9037e3148ad905d9036e09f904880bb01140178204803b3c4c7368d7b1bb2303c74f40119fbe0044141842906d6496c00b83e70c5200740d581b3242a486417e805d1a12313c6898ce1048a33b202ec01707ce010c06d814b0ff61ff440a905325c206ec0859174803b00441b580171a46010c0088283245a3f0437584290c52169c1bb8017003a037c7168f1308c23c540ac81450ff6205402e8dd9032e04b206fc01d002e0044141922d1f821bac21486290b4e0ddc92d8fe500ba071c06f84311cda376427b8d7a81bf3d8c75d8d9501be37da0e3c0171902319464784f718ad007600b8011050648b47e086eb085218a42d3837724b60f9c90a92191872007406d87fb00d220540a592e10376118c0ea8dd88377365c6a4933f1ac5052e6d88c731c3a390c6a980df86b2027c50140db9f9212e400b843f1c85028e2a992f280bb09dc9528f932719007695281c705324ee40a582de80233f7c00b8ed30146004410f801d08ae005c7f28db31cda005c06d83bd1e22329c02e804100520e1a051c0171da600440d5821f002e18f40e480a301be3f947168e9f1bb217bc1de83590c52037c00a836305da37c40dd81d787ba29120e4c011043e3f94008821f08ae072400b803303ae294478a80171c5a3a7c0d78dd883af33dc69b8fab03ad07260198fab0956005c26e813f0086056c0e4401d802e3b4c008821f089a00bc0d580170c5236cc00e8df105da13ac06f81f31a4601148e990ed02ce081618583f883e7005c06d8dd90086005c0aa81c9832e081206dc0171c59007600e80170022087c2268db308ae16043a280db1e2a005c0e483bd0a8e075c83f91d321a629620ebcced035e344a0e4c01707ce38fc67b854308e241fc84e8a6e81b710d478a854315da38b200ec0170022087c0d58111003a028c602801b8c520bb46f880150842006c81880db0c9a149426b90190e2e137a06fc6291be22e8413e8122803b004410f81ab21d2005c6918011043e06ac874844d02da005c22b8111084236cc021801d185a30bc6fc8e431f96055410287ff06b2422c75e930904fa13242a0871d0392116c271401d802e113425c8fc90ff6223c40a801d080e36c499d8e1c803b0444226827d069e07cc91680190e8e3fcc06f801d08a613ec2a38e2c82e318a417683f50e6e)) (q (ReplayFast.packedGroup 6 0x463c192801b14a2093c0e88c8518ba31f463d8359098e31b47f2814d0362314a0e8c103231e0154528824f003618f436581c7046e396c8c992f7143106c609d89f2820707448c7862900aa006c08181b101be0c941358c4b195a31840f48c8a83a3015400d81030c7a1b2c0e38c96836318f436581c7046e463c1928a51049e06c48c78a51049e18f436581c7192e082463081d1191506c66688c67193e32441ac84c718ea3f940a689f302763162081c01b0c7a1b2c02a81c7046e06c4081820d00aa18f436581c7064a140c20b820d0052345c27e823a820718a431e86cb00aa071c0d8918f01be040c6958de11db613d475340df89d2037a0d8d18f00aa2944127801b0c7a1b2c0e38237036208340b88e951b9607461ac8a188363463c528824f0c7a1b2c0e3823703624bf450c41c7a31e0c943148283245a37c461c90df0baa436a02ac055024d048e31482ed09d637c409141bd880a3f8433d41bb81ee00ec8d941ab9eaa37bc3ca8d8e834718a42e790da828f318c6468265174e29e2056c3bf0d42045204cc62905da00541418df10159015602a82048033463c314801880ab006c050862900aa005404c80df84fa41e2056c0df03e5026605681bd00aa463c31e86cb003618a412781470132074411b867b085a06ac3918b4316822ccc0e381a31c1a156c3cb8b3b06622d1204cc6291be2463c275801501321dec3388ab70baa0ac436683a70eae471c3e84147a31e18a405681bd00aa005400d910508f22b740a381f3035606ec0e382b91db5051e04c903923fd000641a8809000101560de80ad231e18a402a8019a296173c0fd81f9003216341e3405583d618a40de80ad231e006c204834f0c9a48745d381d30eae0c1c02a823700fa051a0f5c1bd015a006c0198055a31e18a428b805503a3452c2e781fb03f20f1a02ac517231e18a411b84090c9a0c045d3821f00aa0f1c1fb81b11432287420b92fc839301449988c1c837b006c056918f00a207ec11b8a510c7a1b2c0f581bd158607420ded18f00a207ec528862908120724326921d00fa0c045d384ef0d720c1c0a3c1bd028e28641b88a16837b27c44fe81bd13d907ee2e786ab08061cf429841eb80663f9452880ad0c7a1b2c00d81c903a30abc2de81d103d507ce327901725d907ae11b81ab07ba288450d8a19038e22f470641d1a31e006c314877b0d5617541d287570c9a1b943e785730a4a1be20e4ca5100a2463c31484090486088a0a3d193041a051a0ddc25d04fa10dc6938ed70b560a520a3cef7028e35d202dc03b00b506c68c9820d1db506ae21b8c828347071c1938ef6815b006c05080290c7a1b2c3148df10506463c97683010c9e1bac3b180df06d613bc22584470346452c2e782e111da0a2415086ab080a185c1e584d90196180405641a3a31e18f436586291be20a0c97683010c9e1bac3b180df0811061e1b3836d142e17845114171a326140a0afc3bf0a9e04565d982d282070c9479a406b8c5237c4176830f0522122a02ec03b17b1006e008801b00da01ac12887f71b361d142b5833302be097402e8e6d23a642bc156806d051241fc0a98149026615ac016804502e24ba41798103022a0e14354823506a614a41e981b5004603a44638f1082e337a415f8eae822b011403690ed03460362060cdd90e7e35ea035c01b008a01b4008863d0d9601ac01682510fee41fc857874523a60174199815f02920a241568e7502e24ba408a81a302060e1406c919f0d520d4c1a583d30a5214d40da923b0046071c06088c71d1a398470a84231d1d05c60068e5d1b76394c34f92fa80d7006c008806d0c7a1b2c02e825102be3f946cd825d0e8a091c0c381ab00d5017685782ad00da09440af91d30e8a00b402286291be2040c02e816702e106ae8578289005a1a7c10482cd1092214443f817f086e06ac1798f1e835706ac758418780da0944061417f8d3e104c98540d991d6024a00dc01b064a036492d8ed31e2a39b46918dd904d61d1401cc1e91d3d006e01c80d90036496c7698e6d1a463c4c6ec8139247e3c5c104826b077a061c78a91cb1e2215640bf8b9d03e63c720c3c13902aa151c0c3403981b200e4716414b9046208440a8fa1207d04fe20e83fc81b3006c92d923f0072036426c832519d234a46958cf51a0a345c135855102ae082434f8875269e4c2206cc01b0c52284492d923f0072036419284e902da04fc0a58edb1bc23cd470381370aa2061e3e988212611052e192802d24b6012c0c3840508260ff423781b10d3e06ec0aa814b1ce60ef4135926b05163eac752414b8aa2052c44d882b261d06ee6ef81c902961f8c42441b19db213f46e58ed50aa2052c10e8137112635ac40a814f233645fa0c3c325030e06c40aa81bb10f221dc40a8fa1230a001c09b812a83771a7c220930b0aa23c8420e8b248363377c29781c8830f0c9492d8e5b1db2372c09b818701fe3b8461c825d04fa444c74a413f9c2238d47108e3304121a7c13584b923e60a241458e1b04fa448c6668b07036240ec86740d9803648fc03580390036091c92d804b27a203648e5813f082602b209fc1bb10f221fc43b881510a23e8406181c902aa04fc09541c98d3e14246dc41bb886e3c7c9598ed681b306ec06c80c7030f2204415887702b215443e98187077a372a0ddc40507fa) (ReplayFast.packedGroup 6 0x2443b680d307ba22f45c140d3a4021e0c39e82ec812300740058e38808f0584048801d0f1a002c0af876d008e388406983dd096e2e0c1c08b1d02ae372a023c00b003a153c048815f0eda058402391b7001e2e320cfc679117611bc28f404780160074048815f0eda05843c682830d66067c1e08147008d067e92d854f19ea31bc0fc8db0808f2ca40238b8282c3024400e800b0d12057e71c8edf24b60a0c659921907da361a048c01d0f1a160c04880d282470f7425b8b7a81a7153c53a409180161a24068401d803a3c54048801d0016034c3508123057a3f7c46485171ce6123c65641239c123f940a685391b49034e00e8091242a3b62048c01d1e2a031c00ec15f003a1a2c069876d1fbe145c7368e9f051a06aa00ec0d31da648540698ed3024610a4069815f012201b4780801d194e082c78b4123812201440b080d302be1db40918b8c82c310a4069809100163b4c0f59215003b01b465386c11cda00a40cf81611e0201047f2801c82c3182414192e482071a242a7876d0ccd034e069815f0d121e3400581610f1244c4900934b203e1acc18a864d23ae040a055c017015505860fd815e81a705840af80910f1a002c0e28c9701a607ea0e2d21502c202440e280c282c308d4048878d001605840af876d0a9e1a241028235018600a45cf8fe50c0e372c6b580011d2905863c4928502c23e2c0f4423582be1db4344878d00162a049a5928505060b8a102cfdf1cb64854048815f0d121db4005819f0f1a39c4141874b25ee1acc5d48ba716e9034e3c4928501a5057e0058f1b02be002c35083bf0a2e37947558359149e402452e415f80163c6c005815f0455000617c8265066e0d6409d90651036000440b415fa42a3b7a048c15f01223c520d5c2052451024611a80910d161db40af8d231fbe0a3c73681ab0cc902460af80911da508d60af800b1e35057e048800b1fbe057c11a88c91e723b6469486891ce632b4135820723f908d60af80c6843f0ad451c415f9fbe002c11a86890eda08ec4648243043e153c3c68d0518960efc13582070446057c2bd84151a49087e464854f0d121db4147821f04cd09de147803b20b5099e344878d18fe0efc01d82231eea15ec20a8e6e8487024468b80911fbe08d43448e5b0486145c74a423b846a3f7c11d84d9051e1a2410f812684a34ebc42442438526129c03c423b8122030a11acfdf0122002c1158d2f00163b7c73c86a1119205342a7863d0d963094659803b040e0e242058417082a3aac79f8f2725b60d3a115c00b01a1088e5cf934b16f5087e87881ab9182214c51940918016485492d85170356048c78a8d231e36329c74f8dd900760a4c04841aba36e00943c6800b05061acc28b8fe524b648547ef8127035634a479c8cad043a3a920d5c1fb196634bc7558d870356379210ec03b04210816423866483f71a24944409182b64964401809083f3133c0f9c80324b107662d781d883d73c5c3418f1a83d3005c76841e3897a4d9a0edc573266902663a0809883a31a1c98d40538836014a05bc705016d072e21982c681770c7c05d4165883605920e3c68b0b4902ee19480ba8367099c8894101820232920d8c4371e0103960068e3c809301140498c4100620c6419680e50676072c0244103877e040a0d1c7010e7a1b34225844709bd061e76a85491db105d625c93a719ed051e0a38d291c6605546ef4147897233d40ab8ce882473c4c2a28f1480173f7c005410396e22d9c1b98b808023176400840df81d6008a05fc0bf05860b0455940bf955e0b24565409986ca4a0c2de406b8e0a076a02dcb7f0bfa2df202ac1e31dc1006e1db83b30ce9006636f8a6080234b541ad83fc801701540088f010c52463c005832509ce006400d85cf03461aac813915500d609f4190831f02e9006e02a801b00160064314918f01be093c02d91eb1bb204ec6bd405b871e08dc7ec805b029a065c558405b871e08dc0a38a190eb6061c1ed83431435006621481c68017016c005918f03f6014400c400b80aa016c8a58289050643bc41f8429024639b46ec8d231d3e3c54132800a80b7006c02a8ca700aa39b48c7862900b609f47d682c680b702fc02a80990206016a0d5c03b066d051e1f5846a817f463c00d809921fa09f41278055017d040e8c78a51049e015400d8099017f0e3c11b81971431016e0148ed31a463a7c02d8d7a813310a4141922d06023f048c7809907dd015602a81030c7a1b2c05f41098f2a375a081c103002239ac081801b0022329400d801100aa040c0a38237064a00a40d581b1041a105c0848ee51b9a4a5468c41b19eaa37bc6998ee704d6081c28681e91d6906ae00d801100aa040c0a382370666294412781ab041a105c0d884271d3a0d6459941b1820600446eb41ab86660154528824f003600440818147046e3ad46f78ee706b2081c26d4147864a18f4365921506d60a0c91681b3001a05b490c81ab1976318c626815b028d06ae01481ab041a3c1c0d88417171506c666f879519d5040e02a83250c7a1b2c314918f09ce040c0d18df10646122a081c629003601548c7863d0d96071c0d880df02060c940e88c8518ba31f463d8c4703a709840f441d1a31e18a402a863d0d96071c0d880df02060c9472d8e7325ee36e47288d05099e09848f641b1820618f43658055038e)))) (q (q (q (ReplayFast.packedGroup 6 0x4174065815505ee0a4c6f242f79bc6051c18d8dc285eb105471b8d511c7203ec1cd905d1c360c6c0a342f3a42a41ec24a8f431e4a299c6c2802504ea03ec1cd8ea8843b00cc0a78a152562447c7a18d2d1d52087473b41ff9a4e3cc47978f1f082a0bcc6bf802717b603ec1cd828903fe3a8a179cfe527a238c42aa8ddd01fa0bbe0aa918b23550b8e66e84951f9a33a413a8d050276027c68782f9257e1f6a170c029004e356216fc20d00c9094e272849707520b2411e82ed22ba05a4129878485b70144191847f26aa19e20b0c41b07c604c422f8160857315440ab813705710b360a9815907523ce2164c56d22490b1e3428a630b89015e382805680cb027c09d82f900c90b060a0918c8297052c0c242bf8c5e0d0215cc0fd030a208c412881520a604ac003871e8563014423e847901b10176696805d1e7903361498c8a80e3011425780cd00e1076638e81d8855b1e3409742a9828a151c15441f58d020e4a040c0450e8a474485787f701020acc8b990d903ea02e2154c15915ca4e420c7c59b031d08d607588de83e704ec082c15b013e496440e812a81673ce42a48f26815307cc8b2401d919208d415680a9003a472c082800b089a02cc2338ed314d61a2426541058152041435082ad003a458400585170465099e00b8f0a846717ac10f418d8f1a249c13340a9846602a477088c9020a063422684671e663624794845514d61a3434c80bf00163d1a119c0a9020a4ed40c6c0171e1d02a6119800b031a458428b82b5020a18f436588c9046a02a406185eb02de28e211ac8c901560412119c8c902260412054c04b00d615dc054410f802e3482082c8c9021e3bac1198fdf0a2e11346e793c91cbe041474c4233919208d4775410f8466043a0dcc3fd1fa2037a08cc02d11160464890410f9192043a054c41f15e2201c240847f0b9a174c7b881b9015108d621d8ef0831b04bc00587f7005a232428b82350552063421b80c31e621a349918ea2831b012c15a88e1257606340f88070855308d446480aa850f005c7824235825e145c3fb8133089a3f7c11a8e5f1d32373c082cd6f020a332a11ac12f0467002c28b88c9089a3c6c7898d7b1bb23a7c0cdc09f055105d64f48a71093e124c53e8aa114d505be346869f1e7d04be01c812f1db9057e01682f2827f012c09f412f8072047e21c8ed281833b6c2098ed480af1c0c200403982be080c01c8f1900ae38dc2a883bd002e3c2c6f18157098e4c3c09b82a11d52208c4108d2d102a1f8c028873f067e36147a1814f0d1a047a02bcf45029a378c060868d1e86015c24a9187050d03060a68fd9140204ec6c240bf8d1a1a7c7a1923f1e79012607b8048807310e401c404981fa35f201cc15f0406012401c8f1d1c5a329c60480c1186a0ef46ec8157026e066c6bd9219029e047c05f86930cfe3a7c1438f1725be16a42a690eb1e2102fe043811f0cfe04bc72082ab0c6a006c0b78f9327460c6400f8233017d047e57390d5155903067ec80c11c5a08d46bd87fb102a0ae2060c699018100e621c8203029a01240af8f1d194e00e48c38fd9092a37647368d7b040e0a1c09d82f9219a121c55e932115ad00e66538d231bb209bc01c826f029a021c7368207023e015c78d404988720122060c16d028e284a024c203180a030469188c90092057c10180c11a46232471680451cda09b40168fd90fee366c6ec8d7b02660a1c015873f013e4c1c40d8817077a0be42438851101202bc07a906f00e1030678e820302be0ab40608f0102ea1a4c15f867e818338b40ac8fc90ff61ffc40a889505623c440ba869301823c5a0bac08902e90afe91f8f1681830b6c06042b98e7e3762158ce2d26263762156c8c9040508962e7863504490a8609b814b261105d60ba816d1425080e86b811304050a6670d8e5106f23a8214ac1a3247e34ba133c76514fd090e31a82ab1fa503c620f8af1100e4b8c078423b8fb20eac3e74235994e348c9548e2c844b436c186419b81ee06520b0c0510cf2307422484b5174a16240b0819a819b033457042238ff24372105c0f926a632fa102c1552611057e0af8f3683f7499c9a78230834700b420f88dc82c30c0425a87cf0e76068c176415f88723c52024d07f1b36474c024816e80af015c186409180520002023c0471e2a1e3400e809102be05842b181fb0d12048c0238607093202440238ed883f70584048878d003a12dc1ee804700160e5477f415f808e031a048c047003a0244141921902be390c6cb83c11c86050492d8cc301ee002c7b68df903f6060c721815302aa34dc04e88e11e9907ee411806903aa3f34742415f82c2158c04882832432496c023800b1e7232b46c080f7078205040c58823211601a443e88e7082a105c7908f3502be39cc0f5c1d51bbd0586023801d1c65024602380c71e29011e0488161008e002c76983c51e361a2c3c681c58eda4d32048c09102c2154c023800b1e361db414192191af62db46ec409182c2011c00e878d0b06154c0058f1b1e2607143b6814524b60a0c0488ca70146348c5a48fcd1d3e099473640a382b24aa48c480a2838b154c3c68ed31e361a2c1e2876d04450586023801d1c59057e141803517be08940ef81d906924d0a048c6b316b9011e0238091057a00743c683dd0d424382048c0470d420af400e878d0016) (ReplayFast.packedGroup 6 0x7ae3ad857912560f8a066c4e505da18ac11e814d0ae244ac2429075019903a6005807d8eb64ba417e91ef154e18ac03e865505b64d4203ec05125d201f491a88e1257631040b380e9062e0bea076c0ed11c1077e0f887e683b70994968419d86b205544fb87fb033a46120c9c35902aa064a0cec009000e0b120c9c29322f61fec40a8fbd044e04a20c4c2750929038e7f080e2830f23840769368830b11fc2e790e682d7053c244921882c31d6c5d185790ca24bb4495850b0b160dba088c14d20ae477c376857109ca0bf483a833d215603fc0ed822c81df154410a40d980a2238406c80ef02220cea023c23d069e0b6419a4001808e000464b40478002011c00584b081ff0bf4318814d23be15c482b91bd067a11fc0f640cd88fe46f202ac05105fa11e416482f12122100c39d85d70c75011e000804708720622023c00103d2000472d80551dbe10dc76b8bf9085210e476e80cd04a6011c34486851dc2058476d404788522fe41298ed91dbe03fc7108551008e3b6c20b82c7088203dc0818d6b1dc2053c10c404788522fe4129841b0cf211dc1918131008e3b82066c0550052000421b8ed71daa033476c80ff1c420ae46e540ff9fca421c6e58d6b01da4f0474a40cd80023b5420a80551dbe10dc76b8bf9085245ac17e8e2101fa158406686891dc22a9c2b78255023a2792066c31b1d2a110443c8fbd0fb6372a02ac001086e3b5c0f484391dba01547ef8e5a80ab10a45fc84391dba03fc0b28d1700763b7c0668d171dba09f43178ed922aa3b8402a81f91b9505963aa814d029503fe21c8edd1a2e00ec76f8ed5082a03fc18d862f04fa061c90c8d6b2582414c175902a81ff345c01d8edf019b084474a405382ca014a03ac4e525b20c7427c4001886e0004655807516923f3463f8fd918aa322c9e08c6080eb000403a800102d6312c21b8cab1966061465684391962147462a80ff22de04cc630809f032603345c840ff996603fc637815918fe040462a8c8b18c2064e6578cb3087232c407f8c6f002e32943428135013e0dec5c8840505123f443f54185800210dc65580ff18de005c652816b0852052c654867b085a10e4658851d18aa04741d6416b800205ac03ac00b00e905ae0008c4b086e32ac65980ff18de061421c8cb1008e32d43ad8bdf057e05ac63f41858002312c21b8cab196603fc6378017194a139402982ed1952158421c8cb10a3a0c6c6458293030a31fc8b781df17be1d0437783030a0e31841ac82bb16bd061607f8c6f063605ae6458c6102aa0406132919081ff485403a40e39fae0ff2065c155013e0d6495a90b3025101de0aa8bd48003000400580770872099a03bc001001610dc87b84391a5a3cbc01d80cb1e7a105c0718d85004e01dc71b80f7276641748d3905302a63cdc43d908301fe3d1203bc49504ea01da071c14f1fca447c71b8e7720fa113a065c00b21ee34b401d883f1fb201de6c28ea91f9a378c2548e7680c304dc0aa918521261fea000c43700c22d2400084391f9a0a1c7ec8077001a005c74e8d791cd63c2c13280f705f20a0c2ce40779fb22d2490a8f0b1d5239dc6c282451bc500960ea913f0fb500060308b49086e014491a88e118820a2414d80251fb23f342de8439000201dc17882b101b219e4201831901c6106c2df82ff019636e46ac8e110f2a39ca065cb490202032c13289df1b0e360c3428f828197099406541019b86357c70d87951d4901de7ec8b4900a231042de8001023a3f3403b8e6f1ab24bdc07d89e080ef2d2447081531fb23f340288c410b7a000403b811d04ca032c02489db13c20a0c98240cb969238dc5eb8283145101de7508e511b86357c70d81d5258e2f52000cfcd1fb20b845a492151bc63aa473b80011b09009621c8f2f236e00cc6bf80251f9a39c45a48ea300023772030c437085201840878287002e3c3421c8f0b043a48546bc800d00ee1014085810106aa21cc7878e6b0ac61a24023856d092e084a03bd215001a005c8d68dd680c310dc21480cb0872067410e80611a5e3d0c6c3803b242a009c71c82cd01ee417420b8f3f00a60a7479c406180c208740a5814700ee33746748cf50f2a34a203bc03b1f2e1fec3fe87ff00d22054829908b112a05ac88f8133032607ac07b93b3045e0614202841710e601da0f5cd85178236046a38281149236220c9c1931b6105ae0b581eb1ce636e43ca8d5883d700ec5ec81eb1e6a37843ca8d8283d707fc07b803b03d60a762a882c0845f378c39f8f3683ff36146c08d470aa229249a28d890ed61d6c2bc90b082d700ec6d88d510276064a030d215092a05ac7e6825d04ea00ec0308e76833b10e46938f311e5e00ec7ef8e7104221664751416b8af641ec24a814d1fca3f34012827519d2337409d8d0505c6343c04f80f50fb60d640ce822f1085052e23c84e5053a0ea4164805305da41341db8acd02d60ca423940cb886e10e40ff821d019634b46928cdd242a105407d811d19ea15840a5911f19d21e54694831b047a343c1b1835915222a3c2838bdf0859052e66e8d05242a33d46748795013e34a49e1831b101a343c3f287da8197087417980cb1e4a38bc6be814b1cde376c8d6840510e619ea0a5cddb23560da43fd40cb843a032c01382e11aa2447c02485610266351c0aa814a8197105410e82f50092)) (q (ReplayFast.packedGroup 6 0x38dc00b8f0b017e05fc1048360819710e407580cb1e4903ae0008439005a01641f280eb1c6e005c785804b083a01cc07a91cb1e6e15443fb81330b86378a065c4370872000402c83e501d638dc76e8f2f17121fdc7ec8ea90266378c0658d8481d710e4609800081d308a446f908f03de03ac57840e183064b1c05740d78002068c00640a9802e3c22050c8d3239a212203bd2191ad601dc6e54093895a341203ec24101c1019e022809302d202548b991090565015603c92ad03f900fe2a880012722056414788010ffe22fc44a86630e42148201ec20900a9000621c8000802b05340434001802e00546528015002e3c2c00b801500163c3401e80150002005c01f8fdf1cd500fe346801703023a74317827d243235e417e8f07092a0424006403d8156005600a8cb1007a0054365803f1fbe00040058cb3189631fc0338cad00fa32bc10480a100aa322a050c00118fe01f46578209057a08dc11f862f04fa0e843278c5518fe00048ab81ce80fb00040058cb30d1a0a3c5d8807d1916097c0d591910eda056465a80e918dd01f6000800b19660a3c317827d22aa32d42a780a918c1019e000800b19661a34625828f057a0c6c10f403d802a00f465840558352097c5e1403d802a00fc7ef800b196600040768c8b051a00f4656868d18fe48a412f888503561f947e785bf0ed61db443f8849183a32d4202875b0002002c659868d059e11041dc85410fa900fe00a80a0807b00040058cb30d1a2b0c637843719560c6c645828d25f6318200ac1c500020af401e80151fbe3aa4696828b17562004428803f03e200e41308450807f00540e2803d1fbe34b4754800117561fec40a803f1e8601542958e3680ab3084365843701fe3cba01fc015038a000415e8657007d005601e81c500020af408a8ea9002a07c4109803900aa3d0c03e887f10f6214482980d71c6e05c48dd8f3d082e083c03391c901ee09746c29219022505c600082bd00721e3410981f10b0a29d206bc03520f6063203ec0d708823cf42028b9280ab3cdc15e8039042607c410c828d0eda11048788405033d005608a805100022b0c71b807d10f6414c00a8f3d037a083c35f80671e4a03dc6c290c70225005603e887b111a000401e811500aa3d0c00a8ac31c6e014497480890d9616a42e791bb265e08541088f2508de11fc100856101fa12cc38386210b621b343c0818480fb000401e811500aa3d0c00a8ac31c6e01440b88f3d0d7e10dc03e8f2482e302248dd821102e1015608a8ac31c6e071475480010d1a0a5c000868d0cae04545618e37007a10dc797805514ce05c69858f24822b3f7c01e405d9e421544717403f8d1a08ca00ac05125d21b2c35083af03e23d1479e82af0ef616a42e7821b265e096c00a818508fe079a01ec1c5000200f401f8ea91cee34b494f828b04be081c01d929b14ce2eb48da91b900ba0ee435081f11e864c647a2403f807e002c73c80010d1a0af411940e9829a29da01fc001007e0af400585eb1a5e3aac01d8bcc807f0004103868d03020874687403d838a000415e803d046e00fc117407d8cd23cba01fc001057a08dc8c98051007e4bdc049835d143100fe000800b057a08dc01f81711e7d00fe000800b02de0af411b818102e23a9a01ec1c500020f9c36582bd0bca01f460d8c1f1d5239dc12f820701d207c4109803903023d0c2e78b93080a04541c483c3077600fc01e885b1166172453d40e98002081c0e28ea904be022456191990422085471b8f250d421a3407e8f451e86019c3bd85cf0fde117433b407d80020af4005807d26d2482a03ec07d001600040ff80e91ca239e47378e73082a152422088791f7a040e1f48db881d3000403e81ff0016081c1138415044a03a400581ff044e105497481811d4a0a642a4814d088229dc0818eac844f3a840c08f26844b0004103800b0192060479380e9816603a456241ff80164ba415e868d093639e47558f27016600a4103825f082a03a403387ef0fe620bc7de908b23f610dc2cb8311226e441c9ce816b058638e49808d8681d303ec07e8d871fca38e203ec00b25d2022400082bd1586466403e829903fe39bc708841501fa10dc2b0930b1ce2220417e80e9105605ac73d8d59078a062c09a8db883ff081c0c081ff163238e203ec00b057a1a3424d807d01a1071684882270002071479e82bd046e05c20e2c227038a424473b41c5838a089c6968001057a090c0f88f3700721e34112822d1e85090e0008227038a044c10380291a5a3084365805309ca299c186872d1e8507168488001057a071411b8227045f05c479e42159586090a0e2c227000208bc04482bd1cee08541038f430d1a091479b80390f1a0efc0e24245a2d6090e8cc8e3716323c92117c113044f03b47ef800104fa43f4113800b063609f43179155045e090c6978f391b0e085c6f24243840e002c24d821d0016126c66e8d291a620be413583bf0eda153c169884b109e20bc45a800523ce1eda117c49b1a0a39cc73c8e7b045b1db413b42278002002c0938207044e10dc693821d1e61089e00582bd0731086615e8218843b09ac8fe42199e6e040c01c4215848634b2109c2bd1e6e153c01c421194ce466469641ff9a5e466479341f9861a06b413c81ca81df085407785631a8107c615e86a1007107b6317827d0ca5) (ReplayFast.packedGroup 6 0x1b400e80d70061015e011808b09b2008c000803924b6007467a868d00fa015c05f407d800200c401180171a42107c025801d19ea1a3401c800b06360ffc68785eb0b7e4bd499c403180fa00c401c800b1e7d01f601880230072002c0008d2f00da01743a2801d1dbe39e47558e3902de082412f8875002e2144786887f02be05fc793403f9ca64cdc6dd4031807e00e400080a900fa0004054806d0062030a054c0ad006300fc01c8001014a00c403ec01700ba1d140af80a91cd600f474e4031807e0294346807d004633d401880bf9a1e4cdc67440318002008c00b8d21239600e4317827d0c9e4864018809302da051c682915704d62c32052c001011601b40af81e88117008c01c800124b6345a03ec8c9000100fe03e808b057a029401f8001003a00e4005802d015a02046cd87f70b0201c41de8a58815b008c26c40a58002007401180390016003467a80810e8a00b402e80d880fb017404582bd014a005c000801d0d1a00e4005802d015a01f43a280d90167016c1468e9c815b022c34682bd004634ac6828d250412032c07340a5800200740118039001633d403e87450671022e05680c3015a017403bc023000210bc01c80010e8a3f6474a8d6b2782372a018c0010096107401c8031001606e202ecfdf0071008e01c8fdf0045016e74e92fb1bad00fe0bb855d20e1008e01f80390016034402d8039001600fc0448023015a39e476f816f0936017400080171e1a05dc00f805701e1017600080390016005c786841f0096309476f863d0d96011c57883ff047a3aac2f5847f0b9a40c40d4825f0d9a1c5431383bd04021f7c165403f807e02b4011803900160e6201fc03f00461a24346868500b600e431e86cb015a3b843ad805d0af204c44958077011607ac22c8322811739d477d81db1d3501de01c868d0c5e09f4175405d815a00fc011868d00b6022472d8ed902b2015c045403f8072008c34686890002496c770856f0eb6143c099805b1b960c6c0c98e94804700fc011822b007100fe01f80a500ba008c02d80170072002c7868f39059a154403b403f804602b401f40a580b602b4011805d007e00e40058f390166056403bc2a11bc9017601180170072002c000805d23963c3202ec05b015a008c01f84e500720224000805d00960c6c03580390c7a1b2c0058f271cf217ac2b082ed02d607ec6c3405d802e00e40058f0c807f00e40058ede8047017401180ad00b6000406180ab2396107401f80c680bb008c056805b02ee022402e8077051e02941de826b028e49aa052c001002e472c1de826b24d605546eb4077802e022401c863d0d96002c7688bf902ca3b640ac80770117040474a40779db215440008039005a18bc13e92af243204cc6e58d6b020a0ba202ec023015a016c00b8089007218f4365800b00022f9c7358e5b02ca107401f8e728047008c09380ad018601740558001009601dc20f83ff0b7e22140644077886e3cb401e8ea280bb00043a28038804702b402d8089011602fc03b802300ae00e4005823280af015c01c81770c5e09f48aa814702da0f7425b85851635015e0bb856100b9008e000804b083e015c01c863d0d96139418d8af107fe120423f92e3005a0bb4011816b014901de07480771db63cd4147837f272101de07480bf0196022401c800b0182110443c887f1f7a214403b825d04fa41cc2f592671d2901de0bb8089028e01da060c4050826030401f8f2080ef21dc4408fa11056473c03b8ed481d3032c044803900160c6c15a85eb02ee03a41ee84b716c503a62b78a36819705dc01c856100ba3b54791831b007a3a8205fc0171e063b442b0828f03f63f646bc408b815a016c00b8039000239ac7378e5b01164c2c202803f1ce60c6c7288807267216fc424889125f1022e01c805b0ac22204172882b0a3608c46ac401f8e3a000401c925b0096107c02b875b0af21f6411d801f0231016e02d8039001638e4045805b000200e492d868d1c41022e02d82470116016c0568e331c4202fc70d81d31b6102fe01c800b1c7238841478001005a09f49579219026636c469d8d50815b00e492d80008117016c123808b015a016c000804b083e0ffc2df8039063600e400580011c72384470d925b110a3882056c0ad00b6091a056c05b00720c6c01c800b000238e47088e351c36496c01e8e208117016c006406f85f2069202dc0010072496c00e40398872000406582bd003a38dc00b8f0b017e016c03791cb083a057c79b80391a5a00fc1e28f4303f23aa4130808a80df032c21c8001057a007471b8f25002e3c2c0378d2d0346016c1ce817f0ac202fc206406f8872000406582bd003a38dc792805b002e3c2c05f80ad02fe3cf403780e9247e20a475482571e8502b6440882b00df10e400080cb057a007471b8f250ac208146f1405b8872032c00082bd003a38dc00b8f0b017e39dc0378f25239610740af8f370072084c696803f1e8648fc09f8f3d024a08241e2878d00020af400e826b015a048c1ee84bd00b501be21c8e770196000415e801d1c6e005c78580bf005a15840758d2d0346237491a88e114ea3cf4144817f041221fc510885100de05d4168852d078a00e2075c4390002032c15e801d1c6e39dc00b8f0b017e012c0758f3d083e48fc7a183ff0b7e46bc6f140eb8872032c00082bd003a))) (q (q (ReplayFast.packedGroup 6 0x8ce089822b80623f7c0188fe50b32083613b82048417496c03d4031811212340bb8030820f081408380ca820748a4081403183c200c2104c13d0409079692d81e18876084a040d25b010106ae00582ac81770c5c05d41a183c244d40f2419d887a1fea089c01d00f5041e07d80ce81c701940ff40bf877a09ac165406580ca00c205ad2cd074e02d2032c065017d012609a8048819f00a401d82072291012607e91ad0092493a05fcfd9017d03160bf803f007102fe000820500f603140bf924f026a012625082ee8003012400081e880cb015405f8065019d03860bb8155141a2ae451a40cf819600e402d825f007e05fa066c0bf00ca195c06580390cfe016c44282730b7e003420f880680cb02fc01680650157084c02d92af029e05fc10280f90155019605f86570cfe016c067828f077a019205fd25b0cba2e247ec80bf045a08a46c2822b09ee378a05fc0cb001a3efc01c40a982b2057a02ac055015234ac0548fcd1a2e424434380be81570ef40aa813701550316102817f235a01ea054c0571fbe02a2055d045239d02a67e6805b04260ef4343828f04de0196032926a80ab015410740a591522ba202ac05500ae016c147868701960824135806523e5024e0aa809f01c1015602a820f24b60a0c06581ff243201ec01480e3022601960aa817e80ab01540328d05024a0dd40bb80ab014a02a4216820d083203f459e8239152d019602c87f71fb2041c1ba8125012601940628a4080cb337407c89e680ab01940ff8fd9019a0152089c0490832417202ac0cb042600e402a8056819b09d490c81250196038c10982710199038e0898233031a2ba48d640cd885a166c5ad841900f501561389073108220c42cd8ec900aa07a2032cfd9171200e402b82050196019410940c797724e4201fc137033900c603b805d007e0684018820f119245e490a80c700b60a3c87a8801117e053432b81fd085229dc066801704160842063c14d22de48544648657048a2ebc06880c714ee033414780e303560852018c8c9050e299c1078405004600ec0a6803100b643d43fd8fbd140e032c043803907d205fa018c18920f612547e68fe50072003c12e80cb02fe06a4018824722150a1e464917885033ed403c41a191923f940d042678352071c071408b8072022c0bf41a1841e0534011803b034248548b78267043e073c86e87ed1f4202340f9c28908ca09520eec17507d207ea0d0c023029a461c13381dd00b605348c3818903e615f40d041f383fe0a047a28d85044e378c2a581f2850332e413bc0cb02fe4f0401c41a1829a0f548d181a1196e41647f341dd829a195c8ef90570dda016c23486c50d920772133ca4d016601f407441dd831218ec17e41ab8d161db40d581dd0209082e34590f080030004105426580020e2a12dc001071d095e00083ea84ab000416b4253800242fa0cbc001032d0946000856a848f00045c7424580022eda121c00117a508f60008df484770004723423380023662118c00117c108be0008568845b0004743422b80023d3a114c0011d81089e0008f6a844b00047af422380023bca10fc0011dd108760008bfa843700047b342198002390a10ac0011985084e0008f188423000478a420f8002348a102c0011af507fe0008f1083fb000460441fb8002358a0f8c0011b2d07be0008d9c83d700046ca41e98002315a0f3c0011b3d076e0008d52839f00046b741c58002364a0dec0011e3506e60008f6083470004663419f80023d920c9c0011edd06360008dfa830b00047244181800238fa0bfc0011bb105d60008d4882e300046e3416f800237fa0b5c0011b79057e0008df8828f00046fb412780023802091c00118c904660008de8822b00046e7411380023312087c0011c8904260008eb8820b000464740ff80023a62079c0011d7503c60008ebc81df000470e40eb80023b0a074c0011d01039e0008cc081c7000466440d9800231ca06bc001197d03460008c988197000473640c98002397a063c0011901030e0008e128183000474140b38002356a056c0011d1102ae0008d388153000469a40a58002313a045c29304d20d649cb808c80fb00ec11190f4807f0004789805d1fca00fa03dc001194d01de0008f1280cb166c02a405d800238b201fc001007e348a02dc0011da500fe0008057007e35ea02bc0011e2d00fe0008f11007e1064011403fa0f600d4011803b01f6000473682df1bb100e60008e9e806305348ef90570dda038a011c0011192329a00fc0fb00c9005e0008f1c801b3c04000c017001a00c401180390016000414a8f0c801b0004006801f0062068c056401f800200e492d8031001a068c02d805d007e01dc3468057003a007c011800b1a1e34c42f582512671017601f8057000200348e580310346008c01c925b003a007c077827d2432016c0118cdd19d2159c698405b8072000492d8031001a068c00e802319e900fe02b8001001a472c01881a3004634a2006c0ab000200e492d801d001a00b40188057084218f4365800b00fa011402e874521d242b40798073040203d403b868d002e00fc045807b051a016a03dcdc500f63582045c0171b1a3acc2d08dec80fb008c0874077814a015e03b800100ae00c40d180aa80ef01f4000805700da00c401c805d0e8a068c03b868d002e02ca03ec00100ae) (ReplayFast.packedGroup 6 0x3c22073c05b036201747de91c5100222fc0e88043050a00b41498089002208fc15a826107d20ef45d68a3504020f740ec818c8193016c05991cb003e03243fd8fb9001903267de8102816701ec00f8293007602347ef87fb1f7a032c914805a816300440de925b00f60a4c11f802f007602343fd881500ba05fc0cb8f76805f3f9410280b100b6044c01780270ff620540f0817f013e40141ab80b301962da40cb40b39f7a00ec00f9229007209f4317921104b102c67f282051f9a032c0bf81e10416166401d80ad895200e2038c5530acd015609191cb02bd00be00f90f500b5007e00881bc802744047f0915f05f9001600e81a28003083c03b800103c246dc0198fdf16920832000c07703fe00140f0805b00ba15641de802f0002366c01680810fee01c42c0846702722de2000c05d005e004c0a28001077a15640c5882300f608140de803904ca009c22a801e80270cd413e81510026072a01bc21100724bfc0bf402f80ba0ef42ac8037005e366c04087f70b0201c452c4037837a0174019807b07a203f44118825105e3ef48298055006e2b041e8882520a6208c7de8fab007247640064037806e09ac7ef80ca806f01440568057007248a47d880cb034e45bc14285af006d02b63178fdf04fa0cd40e581a7019600a41038f9f0385007e146801e800b080c7ef8004803f01a47de80b0800b00740ff801f0346088c0cf80ad04d6081c7f2816f03de027c17c813d101a201441a8f9d000a32f42cb834f01d5007e0ff80cb016600740648ed701ce3c147f28207081e01040a3801f03d503267f281130a2e00e40bf87db1082202410440b381da03040648fe502d602cc0cd80f081db04947f280ed028e07ac9e080f2824b049411f8fe5041904967f280f180a22b0c0c380ed02e203c4470840303f6150c0a9913c820f10ec0a340e1820a46ac0b840df83b6085c10c401180220442062c00b042501860e6822e802300447f2800b00c2004410980c500b601741098089042202940ac843b00ee053c0bf816d026e2ab2030c01104260184062d0c704650186008805d0426084403080cb02fe08cc019814f256206cc01c4061802209fc90c82328023002c109801101c20312008c011018a00ec02e823309ca0c340bf8061007103161028211002202d610b817e8153017495487fb102a1cfc0bf401180f60044054801d00ba0034109823300b6081421481fd042600c40ff80c5016a005a062c0430d2e0f1408380390c6a0bf41f98210816b11d40d540a9840a00340218b891f9a00e406584a902fd01ae1de874d071901363b283dd02f2297a025c09f026a1352008c0b500f60f9c0188089247e094409281ff0426081402b80cb2396166c9da821100ba056420e85d9276a04fc541804b002206d4062401b815240b2008c63523961074025806b009a0be458a817300360042062c02d01bd02d605a807b003a044409f823500ba084c01c805b04c60312088c03103fd02d6018807b0e4e07fa018c0b5001600c410940638e82093c176403180c600c4070c39f022208ca052c697025d018e11980a501c2050c0d5803b006202240a6821100b605fc1238017099e152c3fe87ff07e2414c44a800d0a42173c23783fb080a018c065808703a600e20bcc7490e9a086a0a1c233006205340c48fd9223e00e4065817f01220812052c233091a038402c80a5085a00c40a6814302f2021c01c8211023e074c5cb4143806205340c4911f024a015c0a18211091a0164052842d00722e5c0ad835916460d745b94179824a08dc12d8b3d00ae050e2cd80ca81c308cc011803081a3007406840cd803a0852018c03100b901261de8048806302d4005803080930a2c0704031806201240de40558832438a024c2031fb20814109804901f2015403b8559028611540664049809205e4109403f84c200fa0bcc17b080a01540bc84e505fa0c3411084e5061a003401c819721f1088691f880700ae00e433583af051628e20bdc055045648fc0bd84e5061a003401c822104c6003401c801705160caa0bdd23f02f508ae02a817909ca0c3402b8039075e098c14588d310963ef40cb8a9c82f70844438800c82f303e4108854d270e05fa083c26302f503361de874d2651015602a805a816b00c40de405584063f64024802d1f9a2e243fb80830266097410280cb007205fc0cb81a902aa027c162404980f60814024817e806300c402a805c81570ef4070408f80663eaa03eca2b016a2892032c255011d015603e810700b601ec02a802d045601dc055803904c2031202ac48d011210ec03b8055087601dc083805b00ca01f403d8657011203340bc826f018902860b68a0c80cb02842468089045601dc3b88064845708ac1de828f0ab205145ce817e814308ac14781070cae123404482130cfe10ec03b8065029e021c050803881530554054422b820e016a03ec03100fa0172067c43b1c6d01f608380fd0456016c067807d019608147ef82719fb2080a119c43b00ed08ae07e8059020e195c246805b051e43d40678801019621447ef8a670cfe234a083cfcd020d04e622a8204820f08ac11980fd0272041a119c03100b904e62ac817f02720bba115cfcd020e079403d4107811212340328076806300c47ef823304563f940834245a45200e211cce73245203c2083c10700b5)) (q (ReplayFast.packedGroup 6 0xbc01880c5007a00e4021843b0075010e1ee8063266500f6062800b00ba0ef415e801b09460aac577804c8063017409b801d037a4cdc018803880774cf403b4031806245bc13c821304de2b1a018c05d077a2b9c15e807b0196294c1038abc805f01741de817f057a01ec0fe8429005e06f433f86870426015c8b780470196018c01c8197040e4ccc5298ab0805f00bc00b801b0ef6390404c819713e500be34b868b018a06f2002c63d014900060028000804700140ae401d805e008c00d806d003a017402d80cb037a00ec01887f71fb204cc102817f05f20ef426280390e8a09041088071025d00ee12e8d9a8063006c036802f037a016c00e805d0466084c0408745006d00be011801b00da002c983931c8053002c0f04023803601b402d8fdf0426007402e802d003e06f413783bd00421fdc7ec81331b3609e401c8037032e019c146913b01d900867ef8202803f006c036805b1fbe084c983803904c642bc144907f02a6007402e801f00ee3f640bf8253032e0a94102401f9fbe078200dc005041d004e0478204802301ec1088205102605fa002c02f00ee004415e801b0226006c00f801300220444002807b00ba472c0fa800c80370044002801f0d020a3c87a880110a2234c02e8011003e0014503803b029a032c043808a80230044009c0210421004602d8fcd0022010c088801b218e032c102801300ba0624056817e80270044088801b218e081414f817e802300a4006801b09ca04442b68011011211e416482fd20ea00fc24284290296014c01180128053047c0024021805e01dc7ec8020804705348d184cd247900860148023000a004400f805d0cfe008402d4029840a00a403d8b891f9a09da014c2050152008e102801b016a008a010c28f018d00160468213000a006e0178076800b012c268801b00ca00440108223000a03ac7ec826b007600a410381a903de0be40df92991059008600d804b00ca02240f9802101a203fc01d82808043006c7ec88c90096019413580210062081c87a91fd0ff61a2c7de92291d5900c61338104804300bc04481b701c61d6c0fb91ef08a600c43fd8020806301a47de922903ba05c4015806e804343d406782148037006c0258065002200c411d8b270462060471080ef007a06a40e3810f030a04c414890e4803701940bb801100620124042816f047a0e4408a81a9038e040401e8127003600840c64049826e3f64024404b80f2053c0a6813300ca0044018807d010a01240b7823d02ea0454080804b07b212e402c80548093021400881550092040404f81ee810b022400882b501d6095407f80ab02e101f603c814f029a0194008808904fa02140f781cf051e09ac1de807c810b06dc0a78085174218bc13e8079029a04cc03280110062022417c80a102de08f4121811504d60ef404980b10036059408c40a185f200ac0db814f010a18bc13e8079029a019404481550126028c58680a11626095c1c1875b162d028e10e8031043e2e84008808905aa05b43f58165034e443476840a1a2aa0f72049c26b077a2c3455c8b54810b455c2f081ec80f3053c0a6813300ca0044018808904762c9c0ed8231030238846d8802b05f20a3c135809f17220864272816501ca010c7dc84a90ff603bc034827d0c5e06940588453244a095a032d21500ca45b46d8925b01b200ec018818104620a0c90c81db002208ec21481b70112037c0b280e701aa12a432880a101dd019614192190852496c008803100ca06e40d181ef02c200a407b8193010a0044099816f05f20f04049406585064864214925b036e00bc04480e302c202fc0f481e722da04cc0ba80a302aa07c408084e5066a07ea025c04b0ff601a47de807900c902fe92d80bf0b32012e070829300f23eec4218123093a206402540bf8ff63ef4034925b00f2166403240a18a020cd2032c10503aa05c2024c1550112004415a8359025220643ff80650092088a032c08900c9026e10380be807f13b439d82ec805f00bc01f408d81963f7c109403f811a0174050809b03ca00fa050c031019207fa04dc20500f606ec108408d83c200fc01991b6807f016c018809b018610ec06680a1011a08f4084803f0301028604d80c3087603340448011056a007c02d828f00360282066c05b003e00c400e80cd011a08f408480d7033a43d2066c227019a3f7c87a8f990471030e21d80c30062036c046808f0449036e04d80c3011e089a04dc1e1003e016c06787fb1f7a030c01980310552026c0c0823d02920fa49578108819f0a3c87a91cf22ca048c00e84b88137016c00f80c305521454147801101121fec40a8fbd019e056c06d809b00ba00cc0a4810d1fbe4abc8ac82b520b22832067c0331b6205247ef92af02d601e40b840c380b6033c31e802f01e23f7c00f8031018603a4154808d1ce503c600f828f019e18f40178011011206dc135805d05520ef4078807d05f209f415a8a35068628c2078c031038a02340f840cf805e09ec00f80310876033c11282a9011a089a076c83d0491032621d808d84260234064803881cf030c072824d021d032601784f109a202ce047815081633ee43fd865110be4e3a02ac0550231023601780110162007c14980b3239600b4064828500b6039c3fd884b011a3ee400480e504c20ef499c81c705961a1c787820103b2) (ReplayFast.packedGroup 6 0x580070406001400480010f1a034c00280090002004400182b70422008c0de876d160204ec0bf4003829a000a004c011001100060058001002e15e40088003004605fc007814d002a004c2fc80ca8013006c0074001800600440008015001d000600c80011fb20b8410880cb03fe008c0bf80fb02760be404f80af100a3e74435812b0c6e054c004800c80270bfc1a380bc801f007c1098003001e00d483d8232801f05fc01c800b0196003c006802100120a240a98012801f06a4011800302fe027c00c802700821f8421d884100ee4c3483d8289001e007200fc25d1fba007c012826d04c63942012c25d003e3f74754825f1ced006600c80028047002c10240198032044a00dd0cd0035008691a801a803f006402d401d812a006a00ccfcd0022000c00c907b003a041c00d80110006006483d801d169201b403d8fe5087603cc060809103d5007600d8b4900da01ec6f18229045a02448d44019803600cc5a48019007200cc1348cb9172e0d648be881b0fca092c0d480ca8033378c114822d27823612009c3590492210c40c812d027632e2004c8e1003500160018001803600840048001007e0012000c00909f2000400f80191dae004c13d4019801206f48b0807b0032008c10380ca8033002427c800102c615d429e801f00423f7c90793bd25b200743b282a70322005c0f180188047002427c800102c615d429e847b23ee13b438c801f22c210a401081770a2a00a401292c508da008a014c68b0d02004c7a24025891a2c2c5a38b51004a2d3c8058b31005208bc030889f166a23448f286d7062a1d8c5a687171ff500a63cc93ab169900963c9839724da08ba010c42902c6002401090870001008601481630aee1c6423c802109762c82011c1df065d00860b185770e3200a401084c11641008601084e50026080a010c0210aee138c0b1871924e60092010c01f005211e4246802102c615dc3c6916102ee145425f871d0986096c11b810b16122a2459d8b3701ba08bc44f889d101e207c0be8023165e0c2480383048053058c2bb8719164200240b18577243e000429e877f0e32009608b804f241d00868b58020803f10a41e7401d809e003c0048fcd01064b6413c82b2801301d400440058f0a05a400240139fca001a008c00700173f9400140079fbe145c1064005876a025a001c0030196008400180cb000e06f402e8fcd00b600141428279042619fc01c933702fd001602e800301963f3402d83bd006a00142298429243201fc6cd82050266141427f817f002201ec07b802723060bf40218809216e18e40d688250342060c05b815320cd001e00180cb003e001c004c02900ed001e0038003019600e47e6805d00b6002c1de800508a600240098fd90409004e0bf807b018a029c07b8011240e00ea005c05d00b60ef4062800b000a005c1ee8749067a297a004c13702fd001e00181f90195000e002845300ba006c003805b00da01ec0048077028a004c17c80f7000620147ce804d02a6446c0bf4013801201dc003805b040a00cc8db81e08013001c02d805d00363f641028b49007201b403d802502fd001e003820500123f6403b4009800e002400981e0801309ac0bf805d028a13c401c8197035e06a4108800904260f340354009807205fc02e801b001606f4040933700f6010c017400780ba0014229800901ea03e40ff801b08a6001c03d804505f200ac01680730842015c00e880d034a05fa00ec8350fca063c00e4009800e01ec17c8141000620244128008803b031410981bd0e8a0912004c01b008a0ef49538182800f0be40a0802b04d6081c07b8007000606fc40580090fe6017a002c05d0062001410280370039001e07b8833106a202c3fa93c3000e070200ec01d00f603dc108805b077a06540bf403782fe006c5a48039000a081400e807b01223f34065400580ba00c401e804700b60014108817f003a01ec019826f077a10ec03b814f243201241698207019609e401c803725be06f42a981ab002d012609b81571096213c40a908b0256428c9ab404780ba00c401e805b014e031410981bd002600da01ec033236e09c2018c01b009600f4019803100b601345a491b7032e0d7401c821304d228a201ec049040a017400e807b01ee006c5a480470096007400d811d007a06640de403d8096006c01e80312332014402d404d80363e34470804c80a30274006404d801a02740de404b809a012c102801d003600c402d8b4904fe059c065915302360be418a85bd032e28f2026c03100b60a0c138404b80ba007403d820501ee006c018805b1692011e031819713c100f601e8047009300c402d4047803a006c0fe84290176011c006809d037a0a8c04b919d06a20d3416e4047803602ec0fe842900a2072489690f723c231042ee83df068e0d3436180b906be048201ec01d003600c402d816702360d441a682e6806300c402e817f026e007403d8043007a011c10981e1090e09bc03b814f040a012484880ca80930ef410381d505a621444064047863602ca021c05d077a05fc15e8039032e099402181bd266e0fa4146867f0d0e3f3c076821300ae21243a3809b01960a1458f4043857a01741de80c5046603140cb803902fe01740a78063040a03dc01d81532106075a01dd0931046060a018c05d02fe04dc15e801d077a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29607 : (runProg 6 (evenMask 217) (s29607,get4 s29607 0) p29607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h30 h34 h38 h70 h72 h77 h94 h98 h103 h104 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s29607 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3388,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z989,(R (R (R Z4764 u8 8) u72 72) u120 120),Z989,Z989⟩,⟨Z1815,(R (R Z6536 u34 34) u98 98),Z1815,Z1815⟩,⟨Z2663,(R (R Z7376 u77 77) u104 104),Z2663,Z2663⟩⟩,⟨⟨(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),Z3696,(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102)⟩,⟨Z1134,(R (R (R Z4900 u8 8) u72 72) u120 120),Z1134,Z1134⟩,⟨Z2214,(R Z6798 u104 104),Z2214,Z2214⟩,⟨Z2863,(R Z7539 u104 104),Z2863,Z2863⟩⟩,⟨⟨Z592,(R (R Z4008 u8 8) u72 72),Z592,Z592⟩,⟨(R Z1355 u94 94),(R Z5189 u120 120),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2365,Z7082,Z2365,Z2365⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7733 u34 34) u98 98) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z796,Z4488,Z796,Z796⟩,⟨(R u30 Z1514 30),(R Z5748 u120 120),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R Z2483 u104 104),(R (R Z7252 u34 34) u98 98),(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3251⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3469,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1025,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1025,Z1025⟩,⟨Z1864,(R (R Z6560 u34 34) u98 98),Z1864,Z1864⟩,⟨(R Z2695 u120 120),(R (R Z7424 u34 34) u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3762,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1183,Z5026,Z1183,Z1183⟩,⟨Z2234,Z6826,Z2234,Z2234⟩,⟨Z2879,(R (R Z7590 u34 34) u98 98),Z2879,Z2879⟩⟩,⟨⟨Z615,Z4096,Z615,Z615⟩,⟨(R u91 Z1385 91),Z5270,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z7128 u34 34) u98 98),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3098,(R (R Z7749 u34 34) u98 98),Z3098,Z3098⟩⟩,⟨⟨(R Z827 u72 72),(R Z4576 u120 120),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1571 27),(R Z5853 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2563,Z7275,Z2563,Z2563⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3521,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1044,(R (R Z4832 u8 8) u72 72),Z1044,Z1044⟩,⟨(R (R Z2036 u8 8) u39 39),Z6702,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨Z2766,(R Z7462 u104 104),Z2766,Z2766⟩⟩,⟨⟨Z492,Z3825,Z492,Z492⟩,⟨Z1208,Z5089,Z1208,Z1208⟩,⟨Z2258,(R Z6857 u104 104),Z2258,Z2258⟩,⟨(R u121 Z2938 121),(R Z7609 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u30 Z683 30),Z4296,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u27 Z1404 27),(R Z5378 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2435,Z7166,Z2435,Z2435⟩,⟨(R u121 Z3149 121),(R (R Z7765 u34 34) u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z905,Z4676,Z905,Z905⟩,⟨(R u30 Z1622 30),(R (R Z6196 u34 34) u98 98),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2600,(R Z7318 u77 77),Z2600,Z2600⟩,Z3296⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3603,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u30 Z1097 30),(R (R Z4858 u8 8) u72 72),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2156,(R (R (R Z6769 u34 34) u77 77) u98 98),Z2156,Z2156⟩,⟨(R (R Z2827 u39 39) u53 53),Z7505,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨(R u91 Z541 91),Z3875,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5134 u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2274,(R Z7045 u104 104),Z2274,Z2274⟩,⟨(R u57 Z2955 57),(R (R Z7651 u34 34) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z758,(R Z4408 u120 120),Z758,Z758⟩,⟨(R (R Z1496 u77 77) u94 94),Z5535,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2453,Z7218,Z2453,Z2453⟩,⟨(R Z3206 u94 94),(R Z7801 u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z932,(R (R Z4739 u8 8) u72 72),Z932,Z932⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6320 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2645,(R (R (R Z7358 u34 34) u77 77) u98 98),Z2645,Z2645⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3415,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1002,(R (R Z4768 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1824,(R (R (R Z6540 u34 34) u98 98) u104 104),Z1824,Z1824⟩,⟨Z2667,(R Z7390 u77 77),Z2667,Z2667⟩⟩,⟨⟨Z300,Z3722,Z300,Z300⟩,⟨Z1148,Z4942,Z1148,Z1148⟩,⟨Z2221,Z6804,Z2221,Z2221⟩,⟨Z2867,(R Z7544 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z600,(R (R Z4024 u8 8) u72 72),Z600,Z600⟩,⟨(R u27 Z1363 27),Z5198,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2374,(R Z7087 u104 104),Z2374,Z2374⟩,⟨Z3069,(R (R Z7737 u34 34) u98 98),Z3069,Z3069⟩⟩,⟨⟨(R Z802 u8 8),Z4512,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u30 Z1519 30),Z5765,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u121 Z2516 121),(R (R Z7256 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3262⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3473,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1031,(R (R Z4801 u8 8) u72 72),Z1031,Z1031⟩,⟨(R Z1868 u98 98),Z6578,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u101 Z2729 101),Z7432,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z462,Z3780,Z462,Z462⟩,⟨Z1189,Z5061,Z1189,Z1189⟩,⟨Z2239,(R (R Z6841 u34 34) u98 98),Z2239,Z2239⟩,⟨(R u57 Z2915 57),(R (R Z7594 u34 34) u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4152,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1390 91),(R Z5309 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2412,(R (R Z7132 u34 34) u98 98),Z2412,Z2412⟩,⟨Z3102,(R (R Z7753 u34 34) u98 98),Z3102,Z3102⟩⟩,⟨⟨(R u1 Z836 1),Z4596,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1585 91),(R Z5871 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2571,Z7287,Z2571,Z2571⟩,Z3278⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3545,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1066 u5 5) u53 53),(R (R Z4840 u8 8) u72 72),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u121 Z2100 121),Z6736,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2788,(R Z7467 u104 104),Z2788,Z2788⟩⟩,⟨⟨Z499,Z3835,Z499,Z499⟩,⟨Z1219,Z5103,Z1219,Z1219⟩,⟨Z2262,(R Z6862 u104 104),Z2262,Z2262⟩,⟨(R u121 Z2942 121),Z7629,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u70 Z708 70),Z4312,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u91 Z1424 91),(R Z5404 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2440,(R (R Z7180 u77 77) u104 104),Z2440,Z2440⟩,⟨(R u30 Z3173 30),(R Z7769 u104 104),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z909,(R Z4696 u120 120),Z909,Z909⟩,⟨Z1640,Z6226,Z1640,Z1640⟩,⟨Z2619,(R Z7329 u77 77),Z2619,Z2619⟩,Z3303⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3620,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u30 Z1104 30),(R (R Z4869 u8 8) u72 72),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R Z2167 u98 98),(R Z6776 u77 77),(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨Z2843,Z7510,Z2843,Z2843⟩⟩,⟨⟨(R u91 Z550 91),Z3883,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5152,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2310 101),(R (R (R Z7058 u34 34) u77 77) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2976 121),(R Z7660 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z770,Z4424,Z770,Z770⟩,⟨(R u30 Z1502 30),Z5609,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2460,Z7226,Z2460,Z2460⟩,⟨(R Z3210 u94 94),(R Z7808 u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z936,(R (R (R Z4747 u8 8) u72 72) u120 120),Z936,Z936⟩,⟨Z1773,(R Z6370 u104 104),Z1773,Z1773⟩,⟨Z2649,(R (R Z7362 u77 77) u104 104),Z2649,Z2649⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1011,(R (R Z4777 u8 8) u72 72),Z1011,Z1011⟩,⟨Z1828,(R (R Z6548 u34 34) u98 98),Z1828,Z1828⟩,⟨Z2681,(R (R Z7401 u34 34) u98 98),Z2681,Z2681⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3750,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1163,Z4995,Z1163,Z1163⟩,⟨Z2226,Z6814,Z2226,Z2226⟩,⟨Z2871,Z7558,Z2871,Z2871⟩⟩,⟨⟨Z606,(R (R Z4040 u8 8) u72 72),Z606,Z606⟩,⟨(R u27 Z1377 27),Z5211,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2380 u102 102),Z7098,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3076,(R (R (R Z7741 u34 34) u98 98) u104 104),Z3076,Z3076⟩⟩,⟨⟨Z807,Z4528,Z807,Z807⟩,⟨Z1553,Z5776,Z1553,Z1553⟩,⟨(R u121 Z2529 121),Z7264,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3266⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1035,(R (R Z4813 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u101 Z1899 101),(R Z6622 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2738 101),(R (R Z7447 u34 34) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z481,Z3787,Z481,Z481⟩,⟨Z1195,Z5076,Z1195,Z1195⟩,⟨Z2243,(R (R Z6845 u34 34) u98 98),Z2243,Z2243⟩,⟨(R u57 Z2929 57),Z7599,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R Z4240 u120 120),(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨Z1394,(R Z5348 u120 120),Z1394,Z1394⟩,⟨Z2420,(R (R Z7136 u34 34) u98 98),Z2420,Z2420⟩,⟨(R u57 Z3118 57),(R (R Z7757 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u65 Z868 65),Z4620,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u91 Z1592 91),(R (R Z5992 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2582,(R (R (R Z7297 u34 34) u77 77) u98 98),Z2582,Z2582⟩,Z3282⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3550,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1072,(R (R Z4846 u8 8) u72 72),Z1072,Z1072⟩,⟨Z2112,Z6745,Z2112,Z2112⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z7491 u34 34) u98 98),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z506,Z3860,Z506,Z506⟩,⟨(R Z1226 u8 8),(R Z5111 u120 120),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2266,Z6874,Z2266,Z2266⟩,⟨(R u57 Z2947 57),(R (R Z7643 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z720 u77 77) u94 94),Z4360,(R (R Z720 u77 77) u94 94),(R (R Z720 u77 77) u94 94)⟩,⟨(R u91 Z1428 91),(R Z5414 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2444,(R (R Z7192 u34 34) u98 98),Z2444,Z2444⟩,⟨Z3186,Z7782,Z3186,Z3186⟩⟩,⟨⟨Z921,(R Z4716 u120 120),Z921,Z921⟩,⟨Z1650,(R (R Z6262 u77 77) u104 104),Z1650,Z1650⟩,⟨Z2627,(R Z7337 u77 77),Z2627,Z2627⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3647,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u30 Z1113 30),(R (R (R Z4879 u8 8) u72 72) u120 120),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2175,Z6784,Z2175,Z2175⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7525 u34 34) u98 98),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z3976 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5162,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2329,Z7069,Z2329,Z2329⟩,⟨(R u121 Z2980 121),(R Z7664 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z774 u77 77),Z4444,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u30 Z1506 30),(R Z5659 u120 120),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2465,Z7231,Z2465,Z2465⟩,⟨Z3234,Z7818,Z3234,Z3234⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4755 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z6418 u104 104),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2654,(R Z7367 u77 77),Z2654,Z2654⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3446,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,(R (R Z4787 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1838,(R (R Z6556 u34 34) u98 98),Z1838,Z1838⟩,⟨Z2688,Z7411,Z2688,Z2688⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3756,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1178,(R Z5017 u120 120),Z1178,Z1178⟩,⟨Z2230,(R Z6821 u104 104),Z2230,Z2230⟩,⟨Z2875,(R Z7570 u104 104),Z2875,Z2875⟩⟩,⟨⟨Z611,Z4068,Z611,Z611⟩,⟨(R u91 Z1381 91),Z5248,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2389,Z7109,Z2389,Z2389⟩,⟨Z3093,(R (R (R Z7745 u34 34) u98 98) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z819,Z4544,Z819,Z819⟩,⟨(R u27 Z1560 27),Z5793,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2548,(R Z7268 u104 104),Z2548,Z2548⟩,Z3270⟩⟩,⟨⟨⟨Z88,Z3510,Z88,Z88⟩,⟨Z1039,(R (R (R Z4822 u8 8) u72 72) u120 120),Z1039,Z1039⟩,⟨(R u38 (R u37 Z1908 37) 38),Z6666,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R u101 Z2746 101),(R (R Z7451 u34 34) u98 98),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z486,Z3821,Z486,Z486⟩,⟨Z1199,Z5081,Z1199,Z1199⟩,⟨Z2252,Z6849,Z2252,Z2252⟩,⟨(R u121 Z2933 121),(R Z7605 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z675,Z4272,Z675,Z675⟩,⟨(R u27 Z1399 27),Z5374,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2430 u103 103),(R Z7148 u104 104),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u121 Z3138 121),(R (R Z7761 u34 34) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z894,(R Z4660 u120 120),Z894,Z894⟩,⟨Z1606,Z6022,Z1606,Z1606⟩,⟨(R Z2591 u98 98),(R (R (R Z7310 u34 34) u77 77) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3290⟩⟩,⟨⟨⟨Z141,Z3574,Z141,Z141⟩,⟨(R Z1093 u69 69),(R (R Z4852 u8 8) u72 72),(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨Z2144,Z6760,Z2144,Z2144⟩,⟨Z2811,Z7500,Z2811,Z2811⟩⟩,⟨⟨Z510,Z3864,Z510,Z510⟩,⟨Z1232,Z5127,Z1232,Z1232⟩,⟨Z2270,Z6882,Z2270,Z2270⟩,⟨(R u57 Z2951 57),(R (R Z7647 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z733,Z4380,Z733,Z733⟩,⟨(R u30 Z1455 30),Z5443,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2448,(R (R Z7205 u34 34) u98 98),Z2448,Z2448⟩,⟨Z3196,(R Z7797 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z927,Z4732,Z927,Z927⟩,⟨(R Z1654 u94 94),Z6294,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2639,(R (R (R (R Z7354 u34 34) u77 77) u98 98) u104 104),Z2639,Z2639⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3690,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u70 Z1127 70),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2201,Z6791,Z2201,Z2201⟩,⟨(R Z2858 u103 103),(R (R Z7529 u34 34) u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z578,(R (R Z3992 u8 8) u72 72),Z578,Z578⟩,⟨(R u30 Z1324 30),Z5177,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2348,Z7077,Z2348,Z2348⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7676,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z780,Z4472,Z780,Z780⟩,⟨(R u30 Z1510 30),Z5718,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2473,(R (R Z7248 u34 34) u98 98),Z2473,Z2473⟩,⟨Z3241,Z7833,Z3241,Z3241⟩⟩,⟨⟨(R u91 Z979 91),(R (R Z4760 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1811,(R (R Z6456 u34 34) u98 98),Z1811,Z1811⟩,⟨Z2659,(R (R Z7372 u77 77) u104 104),Z2659,Z2659⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3390,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z992,(R (R Z4765 u8 8) u72 72),Z992,Z992⟩,⟨(R Z1817 u103 103),(R (R (R Z6537 u34 34) u98 98) u104 104),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2664,(R Z7377 u77 77),Z2664,Z2664⟩⟩,⟨⟨(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),Z3708,(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102)⟩,⟨(R u70 Z1137 70),(R (R Z4901 u8 8) u72 72),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2217,Z6800,Z2217,Z2217⟩,⟨Z2864,(R Z7540 u104 104),Z2864,Z2864⟩⟩,⟨⟨Z593,(R (R Z4012 u8 8) u72 72),Z593,Z593⟩,⟨(R Z1356 u94 94),Z5190,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2367,Z7083,Z2367,Z2367⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7734 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4496,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u30 Z1515 30),(R Z5749 u120 120),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R Z2485 u104 104),(R (R Z7253 u34 34) u98 98),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3258⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3470,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1027,(R (R Z4797 u8 8) u72 72),Z1027,Z1027⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R Z6561 u34 34) u98 98),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R Z2696 u120 120),(R Z7426 u104 104),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3763,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1184,Z5029,Z1184,Z1184⟩,⟨Z2235,Z6827,Z2235,Z2235⟩,⟨Z2880,(R (R Z7591 u34 34) u98 98),Z2880,Z2880⟩⟩,⟨⟨Z616,(R Z4108 u120 120),Z616,Z616⟩,⟨(R u91 Z1387 91),Z5271,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R (R Z7129 u34 34) u98 98) u104 104),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3099,(R (R Z7750 u34 34) u98 98),Z3099,Z3099⟩⟩,⟨⟨(R Z828 u72 72),Z4584,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1572 27),(R Z5857 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2564 u34 34),Z7284,(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3275⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3522,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1053,(R (R (R Z4834 u8 8) u72 72) u120 120),Z1053,Z1053⟩,⟨(R u57 Z2067 57),Z6704,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u38 Z2767 38),(R Z7463 u104 104),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z496,Z3828,Z496,Z496⟩,⟨Z1210,Z5090,Z1210,Z1210⟩,⟨Z2259,(R Z6858 u104 104),Z2259,Z2259⟩,⟨(R u121 Z2939 121),(R Z7610 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z684,(R Z4300 u120 120),Z684,Z684⟩,⟨(R u91 Z1421 91),Z5379,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2436,Z7167,Z2436,Z2436⟩,⟨(R u121 Z3150 121),(R (R Z7766 u34 34) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z906,(R Z4680 u120 120),Z906,Z906⟩,⟨Z1624,Z6198,Z1624,Z1624⟩,⟨Z2606,(R (R (R Z7322 u34 34) u77 77) u98 98),Z2606,Z2606⟩,Z3297⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3613,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1099,(R (R Z4862 u8 8) u72 72),Z1099,Z1099⟩,⟨Z2162,(R Z6770 u77 77),Z2162,Z2162⟩,⟨(R (R Z2829 u39 39) u53 53),Z7506,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨(R u91 Z544 91),Z3879,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5135,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2275,Z7050,Z2275,Z2275⟩,⟨(R u121 Z2973 121),Z7654,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z759,Z4412,Z759,Z759⟩,⟨(R (R Z1498 u77 77) u94 94),(R Z5538 u120 120),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨Z2455,(R Z7219 u104 104),Z2455,Z2455⟩,⟨(R Z3207 u94 94),(R Z7803 u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z933,(R (R Z4741 u8 8) u72 72),Z933,Z933⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6324,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2646,(R (R (R Z7359 u34 34) u77 77) u98 98),Z2646,Z2646⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3417,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1003,(R (R Z4769 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1825,(R (R Z6542 u34 34) u98 98),Z1825,Z1825⟩,⟨Z2675,(R Z7392 u77 77),Z2675,Z2675⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3724,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1151,Z4953,Z1151,Z1151⟩,⟨Z2222,(R (R Z6808 u34 34) u98 98),Z2222,Z2222⟩,⟨Z2868,(R Z7545 u104 104),Z2868,Z2868⟩⟩,⟨⟨Z602,(R (R Z4028 u8 8) u72 72),Z602,Z602⟩,⟨(R u27 Z1364 27),(R Z5204 u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2376 u102 102),Z7088,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3073,(R (R Z7738 u34 34) u98 98),Z3073,Z3073⟩⟩,⟨⟨(R Z803 u8 8),Z4516,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u30 Z1521 30),Z5771,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u121 Z2519 121),(R Z7257 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3475,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1032,(R (R Z4802 u8 8) u72 72),Z1032,Z1032⟩,⟨(R Z1869 u104 104),Z6590,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u101 Z2732 101),(R (R Z7444 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z475,Z3783,Z475,Z475⟩,⟨Z1190,Z5064,Z1190,Z1190⟩,⟨Z2240,(R (R Z6842 u34 34) u98 98),Z2240,Z2240⟩,⟨(R u57 Z2916 57),(R (R Z7595 u34 34) u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R Z4176 u120 120),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1391 91),Z5314,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2414,(R (R Z7133 u34 34) u98 98),Z2414,Z2414⟩,⟨Z3105,(R (R Z7754 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z859 65),Z4604,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1586 91),Z5970,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2574,Z7290,Z2574,Z2574⟩,Z3279⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3546,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1067 u5 5) u53 53),(R (R Z4842 u8 8) u72 72),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u121 Z2102 121),(R (R Z6738 u34 34) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2797,Z7469,Z2797,Z2797⟩⟩,⟨⟨Z500,Z3854,Z500,Z500⟩,⟨(R Z1222 u8 8),Z5104,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2263,Z6865,Z2263,Z2263⟩,⟨(R u121 Z2943 121),Z7630,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z710,Z4328,Z710,Z710⟩,⟨(R u91 Z1425 91),Z5405,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2441,(R Z7184 u77 77),Z2441,Z2441⟩,⟨(R u30 Z3174 30),(R Z7770 u104 104),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z910,Z4700,Z910,Z910⟩,⟨Z1641,(R Z6240 u77 77),Z1641,Z1641⟩,⟨Z2621,(R (R (R Z7333 u34 34) u77 77) u98 98),Z2621,Z2621⟩,Z3306⟩⟩,⟨⟨⟨Z176,Z3642,Z176,Z176⟩,⟨(R u30 Z1106 30),(R (R (R Z4872 u8 8) u72 72) u120 120),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R Z2168 u98 98),(R Z6777 u77 77),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2845,(R (R Z7522 u34 34) u98 98),Z2845,Z2845⟩⟩,⟨⟨(R u91 Z554 91),Z3885,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5153 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2313 101),(R Z7059 u77 77),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2977 121),(R Z7661 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z771 u77 77),Z4428,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u30 Z1503 30),(R Z5634 u120 120),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2461,(R (R Z7228 u34 34) u98 98),Z2461,Z2461⟩,⟨Z3211,(R Z7809 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4751 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1774,(R (R Z6410 u34 34) u98 98),Z1774,Z1774⟩,⟨Z2651,(R Z7364 u77 77),Z2651,Z2651⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3441,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1012,(R (R (R Z4780 u8 8) u72 72) u120 120),Z1012,Z1012⟩,⟨Z1835,(R (R Z6550 u34 34) u98 98),Z1835,Z1835⟩,⟨Z2682,(R Z7403 u104 104),Z2682,Z2682⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3752,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1164,Z5013,Z1164,Z1164⟩,⟨Z2227,Z6815,Z2227,Z2227⟩,⟨Z2872,Z7566,Z2872,Z2872⟩⟩,⟨⟨Z608,(R (R Z4044 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1378 91),Z5236,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2381 u102 102),(R Z7099 u104 104),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3077,(R (R (R Z7742 u34 34) u98 98) u104 104),Z3077,Z3077⟩⟩,⟨⟨Z809,Z4532,Z809,Z809⟩,⟨(R u27 Z1554 27),Z5780,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2532 121),(R Z7265 u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3267⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3493,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1036,(R (R Z4814 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u101 Z1901 101),Z6660,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2740 101),(R (R Z7448 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z482,Z3792,Z482,Z482⟩,⟨Z1196,Z5077,Z1196,Z1196⟩,⟨Z2248,(R (R Z6846 u34 34) u98 98),Z2248,Z2248⟩,⟨(R u121 Z2930 121),Z7600,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z671,Z4260,Z671,Z671⟩,⟨(R u27 Z1395 27),Z5353,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2421,Z7141,Z2421,Z2421⟩,⟨(R u121 Z3132 121),(R (R Z7758 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u65 Z875 65),Z4624,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u91 Z1596 91),Z5994,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2585,(R (R Z7299 u77 77) u104 104),Z2585,Z2585⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3551,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1089 u69 69),(R (R Z4847 u8 8) u72 72),(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨Z2117,Z6750,Z2117,Z2117⟩,⟨(R Z2804 u102 102),Z7492,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z507,Z3861,Z507,Z507⟩,⟨(R Z1227 u8 8),Z5115,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2267,Z6875,Z2267,Z2267⟩,⟨(R u57 Z2948 57),(R (R (R Z7644 u34 34) u98 98) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z724,Z4368,Z724,Z724⟩,⟨(R u91 Z1429 91),Z5431,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2445,(R Z7194 u104 104),Z2445,Z2445⟩,⟨Z3187,Z7783,Z3187,Z3187⟩⟩,⟨⟨Z922,(R Z4720 u120 120),Z922,Z922⟩,⟨Z1651,(R (R Z6264 u77 77) u104 104),Z1651,Z1651⟩,⟨Z2630,(R Z7339 u77 77),Z2630,Z2630⟩,Z3313⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3649,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1122,(R (R Z4884 u8 8) u72 72),Z1122,Z1122⟩,⟨Z2193,(R Z6785 u104 104),Z2193,Z2193⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7526 u34 34) u98 98),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z560,(R (R Z3980 u8 8) u72 72),Z560,Z560⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5164,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2341,Z7070,Z2341,Z2341⟩,⟨(R u121 Z2981 121),(R Z7665 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z775,(R Z4456 u120 120),Z775,Z775⟩,⟨(R u30 Z1507 30),Z5666,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2467,Z7232,Z2467,Z2467⟩,⟨Z3236,Z7822,Z3236,Z3236⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4756 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6420 u104 104),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2656,(R Z7369 u77 77),Z2656,Z2656⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3447,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1019,(R (R Z4788 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1852,(R (R Z6557 u34 34) u98 98),Z1852,Z1852⟩,⟨Z2689,(R (R Z7413 u34 34) u98 98),Z2689,Z2689⟩⟩,⟨⟨Z406,Z3757,Z406,Z406⟩,⟨Z1180,Z5018,Z1180,Z1180⟩,⟨Z2231,Z6823,Z2231,Z2231⟩,⟨Z2876,Z7574,Z2876,Z2876⟩⟩,⟨⟨Z612,Z4080,Z612,Z612⟩,⟨(R u91 Z1382 91),Z5261,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2392,(R Z7110 u104 104),Z2392,Z2392⟩,⟨Z3094,(R (R (R Z7746 u34 34) u98 98) u104 104),Z3094,Z3094⟩⟩,⟨⟨Z822,Z4548,Z822,Z822⟩,⟨(R u27 Z1565 27),Z5799,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2554,(R Z7269 u104 104),Z2554,Z2554⟩,Z3271⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3512,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1040,(R (R Z4824 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u38 (R u37 Z1913 37) 38),Z6684,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2748,(R (R Z7452 u34 34) u98 98),Z2748,Z2748⟩⟩,⟨⟨Z488,Z3822,Z488,Z488⟩,⟨Z1200,Z5083,Z1200,Z1200⟩,⟨Z2253,Z6851,Z2253,Z2253⟩,⟨(R u121 Z2934 121),(R Z7606 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u30 Z677 30),Z4280,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u27 Z1401 27),Z5375,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2432 u103 103),(R Z7149 u104 104),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u121 Z3142 121),(R (R Z7762 u34 34) u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z896,Z4664,Z896,Z896⟩,⟨Z1615,(R (R Z6130 u34 34) u98 98),Z1615,Z1615⟩,⟨(R Z2592 u98 98),(R Z7311 u77 77),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3291⟩⟩,⟨⟨⟨Z149,Z3579,Z149,Z149⟩,⟨(R Z1094 u69 69),(R (R Z4853 u8 8) u72 72),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z2147,Z6761,Z2147,Z2147⟩,⟨Z2813,(R (R Z7502 u34 34) u98 98),Z2813,Z2813⟩⟩,⟨⟨Z511,Z3866,Z511,Z511⟩,⟨Z1238,Z5129,Z1238,Z1238⟩,⟨Z2271,Z7038,Z2271,Z2271⟩,⟨(R u57 Z2952 57),(R (R Z7648 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z739,Z4388,Z739,Z739⟩,⟨(R u30 Z1456 30),Z5467,(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨Z2449,(R Z7207 u104 104),Z2449,Z2449⟩,⟨Z3198,(R Z7798 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z928,(R (R Z4736 u8 8) u72 72),Z928,Z928⟩,⟨(R Z1655 u94 94),(R (R Z6310 u34 34) u98 98),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2641,(R (R (R Z7355 u34 34) u77 77) u98 98),Z2641,Z2641⟩,Z3317⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3691,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1128,(R (R (R Z4894 u8 8) u72 72) u120 120),Z1128,Z1128⟩,⟨Z2203,Z6793,Z2203,Z2203⟩,⟨Z2860,(R (R Z7530 u34 34) u98 98),Z2860,Z2860⟩⟩,⟨⟨Z580,(R (R Z3996 u8 8) u72 72),Z580,Z580⟩,⟨Z1331,(R Z5183 u120 120),Z1331,Z1331⟩,⟨(R Z2352 u45 45),Z7078,(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7678,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z783,Z4476,Z783,Z783⟩,⟨(R u30 Z1511 30),(R Z5734 u120 120),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2474,(R (R (R Z7249 u34 34) u98 98) u104 104),Z2474,Z2474⟩,⟨Z3245,Z7839,Z3245,Z3245⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4761 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1812 u103 103),(R Z6464 u104 104),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2660,(R (R Z7373 u77 77) u104 104),Z2660,Z2660⟩,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3412,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z995,(R (R Z4766 u8 8) u72 72),Z995,Z995⟩,⟨Z1818,(R (R (R Z6538 u34 34) u98 98) u104 104),Z1818,Z1818⟩,⟨Z2665,(R Z7384 u77 77),Z2665,Z2665⟩⟩,⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),Z3716,(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102)⟩,⟨(R u70 Z1140 70),(R (R Z4902 u8 8) u72 72),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2219,Z6801,Z2219,Z2219⟩,⟨Z2865,(R Z7541 u104 104),Z2865,Z2865⟩⟩,⟨⟨Z596,(R (R Z4016 u8 8) u72 72),Z596,Z596⟩,⟨Z1357,Z5191,Z1357,Z1357⟩,⟨Z2368,(R (R Z7085 u34 34) u98 98),Z2368,Z2368⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7735 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z799 u8 8),(R Z4500 u120 120),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u30 Z1517 30),Z5750,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R Z2486 u104 104),(R (R Z7254 u34 34) u98 98),(R Z2486 u104 104),(R Z2486 u104 104)⟩,Z3259⟩⟩,⟨⟨⟨Z35,Z3471,Z35,Z35⟩,⟨Z1028,(R (R Z4799 u8 8) u72 72),Z1028,Z1028⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z6564 u34 34) u98 98),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R Z2698 u120 120),Z7429,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R Z455 u77 77),Z3775,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1187,Z5033,Z1187,Z1187⟩,⟨Z2236,(R (R Z6839 u34 34) u98 98),Z2236,Z2236⟩,⟨Z2881,(R (R Z7592 u34 34) u98 98),Z2881,Z2881⟩⟩,⟨⟨Z617,Z4112,Z617,Z617⟩,⟨(R u91 Z1388 91),(R Z5273 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2409,(R (R Z7130 u34 34) u98 98),Z2409,Z2409⟩,⟨Z3100,(R (R Z7751 u34 34) u98 98),Z3100,Z3100⟩⟩,⟨⟨(R Z829 u72 72),Z4588,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1580 91),(R Z5869 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2567 u34 34),Z7285,(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3276⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1063 u5 5),(R (R Z4838 u8 8) u72 72),(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u121 Z2093 121),(R Z6732 u77 77),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2768,(R Z7464 u104 104),Z2768,Z2768⟩⟩,⟨⟨Z497,Z3829,Z497,Z497⟩,⟨Z1214,Z5091,Z1214,Z1214⟩,⟨Z2260,(R Z6859 u104 104),Z2260,Z2260⟩,⟨(R u121 Z2940 121),Z7619,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u30 Z687 30),Z4304,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1422 91),Z5381,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2438,(R Z7174 u77 77),Z2438,Z2438⟩,⟨Z3155,(R (R Z7767 u34 34) u98 98),Z3155,Z3155⟩⟩,⟨⟨Z907,Z4684,Z907,Z907⟩,⟨Z1626,(R Z6202 u104 104),Z1626,Z1626⟩,⟨Z2613,(R Z7323 u77 77),Z2613,Z2613⟩,Z3300⟩⟩,⟨⟨⟨Z165,Z3616,Z165,Z165⟩,⟨(R u30 Z1100 30),(R (R (R Z4864 u8 8) u72 72) u120 120),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R Z2164 u98 98),(R (R Z6771 u77 77) u104 104),(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R (R Z2830 u39 39) u53 53),Z7507,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨(R u91 Z546 91),Z3880,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5137,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u101 Z2304 101),(R Z7054 u77 77),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2974 121),Z7655,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z760,Z4416,Z760,Z760⟩,⟨(R Z1499 u77 77),Z5587,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2456,Z7223,Z2456,Z2456⟩,⟨(R Z3208 u94 94),(R Z7806 u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z934,(R (R Z4744 u8 8) u72 72),Z934,Z934⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6362 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2647,(R (R (R Z7360 u34 34) u77 77) u98 98),Z2647,Z2647⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3418,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1005,(R (R Z4770 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1826,(R (R Z6544 u34 34) u98 98),Z1826,Z1826⟩,⟨Z2676,(R Z7394 u77 77),Z2676,Z2676⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3727,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1152,(R Z4962 u120 120),Z1152,Z1152⟩,⟨Z2223,Z6809,Z2223,Z2223⟩,⟨Z2869,Z7546,Z2869,Z2869⟩⟩,⟨⟨Z604,(R (R Z4032 u8 8) u72 72),Z604,Z604⟩,⟨(R u27 Z1371 27),Z5209,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2377 u102 102),Z7093,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3074,(R (R Z7739 u34 34) u98 98),Z3074,Z3074⟩⟩,⟨⟨Z804,Z4520,Z804,Z804⟩,⟨(R u30 Z1524 30),Z5774,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u121 Z2523 121),Z7260,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3264⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3488,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1033,(R (R Z4803 u8 8) u72 72),Z1033,Z1033⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z6610 u104 104),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u101 Z2734 101),(R (R (R Z7445 u34 34) u98 98) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z478,Z3784,Z478,Z478⟩,⟨Z1193,(R Z5069 u120 120),Z1193,Z1193⟩,⟨Z2241,(R (R Z6843 u34 34) u98 98),Z2241,Z2241⟩,⟨(R u57 Z2923 57),(R (R Z7596 u34 34) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4212,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1392 91),Z5317,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2415,(R (R Z7134 u34 34) u98 98),Z2415,Z2415⟩,⟨(R u57 Z3106 57),(R (R Z7755 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u65 Z862 65),(R Z4608 u120 120),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u91 Z1590 91),Z5974,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2578,Z7291,Z2578,Z2578⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3547,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1068 u5 5) u53 53),(R (R Z4844 u8 8) u72 72),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R u121 Z2106 121),Z6739,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7474,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z501,Z3858,Z501,Z501⟩,⟨(R Z1224 u8 8),Z5106,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2264,Z6870,Z2264,Z2264⟩,⟨(R u121 Z2945 121),Z7631,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u70 Z712 70),Z4332,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u91 Z1426 91),(R Z5412 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2442,(R Z7185 u77 77),Z2442,Z2442⟩,⟨(R u30 Z3178 30),(R Z7771 u104 104),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z914,Z4704,Z914,Z914⟩,⟨Z1642,(R (R (R Z6254 u34 34) u77 77) u98 98),Z1642,Z1642⟩,⟨Z2623,(R Z7334 u77 77),Z2623,Z2623⟩,Z3309⟩⟩,⟨⟨⟨Z183,Z3644,Z183,Z183⟩,⟨Z1108,(R (R Z4874 u8 8) u72 72),Z1108,Z1108⟩,⟨(R Z2169 u98 98),Z6779,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨Z2847,(R (R (R Z7523 u34 34) u98 98) u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u91 Z555 91),Z3890,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5158,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2316 101),(R (R Z7060 u77 77) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2978 121),(R Z7662 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z772 u77 77),Z4432,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u30 Z1504 30),(R Z5639 u120 120),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2462,Z7229,Z2462,Z2462⟩,⟨Z3219,(R Z7810 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4752 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1775,(R (R Z6412 u34 34) u98 98),Z1775,Z1775⟩,⟨Z2652,(R Z7365 u77 77),Z2652,Z2652⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3443,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1014,(R (R Z4782 u8 8) u72 72),Z1014,Z1014⟩,⟨Z1836,(R (R Z6552 u34 34) u98 98),Z1836,Z1836⟩,⟨Z2683,Z7404,Z2683,Z2683⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3754,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1175,Z5014,Z1175,Z1175⟩,⟨Z2228,Z6816,Z2228,Z2228⟩,⟨Z2873,(R (R Z7568 u34 34) u98 98),Z2873,Z2873⟩⟩,⟨⟨Z609,(R (R Z4048 u8 8) u72 72),Z609,Z609⟩,⟨(R u91 Z1379 91),Z5241,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2382,Z7104,Z2382,Z2382⟩,⟨Z3089,(R (R (R Z7743 u34 34) u98 98) u104 104),Z3089,Z3089⟩⟩,⟨⟨Z815,Z4536,Z815,Z815⟩,⟨(R u27 Z1558 27),(R Z5783 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2537,(R Z7266 u104 104),Z2537,Z2537⟩,Z3268⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3495,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1037,(R (R Z4815 u8 8) u72 72),Z1037,Z1037⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z6662,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u101 Z2742 101),(R (R Z7449 u34 34) u98 98),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z484,Z3818,Z484,Z484⟩,⟨Z1197,Z5078,Z1197,Z1197⟩,⟨Z2250,(R (R Z6847 u34 34) u98 98),Z2250,Z2250⟩,⟨(R u121 Z2931 121),Z7601,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z672,Z4264,Z672,Z672⟩,⟨(R u27 Z1397 27),(R Z5359 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2424,(R Z7145 u104 104),Z2424,Z2424⟩,⟨(R u121 Z3136 121),(R (R Z7759 u34 34) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z878,(R Z4636 u120 120),Z878,Z878⟩,⟨(R u91 Z1597 91),(R Z5998 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2588 u98 98),(R Z7307 u77 77),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3570,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1091 u69 69),(R (R Z4848 u8 8) u72 72),(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨Z2130,(R (R Z6754 u34 34) u98 98),Z2130,Z2130⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z7493 u104 104),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z508,Z3862,Z508,Z508⟩,⟨Z1228,Z5116,Z1228,Z1228⟩,⟨Z2268,Z6877,Z2268,Z2268⟩,⟨(R u57 Z2949 57),(R (R Z7645 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z726,Z4372,Z726,Z726⟩,⟨(R u91 Z1430 91),Z5432,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2446,Z7197,Z2446,Z2446⟩,⟨Z3192,Z7787,Z3192,Z3192⟩⟩,⟨⟨Z923,Z4724,Z923,Z923⟩,⟨Z1652,(R Z6286 u77 77),Z1652,Z1652⟩,⟨Z2632,(R Z7340 u77 77),Z2632,Z2632⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3651,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u70 Z1124 70),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2197,Z6789,Z2197,Z2197⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z7527 u34 34) u98 98),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z565,(R (R Z3984 u8 8) u72 72),Z565,Z565⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5174 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2342,(R (R Z7072 u34 34) u98 98),Z2342,Z2342⟩,⟨(R u121 Z2982 121),Z7667,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z776 u77 77),Z4460,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u30 Z1508 30),(R Z5704 u120 120),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2468,Z7234,Z2468,Z2468⟩,⟨Z3239,Z7826,Z3239,Z3239⟩⟩,⟨⟨(R u91 Z973 91),(R (R Z4758 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1799,Z6442,Z1799,Z1799⟩,⟨Z2657,(R (R Z7370 u77 77) u104 104),Z2657,Z2657⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3449,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1021,(R (R Z4789 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1853,(R (R Z6558 u34 34) u98 98),Z1853,Z1853⟩,⟨Z2693,(R Z7415 u104 104),Z2693,Z2693⟩⟩,⟨⟨(R u1 Z408 1),Z3758,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1181,Z5021,Z1181,Z1181⟩,⟨Z2232,Z6824,Z2232,Z2232⟩,⟨Z2877,(R (R Z7588 u34 34) u98 98),Z2877,Z2877⟩⟩,⟨⟨Z613,Z4088,Z613,Z613⟩,⟨(R u91 Z1383 91),(R Z5264 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2401,Z7114,Z2401,Z2401⟩,⟨Z3095,(R (R (R Z7747 u34 34) u98 98) u104 104),Z3095,Z3095⟩⟩,⟨⟨(R Z825 u72 72),Z4552,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1566 27),Z5820,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2559,(R Z7270 u104 104),Z2559,Z2559⟩,Z3272⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3517,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1041,(R (R Z4826 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u38 Z2025 38),Z6694,(R u38 Z2025 38),(R u38 Z2025 38)⟩,⟨Z2753,(R Z7453 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z489,Z3823,Z489,Z489⟩,⟨Z1201,(R Z5084 u120 120),Z1201,Z1201⟩,⟨Z2255,Z6852,Z2255,Z2255⟩,⟨(R u121 Z2935 121),(R Z7607 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z678,Z4288,Z678,Z678⟩,⟨(R u27 Z1402 27),Z5376,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2433 u103 103),(R Z7151 u104 104),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u121 Z3143 121),(R (R Z7763 u34 34) u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z898,Z4668,Z898,Z898⟩,⟨(R u30 Z1620 30),(R Z6172 u77 77),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2593 u98 98),(R (R Z7312 u77 77) u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3293⟩⟩,⟨⟨⟨Z161,Z3598,Z161,Z161⟩,⟨Z1095,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1095,Z1095⟩,⟨Z2150,(R Z6765 u77 77),Z2150,Z2150⟩,⟨Z2815,Z7503,Z2815,Z2815⟩⟩,⟨⟨(R u27 Z518 27),Z3868,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1248 u72 72),Z5131,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2272,(R (R Z7043 u34 34) u98 98),Z2272,Z2272⟩,⟨(R u57 Z2953 57),(R (R Z7649 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z749,Z4396,Z749,Z749⟩,⟨(R (R Z1494 u77 77) u94 94),Z5493,(R (R Z1494 u77 77) u94 94),(R (R Z1494 u77 77) u94 94)⟩,⟨Z2450,Z7212,Z2450,Z2450⟩,⟨Z3201,(R Z7799 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z930,(R (R Z4737 u8 8) u72 72),Z930,Z930⟩,⟨(R Z1656 u94 94),(R (R Z6312 u34 34) u98 98),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2642,(R (R (R Z7356 u34 34) u77 77) u98 98),Z2642,Z2642⟩,Z3319⟩⟩,⟨⟨⟨(R u70 Z290 70),Z3692,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R u70 Z1131 70),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2205,Z6794,Z2205,Z2205⟩,⟨Z2861,(R Z7531 u104 104),Z2861,Z2861⟩⟩,⟨⟨Z583,(R (R Z4000 u8 8) u72 72),Z583,Z583⟩,⟨Z1353,Z5184,Z1353,Z1353⟩,⟨Z2361,Z7080,Z2361,Z2361⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7679,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z784,Z4480,Z784,Z784⟩,⟨(R u30 Z1512 30),(R Z5739 u120 120),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2477,(R (R Z7250 u34 34) u98 98),Z2477,Z2477⟩,⟨Z3246,Z7843,Z3246,Z3246⟩⟩,⟨⟨(R u91 Z982 91),(R (R Z4762 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1813 u103 103),Z6488,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2661,(R (R Z7374 u77 77) u104 104),Z2661,Z2661⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3413,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1001,(R (R Z4767 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1823,(R (R (R Z6539 u34 34) u98 98) u104 104),Z1823,Z1823⟩,⟨Z2666,(R Z7388 u77 77),Z2666,Z2666⟩⟩,⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z3721,(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨(R Z1143 u94 94),(R (R Z4903 u8 8) u72 72),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2220,Z6803,Z2220,Z2220⟩,⟨Z2866,(R Z7543 u104 104),Z2866,Z2866⟩⟩,⟨⟨Z598,(R (R Z4020 u8 8) u72 72),Z598,Z598⟩,⟨(R Z1358 u94 94),Z5193,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2371,Z7086,Z2371,Z2371⟩,⟨Z3052,(R (R Z7736 u34 34) u98 98),Z3052,Z3052⟩⟩,⟨⟨(R Z801 u8 8),Z4504,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u30 Z1518 30),Z5761,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u57 Z2490 57),(R (R Z7255 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3472,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1030,(R (R Z4800 u8 8) u72 72),Z1030,Z1030⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z6570 u104 104),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R Z2699 u120 120),Z7431,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z459,Z3776,Z459,Z459⟩,⟨Z1188,Z5039,Z1188,Z1188⟩,⟨Z2237,(R (R (R Z6840 u34 34) u98 98) u104 104),Z2237,Z2237⟩,⟨Z2885,(R (R Z7593 u34 34) u98 98),Z2885,Z2885⟩⟩,⟨⟨Z621,Z4128,Z621,Z621⟩,⟨(R u91 Z1389 91),Z5274,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2411,(R (R Z7131 u34 34) u98 98),Z2411,Z2411⟩,⟨Z3101,(R (R Z7752 u34 34) u98 98),Z3101,Z3101⟩⟩,⟨⟨Z830,Z4592,Z830,Z830⟩,⟨(R u91 Z1584 91),(R Z5870 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2568,Z7286,Z2568,Z2568⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1065 u5 5) u53 53),(R (R Z4839 u8 8) u72 72),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u121 Z2096 121),Z6734,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2784,(R Z7466 u104 104),Z2784,Z2784⟩⟩,⟨⟨Z498,Z3830,Z498,Z498⟩,⟨Z1216,(R Z5098 u120 120),Z1216,Z1216⟩,⟨Z2261,(R Z6861 u104 104),Z2261,Z2261⟩,⟨(R u121 Z2941 121),Z7624,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u30 Z690 30),Z4308,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1423 91),(R Z5399 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2439,(R (R (R Z7178 u34 34) u77 77) u98 98),Z2439,Z2439⟩,⟨Z3158,(R (R Z7768 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z908,Z4692,Z908,Z908⟩,⟨Z1631,(R Z6204 u104 104),Z1631,Z1631⟩,⟨Z2616,(R (R Z7324 u77 77) u104 104),Z2616,Z2616⟩,Z3302⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3619,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1102,(R (R Z4866 u8 8) u72 72),Z1102,Z1102⟩,⟨(R Z2165 u98 98),(R Z6775 u77 77),(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R Z2831 u39 39),Z7509,(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R u91 Z548 91),Z3881,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5144 u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u101 Z2307 101),(R Z7055 u77 77),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2975 121),Z7656,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z768,Z4420,Z768,Z768⟩,⟨(R u30 Z1501 30),(R Z5604 u120 120),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2458,Z7224,Z2458,Z2458⟩,⟨(R Z3209 u94 94),(R Z7807 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z935,(R (R Z4745 u8 8) u72 72),Z935,Z935⟩,⟨Z1765,(R (R Z6364 u34 34) u98 98),Z1765,Z1765⟩,⟨Z2648,(R (R (R Z7361 u34 34) u77 77) u98 98),Z2648,Z2648⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1008,(R (R Z4773 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1827,(R (R Z6546 u34 34) u98 98),Z1827,Z1827⟩,⟨Z2677,Z7399,Z2677,Z2677⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3743,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1158,Z4992,Z1158,Z1158⟩,⟨Z2224,(R Z6810 u104 104),Z2224,Z2224⟩,⟨Z2870,Z7551,Z2870,Z2870⟩⟩,⟨⟨Z605,(R (R (R Z4036 u8 8) u72 72) u120 120),Z605,Z605⟩,⟨(R u27 Z1374 27),Z5210,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2379 u102 102),(R (R Z7097 u34 34) u98 98),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3075,(R (R Z7740 u34 34) u98 98),Z3075,Z3075⟩⟩,⟨⟨Z806,Z4524,Z806,Z806⟩,⟨(R u30 Z1526 30),(R Z5775 u120 120),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u121 Z2525 121),Z7261,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3265⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1034,(R (R (R Z4809 u8 8) u72 72) u120 120),Z1034,Z1034⟩,⟨(R u101 Z1898 101),(R Z6612 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2736 101),(R (R Z7446 u34 34) u98 98),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z480,Z3786,Z480,Z480⟩,⟨Z1194,Z5074,Z1194,Z1194⟩,⟨Z2242,(R (R Z6844 u34 34) u98 98),Z2242,Z2242⟩,⟨(R u57 Z2924 57),(R Z7597 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4228,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1393 91),Z5342,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2418,(R (R Z7135 u34 34) u98 98),Z2418,Z2418⟩,⟨(R u57 Z3112 57),(R (R Z7756 u34 34) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4612,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1591 91),(R (R Z5990 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2580,Z7292,Z2580,Z2580⟩,Z3281⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3548,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1070,(R (R (R Z4845 u8 8) u72 72) u120 120),Z1070,Z1070⟩,⟨(R u121 Z2109 121),(R Z6740 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7489,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z504,Z3859,Z504,Z504⟩,⟨(R Z1225 u8 8),Z5108,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2265,Z6871,Z2265,Z2265⟩,⟨Z2946,Z7632,Z2946,Z2946⟩⟩,⟨⟨(R u70 Z715 70),(R Z4356 u120 120),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u91 Z1427 91),(R Z5413 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2443,Z7190,Z2443,Z2443⟩,⟨Z3179,(R Z7773 u104 104),Z3179,Z3179⟩⟩,⟨⟨Z920,(R Z4712 u120 120),Z920,Z920⟩,⟨Z1649,(R Z6258 u77 77),Z1649,Z1649⟩,⟨Z2626,(R (R Z7335 u77 77) u104 104),Z2626,Z2626⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨Z187,Z3645,Z187,Z187⟩,⟨(R u30 Z1110 30),(R (R Z4876 u8 8) u72 72),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2170,(R (R Z6783 u34 34) u98 98),Z2170,Z2170⟩,⟨Z2850,(R (R Z7524 u34 34) u98 98),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z557 91),Z3891,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5161 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2325 u77 77),(R Z7065 u77 77),(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨(R u121 Z2979 121),(R Z7663 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z773 u77 77),Z4436,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u30 Z1505 30),Z5656,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2464,(R Z7230 u104 104),Z2464,Z2464⟩,⟨Z3233,(R Z7817 u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u27 Z954 27),(R (R Z4754 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6414,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2653,(R Z7366 u77 77),Z2653,Z2653⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3445,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1015,(R (R Z4786 u8 8) u72 72),Z1015,Z1015⟩,⟨Z1837,(R (R Z6554 u34 34) u98 98),Z1837,Z1837⟩,⟨Z2687,Z7406,Z2687,Z2687⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3755,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1177,Z5015,Z1177,Z1177⟩,⟨Z2229,(R (R Z6819 u34 34) u98 98),Z2229,Z2229⟩,⟨Z2874,Z7569,Z2874,Z2874⟩⟩,⟨⟨Z610,Z4060,Z610,Z610⟩,⟨(R u91 Z1380 91),Z5245,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2388,(R (R Z7108 u34 34) u98 98),Z2388,Z2388⟩,⟨Z3092,(R (R (R Z7744 u34 34) u98 98) u104 104),Z3092,Z3092⟩⟩,⟨⟨Z816,(R Z4540 u120 120),Z816,Z816⟩,⟨(R u27 Z1559 27),Z5789,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2541,(R Z7267 u104 104),Z2541,Z2541⟩,Z3269⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3509,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1038,(R (R Z4819 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u38 (R u37 Z1907 37) 38),Z6663,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R u101 Z2745 101),(R (R Z7450 u34 34) u98 98),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z485,Z3820,Z485,Z485⟩,⟨Z1198,Z5079,Z1198,Z1198⟩,⟨Z2251,(R Z6848 u104 104),Z2251,Z2251⟩,⟨(R u121 Z2932 121),Z7604,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u30 Z674 30),Z4268,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u27 Z1398 27),Z5373,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2429 u103 103),(R Z7147 u104 104),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u121 Z3137 121),(R (R Z7760 u34 34) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z883,Z4640,Z883,Z883⟩,⟨(R u91 Z1598 91),(R Z6000 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2590 u98 98),(R Z7308 u77 77),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3288⟩⟩,⟨⟨⟨Z139,Z3572,Z139,Z139⟩,⟨(R Z1092 u69 69),(R (R Z4849 u8 8) u72 72),(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨Z2140,(R Z6756 u104 104),Z2140,Z2140⟩,⟨Z2806,Z7498,Z2806,Z2806⟩⟩,⟨⟨Z509,Z3863,Z509,Z509⟩,⟨Z1229,(R Z5123 u120 120),Z1229,Z1229⟩,⟨Z2269,Z6881,Z2269,Z2269⟩,⟨(R u57 Z2950 57),(R (R Z7646 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z728,Z4376,Z728,Z728⟩,⟨Z1447,Z5433,Z1447,Z1447⟩,⟨Z2447,Z7200,Z2447,Z2447⟩,⟨Z3195,Z7790,Z3195,Z3195⟩⟩,⟨⟨Z924,Z4728,Z924,Z924⟩,⟨(R Z1653 u94 94),(R Z6288 u77 77),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2636,(R (R (R Z7353 u34 34) u77 77) u98 98),Z2636,Z2636⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨Z191,Z3689,Z191,Z191⟩,⟨Z1125,(R (R Z4887 u8 8) u72 72),Z1125,Z1125⟩,⟨Z2198,Z6790,Z2198,Z2198⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7528 u34 34) u98 98),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z576,(R (R Z3988 u8 8) u72 72),Z576,Z576⟩,⟨Z1321,Z5175,Z1321,Z1321⟩,⟨Z2345,(R Z7074 u104 104),Z2345,Z2345⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7674,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z777,Z4468,Z777,Z777⟩,⟨(R u30 Z1509 30),(R Z5713 u120 120),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2471,Z7235,Z2471,Z2471⟩,⟨Z3240,Z7827,Z3240,Z3240⟩⟩,⟨⟨(R u91 Z977 91),(R (R Z4759 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1801,(R (R Z6454 u34 34) u98 98),Z1801,Z1801⟩,⟨Z2658,(R (R Z7371 u77 77) u104 104),Z2658,Z2658⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3460,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1022,(R (R Z4793 u8 8) u72 72),Z1022,Z1022⟩,⟨Z1854,(R (R Z6559 u34 34) u98 98),Z1854,Z1854⟩,⟨(R Z2694 u120 120),Z7421,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3760,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1182,Z5022,Z1182,Z1182⟩,⟨Z2233,Z6825,Z2233,Z2233⟩,⟨Z2878,(R (R (R Z7589 u34 34) u98 98) u104 104),Z2878,Z2878⟩⟩,⟨⟨Z614,Z4092,Z614,Z614⟩,⟨(R u91 Z1384 91),Z5269,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2403 u39 39) u45 45),Z7115,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3096,(R (R Z7748 u34 34) u98 98),Z3096,Z3096⟩⟩,⟨⟨Z826,Z4556,Z826,Z826⟩,⟨(R u27 Z1570 27),(R Z5849 u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2562 u34 34),(R Z7271 u104 104),(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3273⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3519,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1042,(R (R Z4827 u8 8) u72 72),Z1042,Z1042⟩,⟨Z2028,Z6696,Z2028,Z2028⟩,⟨Z2764,(R Z7461 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z491,Z3824,Z491,Z491⟩,⟨Z1206,Z5085,Z1206,Z1206⟩,⟨Z2257,(R Z6856 u104 104),Z2257,Z2257⟩,⟨(R u121 Z2936 121),(R Z7608 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u30 Z681 30),Z4292,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u27 Z1403 27),Z5377,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2434 u103 103),Z7159,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u121 Z3144 121),(R (R Z7764 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z904,Z4672,Z904,Z904⟩,⟨(R u30 Z1621 30),(R (R Z6194 u34 34) u98 98),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2594,(R Z7317 u77 77),Z2594,Z2594⟩,Z3294⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3599,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1096,(R (R Z4857 u8 8) u72 72),Z1096,Z1096⟩,⟨Z2155,(R Z6767 u77 77),Z2155,Z2155⟩,⟨Z2824,(R Z7504 u104 104),Z2824,Z2824⟩⟩,⟨⟨(R u27 Z531 27),Z3874,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1249 u120 120),Z5132,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2273,Z7044,Z2273,Z2273⟩,⟨(R u57 Z2954 57),(R (R Z7650 u34 34) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z755,Z4400,Z755,Z755⟩,⟨(R Z1495 u94 94),Z5525,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2451,(R (R Z7217 u34 34) u98 98),Z2451,Z2451⟩,⟨Z3205,(R Z7800 u104 104),Z3205,Z3205⟩⟩,⟨⟨Z931,(R (R Z4738 u8 8) u72 72),Z931,Z931⟩,⟨(R Z1658 u94 94),(R Z6318 u104 104),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2644,(R (R (R Z7357 u34 34) u77 77) u98 98),Z2644,Z2644⟩,Z3320⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),Z3694,(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨(R u70 Z1133 70),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2207,(R (R Z6796 u34 34) u98 98),Z2207,Z2207⟩,⟨Z2862,Z7538,Z2862,Z2862⟩⟩,⟨⟨Z588,(R (R Z4004 u8 8) u72 72),Z588,Z588⟩,⟨(R Z1354 u94 94),(R Z5187 u120 120),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2362,Z7081,Z2362,Z2362⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7680,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z787,Z4484,Z787,Z787⟩,⟨(R u30 Z1513 30),(R Z5747 u120 120),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2480,(R (R Z7251 u34 34) u98 98),Z2480,Z2480⟩,⟨Z3247,Z7848,Z3247,Z3247⟩⟩,⟨⟨Z985,(R (R Z4763 u8 8) u72 72),Z985,Z985⟩,⟨(R Z1814 u103 103),(R (R Z6534 u34 34) u98 98),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2662,(R (R Z7375 u77 77) u104 104),Z2662,Z2662⟩,Z3386⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29607 ok29607)
