import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s27990 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 8265006124671624773784) (lf 6346382606463792283672) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 44535120453641) (lf 936857586157355078) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282128667113555558440) (lf 8781641058972081029152) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7379454317793297612932) (lf 13087604776) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 32438747488291) (lf 9150449844055423057960) (lf 32438747488291) (lf 32438747488291)) (node (lf 122610110882003) (lf 8117504215927661133832) (lf 122610110882003) (lf 122610110882003)) (node (lf 2105577) (lf 8560289142783976652842) (lf 2105577) (lf 2105577))) (node (node (lf 18143619751945) (lf 1135014320964337722) (lf 18143619751945) (lf 18143619751945)) (node (lf 1482931) (lf 8486367063997741006900) (lf 1482931) (lf 1482931)) (node (lf 16846119067) (lf 108861181181966) (lf 16846119067) (lf 16846119067)) (node (lf 16980598971) (lf 8781713137456840015942) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223397525) (lf 139648446742556) (lf 88521223397525) (lf 88521223397525)) (node (lf 9224227823600260169882) (lf 9396215820) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345490593) (lf 9445795896623801139220) (lf 141302345490593) (lf 141302345490593)) (lf 3293449))) (node (node (node (lf 1204363) (lf 3391829) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 7379562404179991855128) (lf 55528894341157) (lf 55528894341157)) (node (lf 128107132035209) (lf 1153049059969204328) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016041) (lf 1062939679261163556) (lf 16712016041) (lf 16712016041))) (node (node (lf 148437156880390) (lf 878307490654584856) (lf 148437156880390) (lf 148437156880390)) (node (lf 1417261) (lf 8412499018511429255212) (lf 1417261) (lf 1417261)) (node (lf 48934106603545) (lf 5682263784414951669772) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056419) (lf 1071977664975962172) (lf 2056419) (lf 2056419))) (node (node (lf 101715631349897) (lf 1144024269602144328) (lf 101715631349897) (lf 101715631349897)) (node (lf 1098979476296319124) (lf 9298059838636526469184) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1135030266232520860) (lf 6272586620770541846548) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513900345131228) (lf 9445795934007196483672) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 52229017165851) (lf 98967723868206) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311901) (lf 1062947927880466446) (lf 68723839311901) (lf 68723839311901)) (node (lf 15504023779) (lf 118757591285786) (lf 15504023779) (lf 15504023779)) (lf 3277077))) (node (node (node (lf 11074084997) (lf 3391845) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113757855876) (lf 9298167903037351002136) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 761869) (lf 7674539163777948139528) (lf 761869) (lf 761869)) (node (lf 15906726117) (lf 8117540260117842952228) (lf 15906726117) (lf 15906726117))) (node (node (lf 14161240211) (lf 1008913530189774888) (lf 14161240211) (lf 14161240211)) (node (lf 130303739125925) (lf 8412580083304722071596) (lf 130303739125925) (lf 130303739125925)) (node (lf 103971162662587912732344344) (lf 8560054939110678544396) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16980582645) (lf 122060286967896) (lf 16980582645) (lf 16980582645))) (node (node (lf 1270046982769172498) (lf 1135032463510175844) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 2023591) (lf 9150548947436481200212) (lf 2023591) (lf 2023591)) (node (lf 1144037465621446814) (lf 8707628896098669903892) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 2105473)) (node (node (lf 122608365592731) (lf 138550948364346) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819226783) (lf 1062947929356861476) (lf 12819226783) (lf 12819226783)) (node (lf 134706081079461) (lf 765699901610082336) (lf 134706081079461) (lf 134706081079461)) (lf 3195173))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (node (lf 89464347826474012186542088) (lf 8264916056523206393896) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12544308438262711230484) (lf 9127297032) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 140203773485287) (lf 120957688315946) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7822122132367603810436) (lf 1035935128356700206) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226767) (lf 9298185928430976794668) (lf 12819226767) (lf 12819226767)) (node (lf 136903762026649) (lf 9445705820233207054348) (lf 136903762026649) (lf 136903762026649)) (node (lf 2023655) (lf 140753058660456) (lf 2023655) (lf 2023655))) (node (node (lf 33537051025429) (lf 116558433779736) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711688377) (lf 9372081021903331885156) (lf 16711688377) (lf 16711688377)) (node (lf 70925010313297) (lf 8117504222524730900500) (lf 70925010313297) (lf 70925010313297)) (lf 141304359002337)) (node (node (lf 53330676293657) (lf 126458199326806) (lf 53330676293657) (lf 53330676293657)) (node (lf 1728707) (lf 13959618640) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266394278) (lf 8117459193125526880288) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391797)))) (node (node (node (node (lf 286727) (lf 3162439) (lf 286727) (lf 286727)) (node (lf 1335331) (lf 8412471985918548705304) (lf 1335331) (lf 1335331)) (node (lf 57730333810761) (lf 1044949474772582480) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108608659657) (lf 8781650066171335786528) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1171595) (lf 13087752250) (lf 1171595) (lf 1171595)) (node (lf 1342104577746755618) (lf 9150485872852442087464) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 119311441649815) (lf 8560262102494514708488) (lf 119311441649815) (lf 119311441649815)) (node (lf 958547) (lf 9445795908718429044778) (lf 958547) (lf 958547))) (node (node (lf 84628054252200188107210772) (lf 963877535526600768) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1482805) (lf 9298167918430513791028) (lf 1482805) (lf 1482805)) (node (lf 68725987057693) (lf 122055320911886) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250171) (lf 8560262142076933308496) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230805) (lf 109962437656616) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311931) (lf 936847138179645452) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345474257) (lf 9445453626350655242266) (lf 141302345474257) (lf 141302345474257)) (lf 3244301))) (node (node (node (lf 1597587) (lf 3178841) (lf 1597587) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 8412616101106624823320) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1044949476249747592) (lf 76974940848136) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726115) (lf 120957285662756) (lf 15906726115) (lf 15906726115))) (node (node (lf 86871016292486) (lf 1116999920173121560) (lf 86871016292486) (lf 86871016292486)) (node (lf 33538124898317) (lf 7084360466799689891884) (lf 33538124898317) (lf 33538124898317)) (node (lf 66526426882121) (lf 5903651734897633214476) (lf 66526426882121) (lf 66526426882121)) (node (lf 1859763) (lf 127556637229126) (lf 1859763) (lf 1859763))) (node (node (lf 6789122479188201341064) (lf 1135023667417153620) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515699) (lf 9371954901322555981888) (lf 1515699) (lf 1515699)) (node (lf 69825498701855) (lf 8117261028144852451348) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153060609204256988) (lf 9445732885811436437596) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 88521357615255) (lf 136351119769646) (lf 88521357615255) (lf 88521357615255)) (node (lf 95509714830349899919687708) (lf 12013748250) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 15772442787) (lf 129752707727386) (lf 15772442787) (lf 15772442787)) (lf 3195163))) (node (node (node (lf 1105927) (lf 3178857) (lf 1105927) (lf 1105927)) (node (lf 11745435815) (lf 6862963500321660567580) (lf 11745435815) (lf 11745435815)) (node (lf 15101206729) (lf 87970057289736) (lf 15101206729) (lf 15101206729)) (node (lf 16980484269) (lf 8781641061171104284708) (lf 16980484269) (lf 16980484269))) (node (node (lf 46731190542357) (lf 1135014319756378152) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218125) (lf 8412616112101741101100) (lf 15906218125) (lf 15906218125)) (node (lf 119311441764505) (lf 118756651761676) (lf 119311441764505) (lf 119311441764505)) (node (lf 16980549861) (lf 140751984918616) (lf 16980549861) (lf 16980549861))) (node (node (lf 120409073901723) (lf 1144040762276560998) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825639465) (lf 9371954913417183887446) (lf 3825639465) (lf 3825639465)) (node (lf 53332690051153) (lf 114359142055956) (lf 53332690051153) (lf 53332690051153)) (lf 70927023808609)) (node (node (lf 8191075032088930599054) (lf 126456722931776) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 70922862567457) (lf 891811143919124522) (lf 70922862567457) (lf 70922862567457)) (node (lf 1099005867797004452) (lf 9445498665645463912480) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3326245))) (node (node (node (lf 40134926082057) (lf 3473785) (lf 40134926082057) (lf 40134926082057)) (node (lf 11342766217) (lf 9371720700947792756776) (lf 11342766217) (lf 11342766217)) (node (lf 134705007239381) (lf 108860778528776) (lf 134705007239381) (lf 134705007239381)) (node (lf 16040960209) (lf 130853293113386) (lf 16040960209) (lf 16040960209))) (node (node (lf 7822230220957885309060) (lf 878304193998700596) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1433773) (lf 8486313017503677579310) (lf 1433773) (lf 1433773)) (node (lf 136903761928345) (lf 8781695091172493295628) (lf 136903761928345) (lf 136903761928345)) (node (lf 113643749955258445950812216) (lf 7969930297422576746566) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51131384569883) (lf 92369446043676) (lf 51131384569883) (lf 51131384569883)) (node (lf 9150449853405299277976) (lf 936847137911209992) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332287299617) (lf 9445669795834234535956) (lf 53332287299617) (lf 53332287299617)) (lf 17249018049)) (node (node (lf 10625756967207516225564) (lf 138553498501216) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1468229559387750471) (lf 14765416540) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1908841) (lf 9445624766435030515744) (lf 1908841) (lf 1908841)) (lf 3359031)))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 7379472332187444281368) (lf 15235063971) (lf 15235063971)) (node (lf 119311039013063) (lf 1112511168515915868) (lf 119311039013063) (lf 119311039013063)) (node (lf 136904835915977) (lf 8781713116566119088160) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1206988891270258692) (lf 15033524320) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 129205167038635) (lf 8486529186987256873000) (lf 129205167038635) (lf 129205167038635)) (node (lf 9076798002144061571222) (lf 8707854069482969071624) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056437) (lf 14764703804) (lf 2056437) (lf 2056437))) (node (node (lf 88520954929289) (lf 1116999922857476160) (lf 88520954929289) (lf 88520954929289)) (node (lf 93091568025198314593337364) (lf 9372062981116543303732) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733455517) (lf 140747018862606) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889492573) (lf 8781650092559614853200) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506840682637) (lf 136350717116456) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064438813) (lf 1112516660705427468) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709622460577) (lf 765696603075199002) (lf 123709622460577) (lf 123709622460577)) (lf 3211535))) (node (node (node (lf 872488965) (lf 3162463) (lf 872488965) (lf 872488965)) (node (lf 99517413531813) (lf 8265096191712208519192) (lf 99517413531813) (lf 99517413531813)) (node (lf 1794243) (lf 78074452492296) (lf 1794243) (lf 1794243)) (node (lf 16846282987) (lf 130852890460196) (lf 16846282987) (lf 16846282987))) (node (node (lf 1204243) (lf 878300893987373086) (lf 1204243) (lf 1204243)) (node (lf 59927477723173) (lf 8486313016404165951532) (lf 59927477723173) (lf 59927477723173)) (node (lf 66526963769429) (lf 7969714092754625363980) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389599349) (lf 118761215164496) (lf 8389599349) (lf 8389599349))) (node (node (lf 7969822190145161576584) (lf 1026943873429831776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2023609) (lf 8486466154184659615816) (lf 2023609) (lf 2023609)) (node (lf 12913288357932668993566) (lf 8707583860102396117012) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 141304358985951) (lf 8781713149551467921500) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 88521357582479) (lf 109963242962996) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592287) (lf 12013797408) (lf 4362592287) (lf 4362592287)) (node (lf 59930430971941) (lf 8117504225823265783834) (lf 59930430971941) (lf 59930430971941)) (lf 3326235))) (node (node (node (lf 4764852231) (lf 3195245) (lf 4764852231) (lf 4764852231)) (node (lf 15503581351) (lf 7084360458003596869660) (lf 15503581351) (lf 15503581351)) (node (lf 14698602707) (lf 8707601867903835865096) (lf 14698602707) (lf 14698602707)) (node (lf 201219084509286) (lf 891806189405831210) (lf 201219084509286) (lf 201219084509286))) (node (node (lf 83418980840616371656237074) (lf 900827139401121836) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 61026049810447) (lf 8412670155297269645356) (lf 61026049810447) (lf 61026049810447)) (node (lf 136903762043081) (lf 129751768203276) (lf 136903762043081) (lf 136903762043081)) (node (lf 16443547829) (lf 130856648556636) (lf 16443547829) (lf 16443547829))) (node (node (lf 8043618171440365453450) (lf 85772107743256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3825541145) (lf 9298194964217533874272) (lf 3825541145) (lf 3825541145)) (node (lf 70925010329689) (lf 127553281785876) (lf 70925010329689) (lf 70925010329689)) (lf 70926889590849)) (node (node (lf 8191210140077751713934) (lf 116561655005256) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806492703664571351072) (lf 1466428) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 61029942616135) (lf 118757993938976) (lf 61029942616135) (lf 61029942616135)) (lf 3162411))) (node (node (node (lf 79791760605869319544422404) (lf 3416479) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716168319113) (lf 7084360464600666636328) (lf 101716168319113) (lf 101716168319113)) (node (lf 990910679573217428) (lf 122054918258696) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 17248936145) (lf 7969930282029413957674) (lf 17248936145) (lf 17248936145))) (node (node (lf 14429659287) (lf 1026927929504596020) (lf 14429659287) (lf 14429659287)) (node (lf 1417385) (lf 9298023799943902789678) (lf 1417385) (lf 1417385)) (node (lf 14967087323) (lf 8707529813608332689422) (lf 14967087323) (lf 14967087323)) (node (lf 9445854497302812360888) (lf 8191345269503022563398) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537319477261) (lf 102265050841116) (lf 33537319477261) (lf 33537319477261)) (node (lf 67624059232299) (lf 806222408020246540) (lf 67624059232299) (lf 67624059232299)) (node (lf 123710025212113) (lf 8191345242015231868948) (lf 123710025212113) (lf 123710025212113)) (lf 3195139)) (node (node (lf 123705863954589) (lf 138553766936676) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035945575462789314) (lf 15570231400) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 66527500755017) (lf 8560226086891635212320) (lf 66527500755017) (lf 66527500755017)) (lf 3359035)))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 7379508360984463310872) (lf 1351717) (lf 1351717)) (node (lf 119310502125705) (lf 1044957171353976926) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241449) (lf 93469494558756) (lf 15638241449) (lf 15638241449))) (node (node (lf 94568470126730) (lf 16644137080) (lf 94568470126730) (lf 94568470126730)) (node (lf 8633859947400709554314) (lf 9298194933431208296488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1777753) (lf 8781713103371979554824) (lf 1777753) (lf 1777753)) (node (lf 2056439) (lf 15972810812) (lf 2056439) (lf 2056439))) (node (node (lf 101715631349909) (lf 1026930679290298440) (lf 101715631349909) (lf 101715631349909)) (node (lf 134702591025301) (lf 9298059835337991585850) (lf 134702591025301) (lf 134702591025301)) (node (lf 139103322218653) (lf 8707854072781503954958) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180253) (lf 8191345279398627213400) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 990879889489084564) (lf 109962706092076) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738221977629) (lf 1153019920293822476) (lf 35738221977629) (lf 35738221977629)) (node (lf 9445746397716005126304) (lf 9445498662346929029146) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3326223))) (node (node (node (lf 2483134469) (lf 3293535) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 9150548914451132366872) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 761937) (lf 7674512142180183867400) (lf 761937) (lf 761937)) (node (lf 9224444023324234498218) (lf 8117504231320823922724) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10134659219) (lf 1144021518340046878) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 7084387488397454164012) (lf 11611234469) (lf 11611234469)) (node (lf 66526963769417) (lf 90169349013516) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389566565) (lf 129756331606096) (lf 8389566565) (lf 8389566565))) (node (node (lf 10404224882845128286226) (lf 1135030264486920288) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1564839) (lf 8486529204579442917448) (lf 1564839) (lf 1564839)) (node (lf 140202699579551) (lf 8707601874500905631764) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445881521099734106302) (lf 8781713150650979549278) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122608365609119) (lf 138550545711156) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575583) (lf 98417297031204) (lf 12953575583) (lf 12953575583)) (node (lf 130307766132963) (lf 8560289133987883630618) (lf 130307766132963) (lf 130307766132963)) (lf 3244321))) (node (node (node (lf 13355786375) (lf 3260783) (lf 13355786375) (lf 13355786375)) (node (lf 31338833158153) (lf 9150539909450900865052) (lf 31338833158153) (lf 31338833158153)) (node (lf 51133264076821) (lf 8560054936911655288840) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114718443) (lf 1071950177185005610) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516339658901) (lf 1116999921515298860) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 9298167914032467279916) (lf 12819226795) (lf 12819226795)) (node (lf 136904298930389) (lf 8191246158425383026700) (lf 136904298930389) (lf 136904298930389)) (node (lf 974951) (lf 130856782774366) (lf 974951) (lf 974951))) (node (node (lf 18143888236557) (lf 95667712540696) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622761) (lf 9372081019704308629600) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329633) (lf 7674737328758622568468) (lf 70925010329633) (lf 70925010329633)) (lf 14167680482238421270592)) (node (node (lf 53328528793625) (lf 136352864600136) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197695649) (lf 13289021510) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407277777095) (lf 129753110380576) (lf 131407277777095) (lf 131407277777095)) (lf 3309867))) (node (node (node (lf 110512261243017) (lf 3309953) (lf 110512261243017) (lf 110512261243017)) (node (lf 15637749897) (lf 8412553059507934543912) (lf 15637749897) (lf 15637749897)) (node (lf 1761367) (lf 140746616209416) (lf 1761367) (lf 1761367)) (node (lf 1941737) (lf 8560262121186212380714) (lf 1941737) (lf 1941737))) (node (node (lf 14429708439) (lf 878307492936286266) (lf 14429708439) (lf 14429708439)) (node (lf 434227) (lf 7084387492795500675124) (lf 434227) (lf 434227)) (node (lf 14967070931) (lf 90169483231246) (lf 14967070931) (lf 14967070931)) (node (lf 8523833403) (lf 8560289158177139441734) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129237020685) (lf 123155772080156) (lf 51129237020685) (lf 51129237020685)) (node (lf 855786745484361882) (lf 1112482575844458508) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 141302345490649) (lf 8560289130689348747284) (lf 141302345490649) (lf 141302345490649)) (lf 3178761)) (node (node (lf 123705863938201) (lf 139653412798566) (lf 123705863938201) (lf 123705863938201)) (node (lf 1035945575395639430) (lf 15973376110) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500738601) (lf 8707836068278599090208) (lf 66527500738601) (lf 66527500738601)) (lf 3195197))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 155653) (lf 155653)) (node (lf 1008911880453079196) (lf 6641530511643681980440) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57730333745223) (lf 990900781685899334) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196222757367775272) (lf 9445723845626832846880) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 900812294652502150) (lf 13087637548) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 10994520702001000833058) (lf 9371810772940340330536) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 119311441748167) (lf 8560226073697495678984) (lf 119311441748167) (lf 119311441748167)) (node (lf 1908945) (lf 8707863095373921501226) (lf 1908945) (lf 1908945))) (node (node (lf 48930482233365) (lf 1144021520219095098) (lf 48930482233365) (lf 48930482233365)) (node (lf 1532083) (lf 9298023803242437673012) (lf 1532083) (lf 1532083)) (node (lf 9224371956933029675162) (lf 114358739402766) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816747) (lf 9445795924111591833670) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521223397517) (lf 123155906297886) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738222026805) (lf 16577036300) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890961617) (lf 9445804903823055896596) (lf 123709890961617) (lf 123709890961617)) (lf 3326217))) (node (node (node (lf 1335435) (lf 3473749) (lf 1335435) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 7822320290746845429784) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128107668906121) (lf 1071986465699643500) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638012073) (lf 108862657576996) (lf 15638012073) (lf 15638012073))) (node (node (lf 148437157003279) (lf 954870333587488792) (lf 148437157003279) (lf 148437157003279)) (node (lf 33538124898341) (lf 9150368781461153497132) (lf 33538124898341) (lf 33538124898341)) (node (lf 53332287348809) (lf 5903624713299868942348) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056403) (lf 114362497499206) (lf 2056403) (lf 2056403))) (node (node (lf 119307817394313) (lf 963886881576763476) (lf 119307817394313) (lf 119307817394313)) (node (lf 1098977826827436180) (lf 8412724209487914467392) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1135028616763703452) (lf 693635710502256660) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153060609606975724) (lf 8560289170271767347292) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 18144022421519) (lf 109962840309806) (lf 18144022421519) (lf 18144022421519)) (node (lf 33538661785629) (lf 12013699092) (lf 33538661785629) (lf 33538661785629)) (node (lf 15772459235) (lf 120956614574106) (lf 15772459235) (lf 15772459235)) (lf 3293461))) (node (node (node (lf 10000375941) (lf 3457381) (lf 10000375941) (lf 10000375941)) (node (lf 3154452519) (lf 9371954879332323426328) (lf 3154452519) (lf 3154452519)) (node (lf 892941) (lf 8559982879317617229832) (lf 892941) (lf 892941)) (node (lf 16980484331) (lf 8781623046772594769956) (lf 16980484331) (lf 16980484331))) (node (node (lf 7748434236364146507923) (lf 1026927928699289640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 130303739125901) (lf 9298023798844391161900) (lf 130303739125901) (lf 130303739125901)) (node (lf 103972048137830297584074776) (lf 9395732492) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712114405) (lf 127557845188696) (lf 16712114405) (lf 16712114405))) (node (node (lf 102815008792731) (lf 1144039662764933220) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023575) (lf 9150593983432754987092) (lf 2023575) (lf 2023575)) (node (lf 1144036915530088606) (lf 9932603412) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70927023841401)) (node (node (lf 122606218043535) (lf 109964048269376) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325167) (lf 1153019921904435236) (lf 17114325167) (lf 17114325167)) (node (lf 1099008067021611234) (lf 93469226123296) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3227941))) (node (node (node (lf 13356032135) (lf 3391859) (lf 13356032135) (lf 13356032135)) (node (lf 10920940896786378440712) (lf 8412490009113151242280) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 121510599237843) (lf 990866690986704904) (lf 121510599237843) (lf 121510599237843)) (node (lf 131407411994799) (lf 122057199960106) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7822230220957885309074) (lf 1116988374428614702) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16040452239) (lf 9371972904725949218860) (lf 16040452239) (lf 16040452239)) (node (lf 136904298930377) (lf 8191345237617185357836) (lf 136904298930377) (lf 136904298930377)) (node (lf 2023639) (lf 130857722298476) (lf 2023639) (lf 2023639))) (node (node (lf 51129237069845) (lf 125354526933016) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416524441) (lf 1112466082901360648) (lf 12416524441) (lf 12416524441)) (node (lf 53332555735073) (lf 8191291198819703324692) (lf 53332555735073) (lf 53332555735073)) (lf 17249050873)) (node (node (lf 10625612834976808796184) (lf 125359358771296) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1859779) (lf 16577593424) (lf 1859779) (lf 1859779)) (node (lf 9076843046387410583718) (lf 8191246169420499304480) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473717)))) (node (node (node (node (lf 286739) (lf 3211591) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 6641602569237720039448) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852041) (lf 1062963873282097232) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712016103) (lf 9445732852826087604256) (lf 16712016103) (lf 16712016103))) (node (node (lf 1269899) (lf 13087801408) (lf 1269899) (lf 1269899)) (node (lf 1342104577880973346) (lf 8412724196293774934056) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 122609976631495) (lf 8781623031379431981064) (lf 122609976631495) (lf 122609976631495)) (node (lf 811091) (lf 13288128572) (lf 811091) (lf 811091))) (node (node (lf 88520954929301) (lf 1008913531800387648) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339638464533) (lf 9150611980239078457396) (lf 31339638464533) (lf 31339638464533)) (node (lf 12839492374438441811996) (lf 127552879132686) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16846119099) (lf 8781623070961850581072) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230797) (lf 123156577386536) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064504365) (lf 999897532962947084) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709890896033) (lf 90170288537626) (lf 123709890896033) (lf 123709890896033)) (lf 3260685))) (node (node (node (lf 1597603) (lf 3227993) (lf 1597603) (lf 1597603)) (node (lf 88255274414894044026257412) (lf 9150485864056349065240) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1044953874296258696) (lf 7305541231908302716936) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16846266603) (lf 122056797306916) (lf 16846266603) (lf 16846266603))) (node (node (lf 95667109314694) (lf 1135014318682636312) (lf 95667109314694) (lf 95667109314694)) (node (lf 59927477723179) (lf 7379508371979579588652) (lf 59927477723179) (lf 59927477723179)) (node (lf 48934106505241) (lf 84671790792716) (lf 48934106505241) (lf 48934106505241)) (node (lf 1728691) (lf 129755660517446) (lf 1728691) (lf 1728691))) (node (node (lf 7969714099905612644488) (lf 1144030866671910996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564857) (lf 9298185939426093072448) (lf 1564857) (lf 1564857)) (node (lf 1576329145255452758) (lf 87970862596116) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 2089087) (lf 8707908158857985982556) (lf 2089087) (lf 2089087))) (node (node (lf 88521357615247) (lf 138550143057966) (lf 88521357615247) (lf 88521357615247)) (node (lf 95509714816837451367415836) (lf 891811142845382682) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8634112179769926238370) (lf 130852219371546) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244315))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1006706695) (lf 1006706695)) (node (lf 15503532199) (lf 7084324429206577840156) (lf 15503532199) (lf 15503532199)) (node (lf 15034097864) (lf 7674566185375712411656) (lf 15034097864) (lf 15034097864)) (node (lf 1135037413930598572) (lf 9445723847825856102436) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 46732801187861) (lf 1144021519011135528) (lf 46732801187861) (lf 46732801187861)) (node (lf 130303739076749) (lf 8486403088396713525292) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709622509769) (lf 120955675049996) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980549845) (lf 122060555403356) (lf 16980549845) (lf 16980549845))) (node (node (lf 6862900449933387776138) (lf 1135043458626453624) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639541) (lf 9150612004428334268512) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329693) (lf 118757188632596) (lf 70925010329693) (lf 70925010329693)) (lf 70927023808577)) (node (node (lf 8191210140627843104918) (lf 136352327729216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11806492703664705601592) (lf 936847140192911402) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1099008066820260004) (lf 10737909792) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375401))) (node (node (node (lf 9740061028098481635332) (lf 3539321) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12416524453) (lf 8412499016312405999656) (lf 12416524453) (lf 12416524453)) (node (lf 121510599237781) (lf 114358336749576) (lf 121510599237781) (lf 121510599237781)) (node (lf 1958125) (lf 140748897910826) (lf 1958125) (lf 1958125))) (node (node (lf 5838675991) (lf 878307492533633076) (lf 5838675991) (lf 5838675991)) (node (lf 12953444521) (lf 9297969756748374245422) (lf 12953444521) (lf 12953444521)) (node (lf 9150593986187843240088) (lf 9445777877827245113356) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 113643491687329514818043960) (lf 8560226107782356140102) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 18143888187405) (lf 94568469331996) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 1062947927477813256) (lf 1531963) (lf 1531963)) (node (lf 70925010280481) (lf 8117540251321749930004) (lf 70925010280481) (lf 70925010280481)) (lf 17248821441)) (node (node (lf 10625756967207516209176) (lf 139653010145376) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1468220762355195910) (lf 14899634270) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 66527500755045) (lf 7969930276531855818784) (lf 66527500755045) (lf 66527500755045)) (lf 3408183)))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 8264916047727113371672) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035271) (lf 1062970470351863900) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915945) (lf 9445795903220870905888) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 774704907278172292) (lf 15033983072) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 129205167055019) (lf 9150611973642008690728) (lf 129205167055019) (lf 129205167055019)) (node (lf 9076770979996205891734) (lf 9445723832432693313544) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007267) (lf 14898937916) (lf 2007267) (lf 2007267))) (node (node (lf 119307817394327) (lf 1135014321366990912) (lf 119307817394327) (lf 119307817394327)) (node (lf 93091568007182266614972436) (lf 8265006138411358617658) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139103053766813) (lf 8117459183229922230286) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889492541) (lf 8781695128555888640080) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 121506572181645) (lf 138549740404776) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860077) (lf 1062947927746248716) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345441441) (lf 93468823470106) (lf 141302345441441) (lf 141302345441441)) (lf 3244303))) (node (node (node (lf 1409359877) (lf 3211615) (lf 1409359877) (lf 1409359877)) (node (lf 125905692598437) (lf 9150539907251877609496) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925315) (lf 7674485120582419595272) (lf 1925315) (lf 1925315)) (node (lf 16040943787) (lf 140748495257636) (lf 16040943787) (lf 16040943787))) (node (node (lf 1543675923) (lf 878307491057238046) (lf 1543675923) (lf 1543675923)) (node (lf 59926403915789) (lf 9150395803058917769260) (lf 59926403915789) (lf 59926403915789)) (node (lf 53332287332377) (lf 8117288045344570212364) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121131109) (lf 120960238452816) (lf 8121131109) (lf 8121131109))) (node (node (lf 7969822190145161560200) (lf 1035951072684589152) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564851) (lf 9150548940839411433544) (lf 1564851) (lf 1564851)) (node (lf 123710025162911) (lf 90169885884436) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304358887647) (lf 9445804943405474496604) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122606352326807) (lf 125356405981236) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228341807) (lf 1112503467907874848) (lf 4228341807) (lf 4228341807)) (node (lf 64328745918501) (lf 8560226083593100328986) (lf 64328745918501) (lf 64328745918501)) (lf 3490077))) (node (node (node (lf 9597689991) (lf 3342701) (lf 9597689991) (lf 9597689991)) (node (lf 15503515783) (lf 7084387479601361141788) (lf 15503515783) (lf 15503515783)) (node (lf 14430134419) (lf 8781388844198808289288) (lf 14430134419) (lf 14430134419)) (node (lf 201218077802542) (lf 990885382684377130) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 83418980840616371656237060) (lf 1008913530458210348) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 61026049777679) (lf 8412724198492798189612) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441666201) (lf 130851279847436) (lf 119311441666201) (lf 119311441666201)) (node (lf 16443416757) (lf 140752253354076) (lf 16443416757) (lf 16443416757))) (node (node (lf 8043618172539877081226) (lf 86871619387416) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639529) (lf 9371981940512506298464) (lf 8120639529) (lf 8120639529)) (node (lf 53332690018337) (lf 129752305074196) (lf 53332690018337) (lf 53332690018337)) (lf 70926889394241)) (node (node (lf 1318945) (lf 123158724870216) (lf 1318945) (lf 1318945)) (node (lf 12953575585) (lf 108863664209980) (lf 12953575585) (lf 12953575585)) (node (lf 61029808365639) (lf 120957017227296) (lf 61029808365639) (lf 61029808365639)) (lf 3195179))) (node (node (node (lf 9740205152083657170950) (lf 3383707) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 128104447385737) (lf 8412526037910170271784) (lf 128104447385737) (lf 128104447385737)) (node (lf 1098997070630109332) (lf 127552476479496) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2105583) (lf 8117504234619358806058) (lf 2105583) (lf 2105583))) (node (node (lf 10671546515) (lf 1116999922052169780) (lf 10671546515) (lf 10671546515)) (node (lf 1581229) (lf 9150620984139798331438) (lf 1581229) (lf 1581229)) (node (lf 14832853203) (lf 84671925010446) (lf 14832853203) (lf 14832853203)) (node (lf 9445854497302812229816) (lf 8707854103567829532742) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 51129505521677) (lf 105563585773596) (lf 51129505521677) (lf 51129505521677)) (node (lf 94905178124558541550665770) (lf 806229005090111500) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 141302345490653) (lf 8560280123490093989908) (lf 141302345490653) (lf 141302345490653)) (lf 3227907)) (node (node (lf 106113677910169) (lf 139653278580836) (lf 106113677910169) (lf 106113677910169)) (node (lf 963880284776317062) (lf 16577790056) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66527500754985) (lf 8707800039481580060704) (lf 66527500754985) (lf 66527500754985)) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3260753) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 7822230218754297856024) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147913) (lf 1112516666208354398) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899593) (lf 8707628904894762926116) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 774704907278172292) (lf 16644595832) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8633913991695816810634) (lf 9298275998224501112872) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 53332287348821) (lf 9445795890026731372552) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023651) (lf 17180917820) (lf 2023651) (lf 2023651))) (node (node (lf 119307817394325) (lf 1035937878545055816) (lf 119307817394325) (lf 119307817394325)) (node (lf 134702322458773) (lf 9150593969139103825978) (lf 134702322458773) (lf 134702322458773)) (node (lf 139103053717661) (lf 9445723835731228196878) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719069) (lf 8707854113463434182744) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 990879889489035404) (lf 125355869110316) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 68723839311925) (lf 1153057303689166860) (lf 68723839311925) (lf 68723839311925)) (node (lf 9445746397715736690848) (lf 10335256602) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3178773))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 9298122867041077215256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 893009) (lf 8117233999950018412552) (lf 893009) (lf 893009)) (node (lf 1941613) (lf 8707800041680603316260) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 878296496611885096) (lf 10403094675) (lf 10403094675)) (node (lf 11611234445) (lf 9150422824656682041388) (lf 11611234445) (lf 11611234445)) (node (lf 53332287234073) (lf 765688906493804556) (lf 53332287234073) (lf 53332287234073)) (node (lf 8389566517) (lf 130855843250256) (lf 8389566517) (lf 8389566517))) (node (node (lf 1270031589472165906) (lf 1144037463741677664) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1564823) (lf 9150611991234194735176) (lf 1564823) (lf 1564823)) (node (lf 1144037465621479638) (lf 93468420816916) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 9445881521099733975230)) (node (node (lf 87421577519247) (lf 105565599039546) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325103) (lf 12013830180) (lf 12819325103) (lf 12819325103)) (node (lf 130307497681061) (lf 90170691190816) (lf 130307497681061) (lf 130307497681061)) (lf 3277089))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (node (lf 57727112224777) (lf 8412526032412612132894) (lf 57727112224777) (lf 57727112224777)) (node (lf 12544308438262711230546) (lf 8707628889501600137224) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 17114718439) (lf 108863060230186) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136316053) (lf 1135014320024813612) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452175) (lf 9371954890327439704108) (lf 11745452175) (lf 11745452175)) (node (lf 123709622493337) (lf 8560181039900245147660) (lf 123709622493337) (lf 123709622493337)) (node (lf 974935) (lf 140752387571806) (lf 974935) (lf 974935))) (node (node (lf 33537319477275) (lf 98966247473176) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416622745) (lf 9150621013826612281444) (lf 12416622745) (lf 12416622745)) (node (lf 53332555800657) (lf 8117459186528457113620) (lf 53332555800657) (lf 53332555800657)) (lf 14167680482238152835136)) (node (node (lf 53330676293663) (lf 138551887888456) (lf 53330676293663) (lf 53330676293663)) (node (lf 17248559265) (lf 16577511494) (lf 17248559265) (lf 17248559265)) (node (lf 131407143526599) (lf 130852622024736) (lf 131407143526599) (lf 131407143526599)) (lf 3326251))) (node (node (node (lf 756688309476966532) (lf 13087473688) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8560118005452542083208) (lf 9297996775047603634216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 52232775721031) (lf 7674737322161552801800) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105581) (lf 8191345254109859774506) (lf 2105581) (lf 2105581))) (node (node (lf 7895918115861830975622) (lf 954870335869190202) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 483379) (lf 8264979113515059462196) (lf 483379) (lf 483379)) (node (lf 16846151899) (lf 93468018163726) (lf 16846151899) (lf 16846151899)) (node (lf 17114833147) (lf 8707863110767084290118) (lf 17114833147) (lf 17114833147))) (node (node (lf 51131384569877) (lf 125354795368476) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126004372998078634) (lf 98415686418444) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025179297) (lf 8707863083279293595668) (lf 123710025179297) (lf 123710025179297)) (lf 3211529)) (node (node (lf 123708011454621) (lf 138555109113976) (lf 123708011454621) (lf 123708011454621)) (node (lf 1646665) (lf 16577839214) (lf 1646665) (lf 1646665)) (node (lf 57731139051561) (lf 8191345248612301635616) (lf 57731139051561) (lf 57731139051561)) (lf 3277117))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 286725) (lf 286725)) (node (lf 1008911880453079192) (lf 7822122132363240767512) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 48933166964745) (lf 1062958375723958342) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196222757233557544) (lf 8560289137286418513952) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 900812294652502148) (lf 13087653934) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1342097980676988962) (lf 8412616109902717845544) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 122610110881991) (lf 8707800026287440527368) (lf 122610110881991) (lf 122610110881991)) (node (lf 2105553) (lf 9445777894319919530026) (lf 2105553) (lf 2105553))) (node (node (lf 48929945329673) (lf 900827140743299136) (lf 48929945329673) (lf 48929945329673)) (node (lf 1466531) (lf 8412724202890844700724) (lf 1466531) (lf 1466531)) (node (lf 1810525) (lf 118756785979406) (lf 1810525) (lf 1810525)) (node (lf 17114816731) (lf 9445804931310846591046) (lf 17114816731) (lf 17114816731))) (node (node (lf 121506840682651) (lf 125354929586206) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738222026797) (lf 891811141905858572) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345474265) (lf 87971265249306) (lf 141302345474265) (lf 141302345474265)) (lf 3178765))) (node (node (node (lf 1597579) (lf 3473751) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044227608610) (lf 7896107267041817853976) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1044953874766045382) (lf 1112519965682810988) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136904835670185) (lf 114360215797796) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1215997190170861574) (lf 963877532842246168) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 24741897609229) (lf 9371729710346070769708) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769431) (lf 81373255860236) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056371) (lf 118760544075846) (lf 2056371) (lf 2056371))) (node (node (lf 119309428072601) (lf 1008922877850550356) (lf 119309428072601) (lf 119309428072601)) (node (lf 516153) (lf 9150593972437638709312) (lf 516153) (lf 516153)) (node (lf 1135030266232471708) (lf 84672327663636) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1153060609606975708) (lf 8707863122861712195676) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 52229017165839) (lf 123156980039726) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570810925) (lf 891811142442729492) (lf 68723570810925) (lf 68723570810925)) (node (lf 15772475619) (lf 122056126218266) (lf 15772475619) (lf 15772475619)) (lf 3408153))) (node (node (node (lf 11074117765) (lf 3539301) (lf 11074117765) (lf 11074117765)) (node (lf 6912548903) (lf 8412471988117571960860) (lf 6912548903) (lf 6912548903)) (node (lf 1712209) (lf 8707556831907562078216) (lf 1712209) (lf 1712209)) (node (lf 16980484325) (lf 8191345250811324891172) (lf 16980484325) (lf 16980484325))) (node (node (lf 1220629) (lf 1035935127954047016) (lf 1220629) (lf 1220629)) (node (lf 11611185293) (lf 7822320301741961707564) (lf 11611185293) (lf 11611185293)) (node (lf 119311441764553) (lf 108861046964236) (lf 119311441764553) (lf 119311441764553)) (node (lf 16712114389) (lf 129756868477016) (lf 16712114389) (lf 16712114389))) (node (node (lf 120407194837147) (lf 1117019164512288870) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361316282518) (lf 8486511197877514797142) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1843297) (lf 990873288056471572) (lf 1843297) (lf 1843297)) (lf 70927023841377)) (node (node (lf 122608365592719) (lf 123158187999296) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325151) (lf 12013879338) (lf 17114325151) (lf 17114325151)) (node (lf 9003074085041039229092) (lf 8117333092335960277024) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260709))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 11342766245) (lf 8486276985408123666472) (lf 11342766245) (lf 11342766245)) (node (lf 119311307530389) (lf 1044909887320457224) (lf 119311307530389) (lf 119311307530389)) (node (lf 16040960233) (lf 127554758180906) (lf 16040960233) (lf 16040960233))) (node (node (lf 7822230218758660702340) (lf 1116999921649516590) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8781505959233624260750) (lf 9150620983040286703660) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709622395033) (lf 8560289126291302236172) (lf 123709622395033) (lf 123709622395033)) (node (lf 2039929) (lf 140753327095916) (lf 2039929) (lf 2039929))) (node (node (lf 33537051025421) (lf 138548666662936) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622825) (lf 12013600776) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313249) (lf 8560226080294565445652) (lf 70925010313249) (lf 70925010313249)) (lf 17249050849)) (node (node (lf 10625756950164884652056) (lf 126458870415456) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1630279) (lf 14496981080) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 8560181050895361425440) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506485)))) (node (node (node (node (lf 1161947396767268868) (lf 3227975) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 11208532131) (lf 6862963498122637312024) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874249) (lf 1153035865829670992) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 8781695102167609573408) (lf 15638257865) (lf 15638257865))) (node (node (lf 1400971) (lf 13423370312) (lf 1400971) (lf 1400971)) (node (lf 102816082665643) (lf 9150593959243499175976) (lf 102816082665643) (lf 102816082665643)) (node (lf 122609976533143) (lf 8191345235418162102280) (lf 122609976533143) (lf 122609976533143)) (node (lf 111830139851395718072385586) (lf 13959299132) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84122774184073) (lf 1026927930309902400) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538661720085) (lf 9298185932829023305780) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709890978005) (lf 129751902421006) (lf 123709890978005) (lf 123709890978005)) (node (lf 2072701) (lf 9445723872015111913552) (lf 2072701) (lf 2072701))) (node (node (lf 88521223348365) (lf 125355600674856) (lf 88521223348365) (lf 88521223348365)) (node (lf 33539064504349) (lf 1112511163147206668) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345474209) (lf 7674584209669826576410) (lf 141302345474209) (lf 141302345474209)) (lf 3293453))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414894044227608580) (lf 9298059816646293913624) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8560262142083443769480) (lf 8559919828922833928200) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726059) (lf 127554355527716) (lf 15906726059) (lf 15906726059))) (node (node (lf 95668115988618) (lf 1144021517937393688) (lf 95668115988618) (lf 95668115988618)) (node (lf 59926403964941) (lf 8264952087519248678956) (lf 59926403964941) (lf 59926403964941)) (node (lf 66526426882073) (lf 8117261023746805940236) (lf 66526426882073) (lf 66526426882073)) (node (lf 9224480056518695862450) (lf 130855172161606) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7969822190145161576596) (lf 1008923977362178134) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515687) (lf 9150620994035402981440) (lf 1515687) (lf 1515687)) (node (lf 1576312652513853470) (lf 7674566191972782178324) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 70927023726687) (lf 8781695135152958406748) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 105014166282395) (lf 102266661453876) (lf 105014166282395) (lf 105014166282395)) (node (lf 95509714830349899516968988) (lf 1071955127940530202) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1876069) (lf 140747824168986) (lf 1876069) (lf 1876069)) (lf 3277083))) (node (node (node (lf 4764803079) (lf 3228009) (lf 4764803079) (lf 4764803079)) (node (lf 15503515811) (lf 9297933718055750565916) (lf 15503515811) (lf 15503515811)) (node (lf 5839167571) (lf 90169080578056) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 9445795905419894161444) (lf 1957999) (lf 1957999))) (node (node (lf 83417800140907063963435012) (lf 878297596391964716) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 9150485875051465343020) (lf 1433647) (lf 1433647)) (node (lf 136904298930391) (lf 122055186694156) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980549813) (lf 127558113624156) (lf 16980549813) (lf 16980549813))) (node (node (lf 8043492070650799079562) (lf 1144050657881211000) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362543145) (lf 9298185957018279116896) (lf 4362543145) (lf 4362543145)) (node (lf 53332690051105) (lf 120956211920916) (lf 53332690051105) (lf 53332690051105)) (lf 70927023611969)) (node (node (lf 8191210140627843104910) (lf 138551351017536) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11806492703664705601568) (lf 1062947929759514666) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1099008067021611172) (lf 108862389141536) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3457321))) (node (node (node (lf 9740205143286557491204) (lf 3187075) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11342749833) (lf 9297942731852075089960) (lf 11342749833) (lf 11342749833)) (node (lf 134705007206549) (lf 118756383326216) (lf 134705007206549) (lf 134705007206549)) (node (lf 16040927441) (lf 7674737340853250474026) (lf 16040927441) (lf 16040927441))) (node (node (lf 10671562903) (lf 963877534721294388) (lf 10671562903) (lf 10671562903)) (node (lf 1433769) (lf 9297996778346138517550) (lf 1433769) (lf 1433769)) (node (lf 9150593986187843141784) (lf 9445804899425009385484) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905641238745) (lf 8707800060372300988486) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 33537319477269) (lf 95667980976156) (lf 33537319477269) (lf 33537319477269)) (node (lf 34638710399019) (lf 1071955126732570632) (lf 34638710399019) (lf 34638710399019)) (node (lf 70925010214945) (lf 8560262109091584475156) (lf 70925010214945) (lf 70925010214945)) (lf 9482770506747171569856)) (node (node (lf 88521357631641) (lf 126459138850916) (lf 88521357631641) (lf 88521357631641)) (node (lf 1468229558448218118) (lf 15570108467) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 57731273498697) (lf 8117504229121800667168) (lf 57731273498697) (lf 57731273498697)) (lf 3473719)))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 8412490000317058220056) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614601) (lf 1071977669606621276) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712016101) (lf 9445804910420125663264) (lf 16712016101) (lf 16712016101))) (node (node (lf 85771370446980) (lf 15302418532) (lf 85771370446980) (lf 85771370446980)) (node (lf 129205167022243) (lf 9371972902526925963304) (lf 129205167022243) (lf 129205167022243)) (node (lf 9076798002144061472918) (lf 8707863076682223829000) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007251) (lf 15570108476) (lf 2007251) (lf 2007251))) (node (node (lf 119307280507017) (lf 1144021520621748288) (lf 119307280507017) (lf 119307280507017)) (node (lf 101716973625493) (lf 9298023806540972556346) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103322218709) (lf 7969930266636251168782) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889361469) (lf 8781713142954398154832) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 720662262378037388) (lf 98967589650476) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 68723570860061) (lf 1071955127001006092) (lf 68723570860061) (lf 68723570860061)) (node (lf 9445746397716005191888) (lf 7674611231267590848538) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3260687))) (node (node (node (lf 2483101701) (lf 3244383) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 9298113859841822457880) (lf 125906229502117) (lf 125906229502117)) (node (lf 1925339) (lf 8707502788712033533960) (lf 1925339) (lf 1925339)) (node (lf 15772442795) (lf 8117459195324550135844) (lf 15772442795) (lf 15772442795))) (node (node (lf 1812111379) (lf 954870333990141982) (lf 1812111379) (lf 1812111379)) (node (lf 59927477723149) (lf 9297969755648862617644) (lf 59927477723149) (lf 59927477723149)) (node (lf 66526426865737) (lf 9445453618654073847820) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121131093) (lf 122059750096976) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269787) (lf 1117015862219309152) (lf 1269787) (lf 1269787)) (node (lf 1466535) (lf 9371909869724328706120) (lf 1466535) (lf 1466535)) (node (lf 140202833862815) (lf 7674584206371291693076) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358756543) (lf 8707908159957497610334) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 105014166282383) (lf 126455917625396) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341883) (lf 1062947929088426016) (lf 8523341883) (lf 8523341883)) (node (lf 13134604257418583777378) (lf 8781587012478017601562) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3178785))) (node (node (node (lf 10134560903) (lf 3211631) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 7379535384781250838556) (lf 1384489) (lf 1384489)) (node (lf 8043744303020015894674) (lf 93467615510536) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 201219084509230) (lf 1044928579018129450) (lf 201219084509230) (lf 201219084509230))) (node (node (lf 86321931657363) (lf 1026927928967725100) (lf 86321931657363) (lf 86321931657363)) (node (lf 61027123585039) (lf 8486511174787770613804) (lf 61027123585039) (lf 61027123585039)) (node (lf 136903762043033) (lf 140746884644876) (lf 136903762043033) (lf 136903762043033)) (node (lf 991351) (lf 127558247841886) (lf 991351) (lf 991351))) (node (node (lf 1286173) (lf 92369177608216) (lf 1286173) (lf 1286173)) (node (lf 8120639513) (lf 9298276029010826690656) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329681) (lf 130851816718356) (lf 70925010329681) (lf 70925010329681)) (lf 70926620958785)) (node (node (lf 53328528793629) (lf 125357748158536) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197744801) (lf 127555362160700) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029808136231) (lf 122056528871456) (lf 61029808136231) (lf 61029808136231)) (lf 3244331))) (node (node (node (lf 9740205152083657170948) (lf 3539327) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12416524425) (lf 9297969753449839362088) (lf 12416524425) (lf 12416524425)) (node (lf 1098999269653364884) (lf 129751499767816) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1958097) (lf 8707800044979138199594) (lf 1958097) (lf 1958097))) (node (node (lf 14429642899) (lf 1135014320561684532) (lf 14429642899) (lf 14429642899)) (node (lf 1581225) (lf 9371981913024715604014) (lf 1581225) (lf 1581225)) (node (lf 16846135515) (lf 8707556835206096961550) (lf 16846135515) (lf 16846135515)) (node (lf 9187586568371679461560) (lf 8781641079862801956934) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 51131384602653) (lf 109961632350236) (lf 51131384602653) (lf 51131384602653)) (node (lf 105015911211163) (lf 806234502648332300) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025212065) (lf 8707854076080038838292) (lf 123710025212065) (lf 123710025212065)) (lf 3318163)) (node (node (lf 123705863954585) (lf 136354877866086) (lf 123705863954585) (lf 123705863954585)) (node (lf 1035937878814244998) (lf 15839158380) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273269289) (lf 8781587015776552484896) (lf 57731273269289) (lf 57731273269289)) (lf 3522875)))) (node (node (node (node (lf 1335431) (lf 3293521) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 8412526029114077249560) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107668971721) (lf 1062971569863491678) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835899561) (lf 11006345252) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1171471) (lf 16913031292) (lf 1171471) (lf 1171471)) (node (lf 8633913990596238000266) (lf 9372080988917983051816) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48934106603593) (lf 78074720927756) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023635) (lf 990900775847247932) (lf 2023635) (lf 2023635))) (node (node (lf 101715094446217) (lf 1117002671837872200) (lf 101715094446217) (lf 101715094446217)) (node (lf 828761849185206420) (lf 9298167921729048674362) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1135030266232520916) (lf 9445795893325266255886) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224653533) (lf 8781641089758406606936) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1302559) (lf 126455380754476) (lf 1302559) (lf 1302559)) (node (lf 35738221912093) (lf 12013649934) (lf 35738221912093) (lf 35738221912093)) (node (lf 9445746396616225063072) (lf 108861986488346) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3195157))) (node (node (node (lf 9463472261) (lf 3342687) (lf 9463472261) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 8486511163792654336024) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 663565) (lf 8707529810309797806088) (lf 663565) (lf 663565)) (node (lf 8389501029) (lf 8781587017975575740452) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161191059) (lf 878307491728326696) (lf 14161191059) (lf 14161191059)) (node (lf 15906218155) (lf 9297996777246626889772) (lf 15906218155) (lf 15906218155)) (node (lf 66526963769369) (lf 93467883945996) (lf 66526963769369) (lf 66526963769369)) (node (lf 7852564565) (lf 140751448047696) (lf 7852564565) (lf 7852564565))) (node (node (lf 1270046982769180699) (lf 1035953271707844708) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 2023615) (lf 9150620998433449492552) (lf 2023615) (lf 2023615)) (node (lf 1008928926708973726) (lf 7674611227969055965204) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 9445881518900173848766)) (node (node (lf 105014032031887) (lf 125356808634426) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325087) (lf 16577232932) (lf 12819325087) (lf 12819325087)) (node (lf 134706081112293) (lf 7674584212968361459744) (lf 134706081112293) (lf 134706081112293)) (lf 3326241))) (node (node (node (lf 11208351879) (lf 3309935) (lf 11208351879) (lf 11208351879)) (node (lf 10920724715757726105608) (lf 9371954882630858309662) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12544200349672429731860) (lf 8781415865796572561416) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16040911023) (lf 114360618450986) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136348821) (lf 878307492130979886) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 8486529189186280128556) (lf 16040452267) (lf 16040452267)) (node (lf 136903762026697) (lf 9445624755439914237964) (lf 136903762026697) (lf 136903762026697)) (node (lf 2040055) (lf 129757942218856) (lf 2040055) (lf 2040055))) (node (node (lf 51129505521691) (lf 102264782405656) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622837) (lf 9298276031209849946212) (lf 16711622837) (lf 16711622837)) (node (lf 70925010313305) (lf 8191246162823429537812) (lf 70925010313305) (lf 70925010313305)) (lf 141304359002361)) (node (node (lf 35736342732825) (lf 139651399532616) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027620231119008) (lf 13959299123) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 131407143297191) (lf 140748226822176) (lf 131407143297191) (lf 131407143297191)) (lf 3457325))) (node (node (node (lf 900803497552822404) (lf 13087506460) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1400875) (lf 8265006128515753967656) (lf 1400875) (lf 1400875)) (node (lf 52232641470535) (lf 7969885227341442498568) (lf 52232641470535) (lf 52232641470535)) (node (lf 1941713) (lf 8560280135584721895466) (lf 1941713) (lf 1941713))) (node (node (lf 1253401) (lf 1008913531397734458) (lf 1253401) (lf 1253401)) (node (lf 417827) (lf 9297996781644673400884) (lf 417827) (lf 417827)) (node (lf 14967070875) (lf 8707628892800135020558) (lf 14967070875) (lf 14967070875)) (node (lf 16980599019) (lf 8781695123058330501190) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 126454307012636) (lf 51131384569869) (lf 51131384569869)) (node (lf 1126004372998078618) (lf 9395658764) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345490641) (lf 9445777882225291624468) (lf 141302345490641) (lf 141302345490641)) (lf 3227913)) (node (node (lf 864779649745649816) (lf 139654620758136) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 48933703852103) (lf 17181335680) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500509225) (lf 8560280130087163756576) (lf 66527500509225) (lf 66527500509225)) (lf 3309885))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 1008911880453062808) (lf 8264898033328603856920) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 57729259986953) (lf 999913478498795600) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257893) (lf 8707863089876363362336) (lf 15638257893) (lf 15638257893))) (node (node (lf 1155211) (lf 13087703092) (lf 1155211) (lf 1155211)) (node (lf 1342104577880981547) (lf 8486403086197690269736) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 122610110881943) (lf 8781587002582412951560) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153052362330144976) (lf 8781713122063677227050) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 48930482233353) (lf 954870336271843392) (lf 48930482233353) (lf 48930482233353)) (node (lf 1466515) (lf 8486511179185817124916) (lf 1466515) (lf 1466515)) (node (lf 53332555767837) (lf 120955809267726) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816699) (lf 8117540284307098763344) (lf 17114816699) (lf 17114816699))) (node (node (lf 86322065875085) (lf 105564391079976) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222026781) (lf 1112497969007476748) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890961569) (lf 8117288053041151606810) (lf 123709890961569) (lf 123709890961569)) (lf 3195149))) (node (node (node (lf 1335443) (lf 3539287) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 8265042148516679974936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 972891882211819656) (lf 1153051258992459884) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040960235) (lf 118758262374436) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206178758790) (lf 1008913529116033048) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 59926403964965) (lf 6862999537914772619308) (lf 59926403964965) (lf 59926403964965)) (node (lf 53332287348761) (lf 8117234002149041668108) (lf 53332287348761) (lf 53332287348761)) (node (lf 1859795) (lf 120959567364166) (lf 1859795) (lf 1859795))) (node (node (lf 119309428007049) (lf 1117009268907638868) (lf 119309428007049) (lf 119309428007049)) (node (lf 93696104730989123072213014) (lf 9298167925027583557696) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1826911) (lf 7674539170375017906196) (lf 1826911) (lf 1826911)) (node (lf 1153060609606910172) (lf 8781650099156684619868) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 52228882915343) (lf 125356003328046) (lf 52228882915343) (lf 52228882915343)) (node (lf 95507501207548606221221916) (lf 1071955127537877012) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15504007331) (lf 127553684439066) (lf 15504007331) (lf 15504007331)) (lf 3162395))) (node (node (node (lf 11074183301) (lf 3408231) (lf 11074183301) (lf 11074183301)) (node (lf 6912598055) (lf 6641602571436743295004) (lf 6912598055) (lf 6912598055)) (node (lf 184724396580936) (lf 8781343808202534502408) (lf 184724396580936) (lf 184724396580936)) (node (lf 15906676909) (lf 8707854084876131860516) (lf 15906676909) (lf 15906676909))) (node (node (lf 29139004497941) (lf 1116999921246863400) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218149) (lf 7896107278036934131756) (lf 15906218149) (lf 15906218149)) (node (lf 136903762043093) (lf 114358605185036) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712114357) (lf 130856380121176) (lf 16712114357) (lf 16712114357))) (node (node (lf 120409073885339) (lf 1135033563021803622) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362543157) (lf 9150593984532266614870) (lf 4362543157) (lf 4362543157)) (node (lf 53332690051161) (lf 108861583835156) (lf 53332690051161) (lf 53332690051161)) (lf 70927023841345)) (node (node (lf 7010483411371519295630) (lf 125357211287616) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1581121) (lf 16577282090) (lf 1581121) (lf 1581121)) (node (lf 1062977070778040484) (lf 8560054950105794822176) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3309861))) (node (node (node (lf 22541666164743) (lf 3408249) (lf 22541666164743) (lf 22541666164743)) (node (lf 92919941079177) (lf 9150359772062875484200) (lf 92919941079177) (lf 92919941079177)) (node (lf 121510330785941) (lf 1062924286098374664) (lf 121510330785941) (lf 121510330785941)) (node (lf 17248936173) (lf 129753781469226) (lf 17248936173) (lf 17248936173))) (node (node (lf 7822230220957683957892) (lf 1135014320159031342) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11745468585) (lf 9372080991117006307372) (lf 11745468585) (lf 11745468585)) (node (lf 136904298930329) (lf 9445732841830971326476) (lf 136904298930329) (lf 136904298930329)) (node (lf 70926621024345) (lf 140753461313646) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 51129237069837) (lf 86871887822876) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622809) (lf 891811141637423112) (lf 16711622809) (lf 16711622809)) (node (lf 70925010280529) (lf 8781587009179482718228) (lf 70925010280529) (lf 70925010280529)) (lf 17249050817)) (node (node (lf 87046201075363972919820312) (lf 136354475212896) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 56630687899719) (lf 16577658968) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870067985174806694) (lf 8707755003485306273824) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522869)))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 7084324427007554584600) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745161) (lf 999920075568562268) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257833) (lf 9445777888822361391136) (lf 15638257833) (lf 15638257833))) (node (node (lf 1155085) (lf 14362894422) (lf 1155085) (lf 1155085)) (node (lf 102815948431523) (lf 9298167911833444024360) (lf 102815948431523) (lf 102815948431523)) (node (lf 9076798002144061571270) (lf 8560280116893024223240) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023669) (lf 14496235580) (lf 2023669) (lf 2023669))) (node (node (lf 119307280507029) (lf 1035935129564659776) (lf 119307280507029) (lf 119307280507029)) (node (lf 93091568025198314593337380) (lf 9371972909123995729972) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103053766869) (lf 130851414065166) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926889607277) (lf 8707863116264642429008) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 121506840682645) (lf 126455112319016) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860085) (lf 1044933529236733964) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345441489) (lf 8707601877799440515098) (lf 141302345441489) (lf 141302345441489)) (lf 3162383))) (node (node (node (lf 1089541) (lf 3244381) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 7896161310237346398232) (lf 99517413499043) (lf 99517413499043)) (node (lf 1044953874766045320) (lf 5682236760618164142088) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16040943843) (lf 129753378816036) (lf 16040943843) (lf 16040943843))) (node (node (lf 783713206178758790) (lf 878307490923020316) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 33538124849165) (lf 8412526040109193527340) (lf 33538124849165) (lf 33538124849165)) (node (lf 53332287332425) (lf 87970325725196) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007157) (lf 140750776959046) (lf 2007157) (lf 2007157))) (node (node (lf 7969822186296669536392) (lf 1135024766928781398) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1515671) (lf 8265105225299742343240) (lf 1515671) (lf 1515671)) (node (lf 1576329145255452702) (lf 8117288049742616723476) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 115457138711704186634747966) (lf 9445777921807710224476) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 122606352326811) (lf 105565196386356) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592315) (lf 1112519960179884058) (lf 4362592315) (lf 4362592315)) (node (lf 59930162520101) (lf 7969930273233320935450) (lf 59930162520101) (lf 59930162520101)) (lf 3293467))) (node (node (node (lf 1543626759) (lf 3309929) (lf 1543626759) (lf 1543626759)) (node (lf 11745419399) (lf 6862999529118679597084) (lf 11745419399) (lf 11745419399)) (node (lf 14430150867) (lf 8117306057544056471560) (lf 14430150867) (lf 14430150867)) (node (lf 69826438291503) (lf 11408998442) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83418980732527781374738436) (lf 878307491996762156) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 61027123585067) (lf 9298059827641410191404) (lf 61027123585067) (lf 61027123585067)) (node (lf 123709622509721) (lf 127552744914956) (lf 123709622509721) (lf 123709622509721)) (node (lf 16443547861) (lf 129757136912476) (lf 16443547861) (lf 16443547861))) (node (node (lf 8043618172539944263818) (lf 1144052856904466556) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120705081) (lf 9150621011627589025888) (lf 8120705081) (lf 8120705081)) (node (lf 53332690018385) (lf 122055723565076) (lf 53332690018385) (lf 53332690018385)) (lf 70926889590881)) (node (node (lf 8191210140627843072142) (lf 139650862661696) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11806492703664705568800) (lf 1071955129014272042) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 114359947362336) (lf 1892455) (lf 1892455)) (lf 3522857))) (node (node (node (lf 9740205152082650513412) (lf 3219847) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15637749925) (lf 6862999535715749363752) (lf 15637749925) (lf 15637749925)) (node (lf 1098999269854716114) (lf 120955406614536) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1958121) (lf 8117459198623085019178) (lf 1958121) (lf 1958121))) (node (node (lf 10268893319) (lf 1008913530995081268) (lf 10268893319) (lf 10268893319)) (node (lf 1581231) (lf 8486367060699206123566) (lf 1581231) (lf 1581231)) (node (lf 9150593986187708924056) (lf 81373390077966) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 9445854497302812360920) (lf 8781587036667273412678) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 51129505521685) (lf 98966515908636) (lf 51129505521685) (lf 51129505521685)) (node (lf 33539064422427) (lf 1153019920025387016) (lf 33539064422427) (lf 33539064422427)) (node (lf 123710025212121) (lf 8707836061681529323540) (lf 123710025212121) (lf 123710025212121)) (lf 3162371)) (node (node (lf 106113677910173) (lf 136354743648356) (lf 106113677910173) (lf 106113677910173)) (node (lf 127008023060679) (lf 15570722920) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498665) (lf 8191291205416773091360) (lf 57731273498665) (lf 57731273498665)) (lf 3522871)))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 9297933715856727310360) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107668906183) (lf 1153057309057876060) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241481) (lf 765702100633337892) (lf 15638241481) (lf 15638241481))) (node (node (lf 94567463469188) (lf 15436636262) (lf 94567463469188) (lf 94567463469188)) (node (lf 6862972516324592599178) (lf 9150620980841263448104) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9076798001593970114710) (lf 9445732839631948070920) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007219) (lf 15838576700) (lf 2007219) (lf 2007219))) (node (node (lf 88520954912905) (lf 1008916280780783688) (lf 88520954912905) (lf 88520954912905)) (node (lf 134702591025317) (lf 7822320309438543102010) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709890928797) (lf 8560226076996030562318) (lf 123709890928797) (lf 123709890928797)) (node (lf 68726792364093) (lf 9445804936808404729936) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117288054694580748428) (lf 102266124582956) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738221977645) (lf 1112519959240359948) (lf 35738221977645) (lf 35738221977645)) (node (lf 9445746397716005191840) (lf 8560054946807259938842) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3293455))) (node (node (node (lf 1409392645) (lf 3277151) (lf 1409392645) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 8265105198911463276568) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128657491771530) (lf 81372987424776) (lf 128657491771530) (lf 128657491771530)) (node (lf 16846250155) (lf 8191246171619522560036) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570207763) (lf 1116999920575774750) (lf 5570207763) (lf 5570207763)) (node (lf 11068532865973856059404) (lf 9371756731943835041836) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 66526426865689) (lf 738667308729532428) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121131061) (lf 127557308317776) (lf 8121131061) (lf 8121131061))) (node (node (lf 32437673631771) (lf 1117015865977405536) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466519) (lf 9150593976835685220424) (lf 1466519) (lf 1466519)) (node (lf 122610245099679) (lf 8191093040436098662420) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881521099734106334) (lf 8781695136252470034526) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122606352326799) (lf 136351522422836) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953575611) (lf 1112518861070893088) (lf 12953575611) (lf 12953575611)) (node (lf 13134604255219359170596) (lf 8560262112390119358490) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3211553))) (node (node (node (lf 11208302727) (lf 3244399) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 7896107269240841109532) (lf 22542605918217) (lf 22542605918217)) (node (lf 1744981) (lf 7674611221371986198536) (lf 1744981) (lf 1744981)) (node (lf 1648386740300070958) (lf 1062942977796046890) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 86321931657349) (lf 1035935128222482476) (lf 86321931657349) (lf 86321931657349)) (node (lf 11745452199) (lf 9150593961442522431532) (lf 11745452199) (lf 11745452199)) (node (lf 123709622493385) (lf 7969885229540465754124) (lf 123709622493385) (lf 123709622493385)) (node (lf 1040503) (lf 129757271130206) (lf 1040503) (lf 1040503))) (node (node (lf 18143888236565) (lf 94568200896536) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526453) (lf 9372063005305799114848) (lf 12953526453) (lf 12953526453)) (node (lf 53332689952801) (lf 140747421515796) (lf 53332689952801) (lf 53332689952801)) (lf 14167680482238421467232)) (node (node (lf 35736342749209) (lf 126457259802696) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953526433) (lf 130853897093180) (lf 12953526433) (lf 12953526433)) (node (lf 108203214782563847118798886) (lf 127554087092256) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260715))) (node (node (node (lf 110512261111941) (lf 3178881) (lf 110512261111941) (lf 110512261111941)) (node (lf 15637881001) (lf 7084387486198430908456) (lf 15637881001) (lf 15637881001)) (node (lf 1098999269854716052) (lf 130851011411976) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 17248919785) (lf 8781587021274110623786) (lf 17248919785) (lf 17248919785))) (node (node (lf 10671546503) (lf 1144021519816441908) (lf 10671546503) (lf 10671546503)) (node (lf 105564794618024) (lf 9298276001523035996206) (lf 105564794618024) (lf 105564794618024)) (node (lf 14832853147) (lf 87970459942926) (lf 14832853147) (lf 14832853147)) (node (lf 9445854497302006923448) (lf 9445723866517553774662) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 33537050976269) (lf 116558702215196) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001260044443) (lf 806237801183264780) (lf 138001260044443) (lf 138001260044443)) (node (lf 123710025179345) (lf 8781641052375011262484) (lf 123710025179345) (lf 123710025179345)) (lf 3547567)) (node (node (lf 106113677893785) (lf 138553901154406) (lf 106113677893785) (lf 106113677893785)) (node (lf 8486466154191170060422) (lf 16577822828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 8117540257918819696672) (lf 66527500738633) (lf 66527500738633)) (lf 3178813)))) (node (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 7379535382582227583000) (lf 55528894308389) (lf 55528894308389)) (node (lf 119311039013001) (lf 1062977067421630568) (lf 119311039013001) (lf 119311039013001)) (node (lf 16712016073) (lf 990882084149493796) (lf 16712016073) (lf 16712016073))) (node (node (lf 148436083138566) (lf 17047249022) (lf 148436083138566) (lf 148436083138566)) (node (lf 8633913991695749628042) (lf 7084333445201925619756) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 66526426882133) (lf 8190993956846249820172) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023603) (lf 1044956066809086012) (lf 2023603) (lf 2023603))) (node (node (lf 119307280490633) (lf 1135017070347386952) (lf 119307280490633) (lf 119307280490633)) (node (lf 1098979476296319140) (lf 9298185936127558189114) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1008927827197329564) (lf 5903651739295679725588) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139104664527069) (lf 8707908156658962727000) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18144022454287) (lf 136350985551916) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311917) (lf 936847138313863182) (lf 68723839311917) (lf 68723839311917)) (node (lf 6913040483) (lf 114359544709146) (lf 6913040483) (lf 6913040483)) (lf 3227925))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 9150593950447406153752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 893021) (lf 84671522357256) (lf 893021) (lf 893021)) (node (lf 1639378441399468076) (lf 9445669804630327558180) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 10403111059) (lf 900827139132686376) (lf 10403111059) (lf 10403111059)) (node (lf 95119232770189) (lf 8265006130714777223212) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426767385) (lf 7305676342096147333132) (lf 66526426767385) (lf 66526426767385)) (node (lf 7852564533) (lf 120960775323736) (lf 7852564533) (lf 7852564533))) (node (node (lf 1270046982634954770) (lf 1117018065000661092) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1368215) (lf 8265105231896812109908) (lf 1368215) (lf 1368215)) (node (lf 1144037465621479582) (lf 8560054943508725055508) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 9408965512754617893054)) (node (node (lf 122606218076303) (lf 136351925076026) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325179) (lf 936847139790258212) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132901) (lf 8117306070738196004896) (lf 130307766132901) (lf 130307766132901)) (lf 3178789))) (node (node (node (lf 13355835527) (lf 3342703) (lf 13355835527) (lf 13355835527)) (node (lf 10920940896786378440740) (lf 9150620975343705309214) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 102762974726248130400632852) (lf 9445498652451324379144) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718383) (lf 118758665027626) (lf 17114718383) (lf 17114718383))) (node (node (lf 6641530511650192507012) (lf 1008913530592428078) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745419407) (lf 9150611975841031946284) (lf 11745419407) (lf 11745419407)) (node (lf 119311307448473) (lf 8117540246923703418892) (lf 119311307448473) (lf 119311307448473)) (node (lf 2089207) (lf 130857453863016) (lf 2089207) (lf 2089207))) (node (node (lf 15944730714125) (lf 109961363914776) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526425) (lf 9372063007504822370404) (lf 12953526425) (lf 12953526425)) (node (lf 53332555800609) (lf 7969930269934786052116) (lf 53332555800609) (lf 53332555800609)) (lf 17249067261)) (node (node (lf 53330676293661) (lf 138552693194836) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630403) (lf 13960110160) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266394310) (lf 7674737335355692335136) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375413))) (node (node (node (lf 900812293645844612) (lf 13087522846) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 32438747504683) (lf 8412580081105698816040) (lf 32438747504683) (lf 32438747504683)) (node (lf 103367511432038939215151126) (lf 7969930263337716285448) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248886993) (lf 9445723851124390985770) (lf 17248886993) (lf 17248886993))) (node (node (lf 18143619768329) (lf 1116999922454822970) (lf 18143619768329) (lf 18143619768329)) (node (lf 417811) (lf 8265006135112823734324) (lf 417811) (lf 417811)) (node (lf 14698569883) (lf 9529950222) (lf 14698569883) (lf 14698569883)) (node (lf 16980599003) (lf 9445777909713082318918) (lf 16980599003) (lf 16980599003))) (node (node (lf 85835946946058649289785356) (lf 136349911810076) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1126002723126591642) (lf 12013633548) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025113761) (lf 8781713109969049321492) (lf 123710025113761) (lf 123710025113761)) (lf 3260681)) (node (node (lf 1008894837821505688) (lf 139654889193596) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 57729796874311) (lf 17181892736) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196222757368004680) (lf 8707854082677108604960) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3326269))))))
set_option maxRecDepth 524288 in
private def p27990 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x416608b904704ea09a47f4905903f9029e04481ab0e52080c00d80bf07a60f5c053905d85be0d1242ec83b10b9416e3968654a0b33fa404483d305d60d1402d80a69fff045c7ff505787ae0152829c0470475015602a805706893ffe82980e09ff302347ff47cb810e3fe21a8cff100da0d443e55055806604140365053803601ea827c087032200f404a478390021e0a7adc123010b09e4041c083001e02123f5c08d0c660b7414c468d809a413a120c3270d1a3d6c3f542398482005411c44f389e61ab23f7cf6f0f5d1eee19388070fdd1ea643787a88eff1dfc3dd501f8c6a407a54ec08909fa06fc54e478790de1e1a828c3e1086d413e083840500d9413674887111d353ff60458ffc87630c0c1d8504b921624543a48910a09313c428f4a9d829a006c0544a9b8e0a0de2547ca9b151e1d2454e504780a6411601f807a86fb0c0c1de837ca087041c03650418e2a27324e2c9cf138a1d244e544938dc6113c2628492a07f0c0c1be503d8dc6124a81dc7130e2e380a81cc56f08d6147a431c8630d1940de02181870176039a81ac01d04751dfe42d877ea06703b47f550318892270a817c553020e07923cec77b00eb21bc3ce407380ea00040394fd18dc63f42816c53b0dc603e4249479f90ca1e7a815c3e30c6a10da3d3c7a710da1ed2814c05301553f7e2788fdea04f014c01e807e8f7b20043de48218c6218bc35647a58f4a2082812c0b50199408e0c7851ea043162c225501f842a0a7a80ec513086d406e380837aa03310dc80bc3e30d594056319843694f7083c11b47f990de1fe253aca7b070629d2809c11700f91fee42d87faa0230074055500f90b61eea806c0891ff6003c054500b89e214fa804c4f10e6615cc29f50078d961c8a800c0872001401604580bb0e51400e044900180a602a27ffc633053d3ff605d84fd02993fee0448ff9832202527fbc6e30dbe150a7fac6e30dbe14ea7f9c3350d5217827f8c03100dd1eb642d87ac9fdf32bc2b48cc887b316c471343d587aa0f641a2409b860e0c1401640218042004c04d4fed8c5a10da7f5c07f00fa0d8c0964fe9836206d41a24fe7886a14f232cc659086d3ea607a84908e771b7c1df8fa886f31b7c39d431f8e021c8a117c30306420c7c1bc8047045e02ec0164fe5860203641ad83209fbb0c0c7ee4fe3813e1e3e036878f10da1de27f0c32f065607427efc5750a413f761de83789fb71b7427184768efb21943be46f78dba0d8430f86f69fb31b7437b485190de21427ebc32f0656071a7eac6dd06ca1bc27e9c1a702751f6641d87d9050d11de31284769fa303e422784929f9f01441f6809f1f9b203443287929f97027c003813a90e7047c03e47f190e61fc27e4c60f04953f1e0d38d848497092c2f140118042004408d80e09f8b34ac65281591a49347e36e83651a3d3f0e36e861d0de13f0636e8d1e9f7f121429e4fbd88c61ab27ddc6211f591fa636e83650d821fa27dcc6dd06ca1fa631086f08f97097c19387e90f951f9e0bd8cac8eef1ddc3f3431185f20c427dbc6df0df61cda7dac87110413ece1dc83dc84c70d4c36a82628f9b21843e64d458c921c9a191c3010645098e13186eb1a471f344308868839b0f140e341c983920cec0e64ca982c632a20b3cd2302ce3512402c77710093ec62c1851c9f5f1bec3914fad8dba1b1c1ae86f08f4b21c43d24fab8b42178a3f0c8710fc13ea6383873a9f4f094432e85e49a3f1b04378417382e6347a697c16702b234ba7d2c3030dbe1c1c3564fa386020c7a1b9c2fb06e53e861f38c689f3f110c63a4f9d8df61ce27cdc62d15053e662c3811b1f2f063c1034a83811a083c14c412f86c603c409747a190b61e82540c44f08e51ca627b814c863b0c0418e47278e521a4439345cd86061c041bf45c78dba1b0c51745a786060de2126c6e1049a169c2f041338b8e1a4c2e6412b82660cbc0954a7d950629f43a48a809f2b0d8c098833f04f53e4e195833904f53e4636785c29f1f01147bc4f8d826204bc0c6c18d1f17021c02180949f1304c40dc8344909f12141f947758eea213a04bc0870596011404b4f878086064c04a4f8586c21bda503ca8d0dba281c7c08a8c87eb0f7c1fa4f838dba11de1b286f688e311c434a84769467092c2f24a2f86ca1bd224dca2f146628e424d8a3e9f030d9c37b4a2f896228dc24f8a30896312942588a2e815702240554f7f84a216842f04f7d8d861bba7bdc089015202ac03f807d01f20f041b183ce9ec3101c7b04f79810e025a3e8c86d0fa13dde16280969eeb067c7b9c051013d33862218ce09ee300d412d806e9edf1dd43ec4f6d822e037a3e3c83b0f8d3dae7a382848fa721bc3e94f69809602827b3c0a11e8f3d1c3e94f6589fa10da7b1c023002a0aec04b4f61809a01ba7afc023002a0b0c04b4f5d84f201fa7adc87110c53d663df880990da20223f4c8730fd13d5e136807e9eab04040f24f5380a202827a8c27300fd2b2e2e88aca81af0f1437d80d69e9f21b43c74f4d82220d127a5c86d0f4d3d263d48f4790de1e423e1c7890ec321943e140d78dbe14d43b0873a81ab035406b802c879f1b84125834487630efc383837c83b70ec40ed83ce9e8b09442f34f43849617827a0c34705f208841cb830e9e7f03c42484f3d80c20fe279dc34707060f2a2ebc59f0bad) (q (ReplayFast.packedGroup 6 0x419a8b3c18b012945961648f788eff1dfc0f2516385a241f28b0c1a50a9a44528afc2bb1ef13dae168820b054e3dac7a9515d809a00cc2039045212643ca8adc65322b321743cb51578066012c87987791e9e442a8aac55308f642ee3d490baa06740cc03e5153833e3cea88bc04b222d45463f687aaa10301440cf800d2101451e029905d10ca451a8a7c56f0a39453612a8222a29706ec0de886522930d148a3c11d208d451607c8494a287049c08a8344a28313c42b7851f0a4211a423190198e32436480c513f82b206842968833106a1ea43f6813b000e0faa82ec0a920ba02aa89ec35b064144ee1dd837aa273119c86c5137823e109289ac0531fe544ce0e181c5068941761e0905ca26301040298f56a25f0624896c0bb02a141be346804d08f641ba895c1510e120dea894c4f10a39449e05e848b08a9449619581caa247068409d512182a206f4403511f877e1c1c1bd47a78f4e0792842c19f210a04ea88ec01d0479441622c9104a2370b4486791199e8e028a88bc1a50aa64456883911383ca4446807879490e30624438510f80c60d12886c12b12a1442e0cf809ea21302d40675107834a027a882c103019d440e05d803f08d6047c07051018902115287fc20f057208ea87ec2d1014543ee38f846d0a453d96313808b1ec943e612d8f60a1ef041c87ac04b00d943ce080806ca1e300f404a42cb8596011404950ef85920262876c7a10f1543ae363835d0de543a623d90da9663174459850e785ae0a62872c1a70145438e06f86d301c14386380837ca1bf06dc80150dd8b1a148286dc5d107d1436631586290d59435e06f80e10da63e8a86ac6d10645434e05a815f1fa5434611b823b0b820c82867c2a520cd433623d83eaa0cf082c83350cb89e61ab43158436a0a7009c11d40e9a0a60c82071c0e90026038a864c62d057a0a62861c5c10b76430a863c4ff0d59414638f871909e6414435650c5835641a2861c4f30a42147c38c8fbca183057c84150bf834e027a85ecf6f0f4542ee419852ca0cb067483250b980120fb285bc05303da06d40d890b590ca01ea859c7af1ede0a1239fc3bf0e0e1cfa858c5a10bc142be1668f68a15b0b447b450ab80be42a616d80aaa14f02a402d8344a14719e48514317862e0da2852c2db0c393d360908f4ca147172432550a18ee61eac09c509f841e0a7284ec3bb207d426e2969099906e203a10ac2150d59425e301821d0bfd425622b80cea12720243bc5091808a0b14049508f80b201f2399c7330a75423605a81630275422e385837ca11303cc07b802ca10f3d3c04f50858f5a1e5404f5083816a04ea840c791013d41fe0d6815106f6201c35186910a42148c2c38472a0fb3dac0525077857641dc00a8092a0f7006c03e507984160a1283bc2bb0fd541d602c802ca0e712141f8507186d60a72837c77910120faa836c123010541ae02a807aa0d306047c4506785a20a12832c2cd015d21d6106802c8feb1fd443a505f808e417a82bc0b5027d41162e883eca0570fb480fc653203721744084ff3808209b403d4f89817605327bdc3d320ad3dde08b90449eb70b8c0554f3b8096027a085c10b02320d12697c2e3015921e602f80ae90e302ec070486f84e60202436c1a71fa6001c04f45d98bb20fd2432c26904ea0d12431c05f015121867a780a086a300c41a8485b81da3e22426c0531ef520fe2118f5a8e5f02347f646eb82be34ba36dc0871eed12c625e84b08baf1b642eb447f8db611fa374c6d50dd11b5e36a86ea861f1b5c39742f985f20c3a189c2f906250ebe1d78f3a900f0c0c80d4801811a40aa3fac8070fe91f3e40387ce8fff20043ff47db90021f6a3e4c8010f911ec640087b08f3320043cc400d90de00323e0c86f0f811ece41f87b29087218442147dd90c21f72420c87110c520ee43888408fe721c43f94831907621e23fec83b0ff920b642d882c8ee721943b9482b90ca2132406c86510551fb6432880c8edf21b43b7477190da20c2193c7ed064d00363b8800c8ee71dcc006476f8ede00323b4c18301291bde3b486f688ef1b7423b424b8dc2092a7e4c6e11f913ea62298fa89f3b1b7c7ce4fc386ca3f0a7d3c6e11f4d3eae3708faa8e53022c3944f818dba3e027bec6dd1ef93e1636e8f84945f1b745174f7f8dc23dfa519c6e11465053e045814e8297022c0a54151811605420a9c08b02a50a76046829c852f023414b43f987be0fe21f8c3df07e102be04480ae9e7b0f7c79e47378dbe1cda1c0c30307010dfe181837e8e7f1b7c39f47398dbe1ce21bdc30306f50a6e046829a853f023414f4299811a0a620a6c08b029911561f084548133021c04c4093810e024a37ac6dd0de91bc636e86f08ddf1b74377473d8dbe1cf2061c30701851bce36e86f286430c0419045e38dc2178a7a2c6e11e89179e37085e68bbf1b842ef4f418d7e3d027a1c6e11e85178637085e08bcb1b842f243f787be0fda1f9c3df07e516ae1f185aa842f0c1410b40ad811202b2054c0890151025604380949e7f1b8c79f448f8dc6123a24bc6e3092d12463718490892b1b8c24a4f9b811a407a34fc69f1fe51fa63b187e88c3b0b047cd45c78c3a171a7c3c0871f0d418e32a88598a5e216441bc85b106d0a3e0458027051e0542830c2b91505417e1a28119062a037a279c4f509e5) (ReplayFast.packedGroup 6 0x1cb40d2927b8f2a49e641b852e9fe33b8c0188ab9033e36a40ce8ff10ef23d3c88390ad1dae399c27e903102a6009c14b503189fa3b941bb8e970a7e0f248184f61809a101c7b09093208949de2a4854b1d721a14772426980a609d41348fe9015d49d63d78f6f051149ce0c590f0835310e476740bf817e06a40a6527186b20c72937c267041a08da936c0b9021a03922ddc5c10b761ab2935c6e51f5a180c2ff82550b5a08e2831c0a9015606741669062a4d3207440a885d0ee214bc295819d08f202bc1fc82cd24cf173c32b526585a21e3a931c1a51571498601e915ea4bf048c102509f8582427a92ec2db24b73de400780aaa30747bc0289183102549662bb844aa4af107c01e8b3923d149560ae813aa34705c404842839e961f4409e8283033a468a900c8091e9e01448f6809f08f24802929c58324a31044225524f809a0fb2926c5710895492e107829687ab02a4102805b00ba0f527f5c07d07e603c47f551b981fa081a8ccc1b710c545ae1508f78944f13c42b991988d1314cc513446189e21cba22ec4610d121172374c34b0dd1129e25381cea21f01848874371831646e2120c3710481348e2b3844688bf097c69186d6889b113422f431384be45ac1895249a42e3ae2923cec518ea102c75c524587be10da501c30d1405490e0098728a4833a5c6ec816d1aa548fe02f83f2a47b03c481e523b809a433291cc2391c5d48de1de837aa46b067c09c511da23a01ea919c10312c148c60d38f3aa45f05dc916c2af012148ae0c88098a45314543658720a44f14d4912c3c50e79488e67c8d0d0b62342a7d5c0790c4610b2525c041003a015c02c8fab04750e7624c849109350e461ce83a307222be2524ca49210e291c1c18a4aa10f29241c3838d15512af615a8abc9573012c843806e954f10f45ef4a4994922a9c1cc8ab89c2f0acc1568e16957b0aa41578e1a956b488c5618ab507062af2911d22315720e3c554522387120e6c5535221881610147514ff99d4a10047584b47880a3aa23c7c04b0f1e028259bcbef081a2d92597c43b17e928fe25f8cd0947316c4667486d9e963d3c436481b8f5a206a515c30d19dd28960258051185512fe21d8cc68977083c020823c897310f475a44ad888612ae21e8eb881e703cc01644a9887a3ada253c3c1077a3fe2251c4a30952129c51384a51455129e25684a7166d12a62518b2f144a12f459944a3894612a451b84b9147112a625f84bb168d128e25184a9095628fa90fc767040d487621e8cc4a437485490cc43b242f10f466852159d72484e2218cc6a4234834635920f880e3a8a906c3ff081a31a2905ceb5034e340a904ceb7087a333a903c3ff08063ac2522c161148943962218b7e9fa7011c06f4ee98876352263ec43b1b3d31ee63e8c7b0806101c63f4c7b98fa3ba42078c7a98fb0ffc206840918f93d262d88bba9683069c6a74b3fa1ca12c67a48fd28937126c2588b3f094e12845a14b3f968212cc5a344b1896e12c42568b3ea40b110c5fa5203837e400a900c19d0a7947fe02f884ea3fb00f403e5015811a40521bbc37506ee1ce28fdc0f701da01f2819c07d00fe40cc1249142a3f300f48b251c182a247040a651f78e5a14ba3ecc7d90f5d47d60098094a3e70f1432c51f1830a1ca28f7c47b23db01441f551eb9e9a42d28f4c415089544fe23d913e823304641eb8206a3cf045c01f83d307ae435c02a80b9216947960d580a8a3c706ac801507fa0fe05328f0c04d07d5477e0808157016a033c3cd8f4f22a54776007801b010e13dc0c5843702a21ca40498521077a0a4440351db846e08ec30a8fac945f189426e8a2e8cbb197412885e08dff01a42fe84bf04c5053e27e814e8993113c264903c8dfb1bf437f8436a3b3003c00e823ea3af06d405645d9883601642ec51d58322147a8e9c63320c1474635b86d6a39f0edc81f4b3b80be02aa59cc05907e6133c03e4a898ebe0f0c32f8f9c8cb3196439c469d8d1e1a742394a8796722a2454385eb15092ce659d85f90be62ce259dcb3d0bde2cea8e6c4f1086d472e82291c98c021dd440851c78e020a7227ac2b9041e10d427b84f515060a7416c903ea38b16148cc51c38316026236dc0450db53f9e7f3853b078a1ce28b5c7cd0fc53e268b58f88a3830ef440351bf836e0812053c185014d46f6278853ca37706148dcc4f70a3d46de21a851ea36b15cc39951b38086064c04950f3806643ca8d8c1871f1146be74b91ad832243ba8d5c36b024b13dc0a84113824a044c1a25087a10e1de28d4c181035e3e228d3c1b7015146963538638a3470b3405651a1841600328cfc799103d420605a90808f931f24429519d8f06207a8cdc4f10a75466638e851ca32f082c1135195836e34ba8c9c1b70a7d46460aa8f8aa25744ac21b518f837e3ff28c6c5ad0e1a192a837c40520dd462e82e9189838602a28c3c4fb0c6e10da8c2c423010540e627881932071460e3cc9106a22f041c88b484d80b20fd442683f2a30301641ef8419109d45fe0058284a2fb0b447a9517b8f221ea409d517989e212148ba843722ef16941fc5175890a45bc2f083f8a2e7148428f86cb0dfa1ab289dc709052244ea330c4f1090a15bc1fc86610a7545c60ce8862a2df0f7c20b884ea2db02d489147078e0e0efc39c516b877a05428b4c2d11ece))) (q (q (ReplayFast.packedGroup 6 0xbcc5968650838711241fd807918ea19d477186831dba1a1403782cd05d20b6c1708e6706723aac2088ec503863eb47be86ef04721a4c717865d04b60a9453241c39dc6070c7724339a03e493a0e1c12f1bb2466476b873d0e5a15445ab412f8ad6279a03cc6751dc61a1477286831dba01bc5fa8bf7149601e416682e91faa33440978e67099e0fec20f841506723b147558d0d0dce014c801865310aa215c3e987ed10560fb41f485ff001211ec2d682851dae0a940e18e2f20ba3fcc1ad8238899f01e43418edd0cea3b8c52586851dca01bc5fa8bf70106297c3738ec5024604540938dd9159a3e9c128865d00b246048a186a120ba0fcc76b8737078234342678559034a1cb452e4acd93ae3b742fe898e94bf01bc041812f1cce01e41748fd519a21a0c76e86751dc6292c3428a5f1d8a049c56689d713ea3b747d686f10d8608e471782a514ca17ec56e4acd824637640938ee31dca3e9c32e805923021a4c35083f31dae1cdc37884cf0ab21cb45ab4a5f81063f546688edd1dc6292c24c8f8114be2cf45668fa7054a0164717804100fd297e7ea8cd11dba100c755805900fe0fd40208f7f1c5e0a9456f85fb14cd04be03c86831dba19d47718a4b0d0a3b940378bf517ee0b6c16c82d71a1a0ce404191431f023b1437389f5132227647bf812e86730b345a18edc80f31a0c76e86751dc6292c3428ee500de40a46868a5f19a201e404183fb083e10547628eab0dce0144822881110ba1dd42ff85ad1f1e0b4473386510e5a3b5c19c8e2f1603010487f433987f617fc30184490cea1a143419097043e4a0c1798339165a3eb4583874d16012cb6596874d169d0ce62ef85e50d423e6c400833909fa40fa941c6750d060bdc37b8ae52506177a7c7d0291a1a01bc33a8ee30d063b745258a5f19a201e40418b43882a3aac02883fb208a204c3cc80a094bf00f48af86db1faa399c71782a105a2419c42fc6530fb71f6c42f4a4b8b9e174475584bb882a09de02c83f480f340a468686751dc61a0c76e868500de09dc03c841f024e268c4c482d11cce12ec4ec85f90be627544eb813300820ae4525807e897726247d686f113621b0c4ea84bb043e38ba03ccee51dba3b147c086e700f237642b581f393b211244f340799dba3b9476286e71f023b8c8148d0d022201e4767858b2042105475585d100a20fb4408881310ba1e644f38edd1dca3b143738f810aa23b5c27881f3033a14f4249923d0a3a296634a86a30e4507ce75580511dba3b8c2e880a505a2399c40085df14be07cc596874d0ca109de2208ecf04ee0fec7728edd0246049c2c192591bb23b5c2ac8a5913ce17f44c54a598de2139c36189e30bf6262a2d0c5a10bbd09de1fd8ee51dba3b147c084030dce3aac02c807f00822644099812f8bf627ba03cc5051dca3b7408b81210246354c7628fd914b101be178806f1bb209dc75c86830d0a3b7477280791d9e04bc7c7928518ea3f5408b812319a2354c7628f8314b311c40bc855d0dce11645a181f914b14a161fd840f1d8a4a062c8844a9f1f04bc1fd80791d9e09dc75c86751dc61a1477286831dba01bc6ec82f505e20bb49408f8f18ea101c2078eab1d8a2cec2c892591a1a081476b819d24ee1cb4297883d0f32027a941c24d0b4a0a627c7c0791d9e0bc47c75281809202ac686804b250104be03c8ecf05e204bc940cc751f1f3f542208cd0825f04bc68680791d9e09dc75c86751dc61a0c76e806f1bb20bd41788255009611046688f791f1e026401780431c5e05540c18d531d2e36a405a830d0f3a03f40828ec50b2208140ce813b0f561fb482292511d551e76038879d01992aae37389d8825f01e476782771d7219d477186851dca1a0c76e806f1bb20bb40558b3b015a06dc0248eab033a3b5c82292770e5a49e4407407984ee3ae433a8ee30d063b74342806f1bb20bd417882ed04aa48ac2c58cd1133a01e463a8031025e08140ce8aab1d562cec55c8d0c955700c47b0412f98ea00c476e825501fa04bc9298eab0ba201341f68aa9a12601c2097cc750062162c7728edd04aa3b147c186e713b210ac59d8d0d1572279c0ce855104063b5c0c784f1025e14f203ccaa900f24082554c26d1c5e09d49158cd10b163b94103818f1d2e0c746a982af061a2aac5548aad083e11dc3aa8ab2933b0fec810427780de37641788439087a3b3c9158cd080df0bc4176806f1d72267463a92811a1a4a0c66882771dba1034942527d9aa6067c93e528588723de404c8ecf0086062c6a991571b5109de9418cd105e20bd4340826f04ee3b947178f790086354c74b831d061a0f244d7528380de12aa940d25b242d26760378eb905e2267293ec1871b5126d60cf813c933b10f47ea8cd080df0bd417882ed04aa1a0c34286751dba3b94771806f1d5628cc2e889c9133a498c63a826d1c5e04cc4f68221136a3eec4fa87550bee279422489d6a4c73d8401780311ef23342818c00f1ef13fc68148d0c9fab00f47bc406f967634347718edd00de31d4136841500b204cc1fa8f43049a1a4c2d28fd50532399c16889a3134e17dc4d4406f9dc62cec6868255009649f47f88cd11ef2004c01780431572498c0378d5322ae067476b87791b523d3c27e8153014240c493fc2d11ccd49f60258ee31dca3b741fd840f1d8a496476b91070ab2) (ReplayFast.packedGroup 6 0x3a5c920817b02c23b3c6d4922b0f9613dc0d682bb00260544403837b0a461484351869109ae11ca4e8c9c3232233424e4c9c91aa63a5c0aa818d1bb205d40ad8ecf200a36a24e4c155018a3a5c920817b02c23b3c6d492430f9526c601087288ed70b8c59d43ed80f20fb44318d2f03fa109c771876b07a615ec2c38ee50e7a3a5c76b8ecf0e4e1cb438a89fe87db07d42728863084d068e15d925c809f013c0d1809e825f0fb46ec812f00f23ae403789d30ac615b47678ee50d02485c76e89891f0e1b6c6a98e2f02663a5c920825b13aa0c344ba8c750bf226c404189d913471b1c7f243ed825e01bc4e18cd11312274c1f68d0d159a3b3c915904f0f9606441798c75005e081c101804b01fa06747f143ed80f23ae40378bf517ee0fb463a89a313923b5c0db91a7201a02b402e8ecf05c2156c0898ec4939301e475c855524ee3b9476786812456272476e49a380f23ae44d18ed70aaa49dc7728ecf07b6064410349c380f212aa4d1c1b7237e0bbc05643ed8106048c86f8ec50a9e3b5a097c0791d7201bc0978edd0cde1a044d183ed1a1926a60258f3b220e43cc0ce819f13523b5c6a98ffd1b510fb62a2844710321df440a8f4f1dc60fb463a804b013e02840ce82d11cce270c6ec910721e6067c76b8d531b5202ec27e814d1352485a4e1d2171dca0aec9158ecf14963a5a1f6c545088e20544048f4f01060fb46ec81170246354c762843d19a2413c767847108b227421f6c9c31dc6006c0248059013e02848838eab033a067c1688ed707da36a4733864f09fa054c1bb89dc934701e475c806f1346281e63a8053138701fc01e92169347281c6ec812f1dba1a0477289a313860f2474b49a38a8a01e475c8447102a202440e885d025e3b743378ee30d020bbc4d18b3b1d5601341f6864f14b92b3603c8a5f88723ae252ecee313ba489c05682cd0ca9281e03c8eb9242e01e475c84391d9e413c2c38ffb1f0e31d4762800f1aa60414503895e9497141438a872713b5281e0fa81f9015e0ba404c412f80f23ae490b854500f23ae42238815101204bc63a85e900de00f403f80831312012402c8eab208a0fb477185f30ce627644fac4e71f01272612d82c51c5d26a602590f324f9269e7338cd1130f0aa474b4899a1c611bc070484b833e36a2415c00f012504be03c8eb900de262412d8e2f0db6485a03cc6830d0a19d476e8ee51dc601e463a812f109622644158d0d05c2261c4d48ec50dce269c2bf8dd9020e27647c0895e934f3b944d38ee293533b8c7729259134f3b5c39e898b8e5a27724c3c545080e103c7558ec500be496476b88498e5a418a415c84b0a8a04bc03c8c750cea3b8c3428ee50d063b74025882b081e3b142c892591bb2212476b482b80f231d402586751dc6226417482cd025e1a143418edd00de2624050825b0f2e1e4c717885d0fda4114755860313123b9476e86530caa17cc39689d910563b5a44cc84b025e01e463a86751dc61a1477286831dba01bc4c5898705e6226468689a3134e26241688eab04b6399c3018e2f05320a5c31b83b70e7227743968ed70aee20ac5558ec4934f3b8c76e83e50ba2493c409879924c6275c8be825b0bbe399c71785a520c122667718edd167602ac755805d0ba222624c5c545080e103c7558ec51676164492c8d0d1bb23b5c0258848930f0bdc7718edd130e3aac59d8d0d1312268c12d82d11315261e17b8ee31dba0f942e8924f10261e644c38d0d131245f412d898b9cce0ae471749878156017444cc5e513ad212e097844a90930694396927b220d20ae1ef8fad23b608e4007884f1ef91bde00790348cbb1e5c42e86548c07007412683f4899f101c2e8924f0387204442e8650825f01e463a86751dc61a1477286831dba0fec09786e71d8a104475585d1249e204442e81c30ca10fa601a90f8838701bc34186750d0a3b94224812f1dba1b9c76284111dc63aac2e88749131617e44f285a113c504be224807918ea19d477186850d063b7403781c30ba23aac208812f05d20bbc7728edd07d2133c12d8fad1efa48e2267c9e713961d343a989fd151227ea097c6831dba19d477181c30ba23aac2088ec507be11243428ee500de2cec68684cf05ee1bdc097889913ce26a46ec855d0aa20b4432783d31d9e3b5c73389fd09e2461c32c44cf8d063b7433a8ee3038617447558b3b1a1a01e463a841108921a14772806f05e60fa412d85ef1c5e0ae473382d1134e3df44d443e99322262c4c386ef0ea61b044c941c388920fec03c8c750cea3b8c3418edd0d0a01bc0e18cd10db638bc12d8603109621243e98809249e3aac20883e905420aec1748e671676419c68643e99ef20fa40218d5287d33b947628105140e15ac2ae8dd924563b3a0e1c07918ea19d477181c31a1a0fa4166915b1ed10fa603c8c750386343422483fb0cea3b8c3428ee50d060fa42088ec5099e3e147ec86ef065a1a4c36085e113ee27243a989e4899f0f7c77289f51132279c4d483ef0aba15441688ecf1dae399c2789187233647cc29e43e99dc600c476e8eab249e3d84408881304b61dd43cc8e2f215a399c15c906124d618d42ef89f4838711241fd807918ea19d477186851dca1a0c76e806f038602ac59d800f003a012402e8eab0bca4114408885d0eea180c2ff825b0b5a38bc11e823b1f5a)) (q (ReplayFast.packedGroup 6 0x3ce029808910ca01dc07952218ec208aa907c10d208d477e076812ca10f014c854508582ba42127c5c2d11f150e461c890869673106459c4f5d88423d724dac15d1369468e01891a29ff348847fc4b47881e2d1a70bc03323bd16a6206920e85830ad470b4273858209ca14ac5a9052949b601f926ca4df010493751d186964742880c4f92201427e0b190569f8718b484f44c981e213227d4c6e31f5127fe3618fc2939f27f44e7875113fd03a60748238a15f42bc30e527f80b210547ab42fd85f60bf41548288a2070624881527d89ee0614290527b83ea47c214ac709052a18e293bc7710a5d49ae36885c2909f0f7c4274fe580823f92934c1ad07a70f4c1015263882a40828c3c08d230d49762ba851ea4871e7c3dc524182020332802c189200948e685e80cca42f100492751ff8b06112a8a7c4f1229d47ee16c829694af07b452b51f38aa611ec2965013807e404a8e9c1171fe53d5e0208f5684e70104139820f0b7e08ea8d8c123084946a62b4810303c93fae01e8059082a495c7f551918576024a8b6c7610fa9456e0259106a233017c8b746ad90021ab281bc437202f0f8480b4291831613dc04380950132004c00b872902a210dc0de829122550afe8d98193008602ec27b91b1206e054407085230d9a0ef4403835b057e3e8a88ac15722d944260c3918ea1f304040ab9108a12f1b14377508b8ba2275a841c4fd23514106316829882930524845503f857602624d8c18b136140d61ff9044a067101c822501f80a63d6a3fac1a522290a3614683bb100d0c3e1da86f906e61fd4187500d8176052a43ac3df00c621d216ec2dd23a50c4635f831081b71b4c06d913c9ffb11ac1904a2f8d8a28ba7f8c6211f051ba61ab8b2c8d6f1adc3744fe584da08ea7cdc6c10ddd3e3e3e882869f1744648334f858da62a0237ac6c70de93d561c4828896870d7419046f586ba1bd259ec35d0d8e3e8a3e1c7c304452cb63668fa2960f0f7c1f0923c9123224c448802c959b15a42234249878201f403f91fb20660474124834490e700fc4394a5f883e496252ec41f2501292e3cc883c940f11dc7c0807a93a3108c76e49c98316024a4d4c4f10ae214fa4d0c20b051125fe0c38f8a92fb01143e5497b831a354a4b6c3df23fd25a652f8ece909315fc22544ed82ae420a097c1b7201901e61ad831c80df01bc03c8eb9025e0fec30684ed1d8a491c1fe84092262014c7558edd1c5e2cec813866f059a0b6c66883f51dc6399c2e7882b84160a9432987db050913b6306812f07f601e475c806f09da3aac2008a0689db183409783fb00de2fd45fb805f07e612242768083024e4172276c0791d720f7c09783fb0c1a017c4278ed718ea13b42068edd0cde1a0477188491dc9207e02f92688c1b04bc1fd80791d7234343068c75248e1034200804b1dba3aac33786811dc63b942768439087a3b3c66889691bb2207c396896d0ade3b5a40fcee312e60b4473382bb103e1e5c3ca885d106e19442e7882b0a5e41cc76b482b87be067c0d28da91dae062c415884e903f207c04f49738cba02824b6c72b0e5a3b5c4b5c485233525a603c8eb9025e34343068c75248e103476e866f09da10f466884391d9e3b8c2c3922b05d20aec93f89a489db04bc03c8eb918ea103476e86811dca100475583df248e0fec5fa8bf70a8a15842b685551d9e376476b84f1109e12141f8c06307e214f430581b9022613b240fc19d07be441c0cf8ed71b52213c24284fd0036150c1bb81528c1b01e475c8d0d0c1a485a3dec05900fd183609783fb00f23ae4037803d010601fc02c8eab07fe0ff476e8ec50cde049c08f8ee31aa6498436d8f791d2e399c717831d05d20b4418689a089af0dd414b43ed86de0a221d3c0512089075e02990f103da02ba097c0791d72270c6688087025e2fd45fb83ed1bb2075c63a83a70872111c76785450aae15b42b48ed71dca3b142788681207210a46a983df090a10dc29d87030ebe1474290846908c6062c3568da90b4a455c1fc805f1a190e9e03c8eb9025e270c66884d707da075c63a881f0f7a207442e8dd9074e343430689691dca1a043398429085e3b8c59d886300be0b34170819d0ca6173c1fc8489090a072c76b81870aae3d546a9496990321df41f68dd9138633440eb8c75074e34344b480791d72135c40f87bd1d2e15b41e481eb0202354c0218f7892d318340eb8c7507da37644e18cd1025e01e417982e916763aac214804d0d0243cc4b48d5303263b3a306c1d707da376474b84d713863344097807901320bcc174897316760f2421486811dc90e9e40c877d102a3d3c4d441d79386334403c8eb90c1a075c0c981a883af18344e18cd1007a0fb46ec8e9709ae04bc03c8eb91aa62b34767818b24c23de436d8da91cce0a84717836f00760c340eb881710aa111c2b685691dca3b14340867308323b747718eab0ba225ac32941d7816a01d43d487f9019a04e40eb83a692d70b341688ff092d3141474b8ee50e4e0f24820460d938643c466843ed9386334403c8eb907da06440d443ed9386334426b812f00de42444b48e2f139225ec10e896b05e60ba415d897312da399c8788c7504b63b7433786810c3e18347718ee512fe25f4168864f0eaa34344c08979244e0fb24e4c6170265135e4e18cd1025e27244e88d5302aa) (ReplayFast.packedGroup 6 0xa9c72e4423897e47e4211806ea00300ec0b692488ab715a42ad8dd2884712fc0298423007a3d7413c92a7204e0fec21d9000a4930c3406640f181e21252800cdcf1c4a35247518eb11d1a05b48008eb50aa610fc9508eb324e6367a800c1a31cba014c94790012606367c0ce87d7016a0dbc3d68138897f4924341932b097d4cb616682db20f232f2995c44324914c0e843902926063972994c16126470dbc10582a326454c9e0bb932586de4c8e93a9056a6434c8415782a91c314c8670e82a51c9d4926341867924914c7e186822aa63b4c74652803b19714c7601c80371a65465e1539196a5bb174432952a188f60684950815b106620d43d487ed25ba04ea98dc03d066e0d0c13482e71ef1108e13c8423204d4c6615592f4a62f1fbc09c5315833215c40e553138aa2418a907c2df05c2450a5bcc2db21912dde5bc8b770689452685e82888f8b010497c452f8f5220cc29747a18f421f12096c679058e44c4212812d167544fe03c808294c72b7453185f315bd44de2a9913e984b107c8ff4c23984630941a24d2987b61634103416782ce05940be8d289eff1cb44f54f45a41e45225dbcbcd054a2f025dacbb5176e0d12096c26d226e19e402092f9226a0b8416f8053203e022421286e110c603b41a2835b04723dfc32083f9025a3d142288490a26f19e489b412d884a04b41ef835b086e190411c531188d64712987c37b02a54b6624886a70bc1382e705923f097603b42f086a7092214cc2254f298ac63ca255ec6930c710b061608abc817b119c05e80e09caf4b6404141e9879215ac0f44e21809643ca43ac18f10e92af655e8e57054a388222ac46308a94c362788fbea61709ac132834489af0b6426b530985de4bba983c059082a0fca982d14301054b7600390cc80cf088c003806701990b9619682e4a38f471c84e42e586560b9209fc13f00160a221f6c20b07d94976278818f24b92d2623d85510e5a2d228f3c11725ba479a7ffc03f1ffd4c0e1669078a09315c4824410d821a41aa980c1a723ed4bfe0d28f72a5fb43ac37986c304791bae3758e8ca5f7107c7ab5137879e44da97cc301060a08da3dec4150f794bde12d9196a5eb0dbc144800b02714bce38983c907594bc60768128a5df1cac4e2874b0e9a279a8d8c07b236201fa8dfc80923c11406280837b029515ee94482e10af606dc89591a700ba46fa22fc35308bd46fe0898fe907ae46fa976cb4d16ba1d545954baf975a2ebc1a252eb861a291a974c01d002a01f2973c6d122794b96136906c960309b458052e3803a3fca970d10f091a0fe296fc4b70dad4b767bd8ff2a5b7162c2904fe380963f8a96cc05908494b5e2248686a5ab067409c52c38236063c23592c3259941a615c829c9fff063c7ff4085822e021243ac4f7017e063c023808b09ee41a405d8874a5a7081c0768202a54f106c3de4f97822e3e5a7dec4691f79092602990290492400a936c189254d44a62b89128889f02e42478695089e3e8c9364f8f86de3e3a968c57520154b3e0c4918ea59b161c2358524a597006c00780e48403046c2c3818f0a4a080437480e2a59309442f247a58d92172a226c6370531042608487a508994b1e2b684469ea301047a852c5a58a1da20b1c10502c6033a962c00f23c947c6054801b01be0d5c0fe512b8dc61b7c2a04321835647c206dc0db06421b3429241218082048489552c3965a038a812c15b02020c3481252c1833a4012891c7a922454afe30483f89abf041c0808d5ea54b040c952512d8b0a1482232c46522594af621b92bb8e120dfa95cc1a10a5d4a560ad836f25294ade0b09056a25b02f488045aba25a10ba108c2110b554ad61b7813c8cc30f7c330448189021cca959c71b0a3944b624283f88cc319848e6411d830e44b207dc11d01f521be020842310dd4ac63ec8138a55f0c04182823ca55b08c493852ab86020c1434b86a90b8608f2133c27104ce0d127e9c47b25410c56076834481f70c547e940b9821a02e407d52a3854e41e2945c04104e24a8a7d4c1bf2516054a429cfa900591ffe3ff8852a553062c953c4f70a454a960b681eaa5470c5411b52a1834214b2942c4fd250944be27b912e9b0f0f240f446eb82e205dc69641738dd605cc0b581791b0d05ce37581731a51414e00990529e8b02241ef805f10c62cec21b8f7f0a6e0fe2209cf450826178294fc153060e030486c518980b64622446c3df0852223294ec05d20b94a6e17080aca08f017c43181b120b91b8637086e300be0fe2263c4c7089e11ba0dac2e1036a02ba705c0770105213608b90468a9315242b08e0a879f01dc59d82e105be218c1ef8053011200fc9079047013604748a3928301e71b841fc407796760b84431901f00a609e413a80f300ee0fd41f9869f01f20f3a079c27504f22cec17082df10c60f7c80f80530112026c426928307f21b8412680f2a26f014c01f9047226e01fa8ecc23923b20bb40555299a26a049c94bc05323154a560d0813ca52718b416d829aa5230c1c18181509e53155c2b68f28900f201c0a8528f837e02a2946c18503561ca4945c01b015144ae138807aa18f1404863509d853a427414c505f837a44aa43ac1ad10ea417a944c1b701594a1e2bd903ca50b02ec0a950a78d221a842e44fe99fd2429a941c6e301f20d12940c3571f65)))) (q (q (q (ReplayFast.packedGroup 6 0x1dc7718115a3f210f4669411180ee014c80f8ee30cfa3aea03bc05300ee407c36d844319a5026e329885510ae1f4c3f690b90509014e029809b17ee47e45c1867d0171026e02980770db6110c5c1405380ee026c13680412262014c957861710bd014e03b91350222014c090905c813701dc36d842300ee0104136809b101a0454222913519a204b49079028901b4be41628b7e884710ec08ac09b00ee045436d8cae822b026c03b8423101a045493f86db1989108e03b90290db62dfc211480d813601dc89883fb101a278481490030db60b340ce8ccf194a332495085d1199a194c9018855195613b63d484ec93c301dc02992fb0229203603b804100a63d7408ac6db198d026e21e809b00ee045493f867d08863aaa08ac07722623a8c20c812d08863ae204dc44301360f9440685e9265a045242fd2f9058e4aaa08ac07722622f7c21292991d69026e2218077226a014c406809b25f6049c08a8bdf20b9026e2f4852707ca01dc89a913101e2109404d867d1d892036406882b8d064c12406ceb70d5719e475c409b87ca407c2f4902905be179403b9003033a174489890e9101e20dc415868508920c846ee4077a03e01dc5fd807701362f8c3558b8323f210ec5fb46ab80ee026c05cc43d17c5026e03b86e117b640a416d8bc70d060b345de8bf3101a4cd45c14077a03e026c5fc809b01721aac03b901f19a647e421d8ee280ef407c7568ebb19a601dc01e87bc909b44540d091548fdf45248004275a176430205cc09b203e21346aa80b904ea334c7c391f91da210fc7714275a03e376c3f78ed9007e10f475d8275049236ac1fd841f226e3b1a426d01f013638c43558cd323f23b8c426843b1d75213680f81a31cd2082c8fc8ee3054e00f401d805320523d741668edf25463a642d887d5061a4882355c09b0d56407c221867d1dc51aae80f809b03af10f475d409b80a6407c04481d70d562f641ef809b007a2dfc55384bb0d061a7a355c6ab154e4cdc5bf46ab977640a4355933516fd1aae81482db178a400c0ce82cd07ca1a9419986ab066e407c15290790fae20dc2208be90d0a30945fe873917ca40f44158beb0ae2466a415c72d0aa211ec29841a9887606a2227c43f1bd90f3e759843f1d710bae15e929284eb40a480182df229509a621e8ea281731fbc01f83cf00a606d408b9013109a4164432827504d242dc175844f0172132c10247efa3124a5c19591468a9f3e045a743218aa60c82259c43b00dd075e0eb902908470b7c17082ed1e890c8623d8b4483af014c25981b5064200f421181d700f5108e02981b526362192190c053096606d419090292006478c16682db05be06740d88f4d10ca020c20a84231c46351c6628d9d1cb6082c15290b32181108e02984b3036a0c8481482df200606c44328a1321be3d340418415228a407c21185e5033a0b6c16691e30a9e333c6648ccd0ba211ec4f0454f88864c142e8932f105634ec72f8e631b2643a48a890c08643421c2a784b306421fbc6638cb9197a10e41058ccb0b0e029c6618cab0546058499247ef887a11047128e5d1d66082c1528587014e3a349938d9e8a5b1fbc82b43218a5a0c84855921d1d450c86190854f9a9210f4652432190be14b42598321087610f486f8053199a3324668854f20c641963968a578cf63352190ccc71cba0c8459d8ea28643014c1528441036a0b3416f90791e9a1f5c3d68321216a0cbc7f4432180263a8c7598863064206748608d9e8a5b4ce425990df0846014c296843d14ae3522296c5d1199a331c664854f08f643a4408880f10ba20dc32990650a59295e1f2842523c6481c86f8053087a4cec75a8d9f1d6202bc134815f08f6451452b8082a677014c0da82df1e9a0bb4041533988464822259c4b3266f40a499ac2e91fa94cce21f8ecca6630ba47bc532f8cfa38ba406c5d1105512ce40684b3265b19f403753058cfa3b72406d305101a32e2995cb571f02290a406d029101a4c1416d8cbd0546330a3d8c7b110794c1621e8e25087a203402980ab054a0b6c72e50e9880643a2909d0791ede1e34048480d901a217e65c843d1c49203698e842300a6484c98290ab167610f46528ccf195e32f4996820b0faa217c3b0880d0b9e0fd41fc83fb083211e466485690206130c2f585f3044d4c162118053260a333c66285d10156217e166885f26594c1621e92138966108c029901f01123ae46638dcf1a92484c1ef90ab10c62cec72e819d059a0b7c83c87d70f5a20dc2208eb309da367c94784f71d6a10dc31485e107ea0fe420c84791d62154c29652138846014c90980aaa54311ec8f9909921b5484e75b8ea30ba20b3416d8e5d22d7217c83c4e0ba0f2174442f44b3896640a416d8ad195a232e41568e1895a30acc1538cbc896712cc1769028896712cc50ac43b242512ce211901f2052400c16f82e1142612cc20a8e0a9427107c98244b3884640a425f901f05be179431d813323be45ac041868505d2112450985b126062854569909709662b42509cd511bae4a840818a12a3bf110c664516ba006477c1b38423205212fc80f82df0bca18ec09982e922d64c0e2d88a62a543375c2b58ee0a2d7110c66744bf888632e2211c05304f212fc01e807b084606d40ebcf4d05be075a211c4bf007a45ac21152499c4e0a9c72f50279c4a) (ReplayFast.packedGroup 6 0xdb6344923e86a303e4248430ba2fe033a17fc5a50bc10a1e05890948183120c0604259833a0e0c0f140b3850e02cc02191651f0e01b417f82591be50bfe14380b31f0e01b421d844e85fb10ec6ec4287850e01b451042879b9e01b6059805300da0a1c7c3804322ca28b421d830a850f0a1c21e805300da30a2167c3fd18d90a1e036805318d502de51985a1049a08ea036c06d0166010c8b28f87035201b4059804322ca3e1c1e7406d80da02cc0449219050e10f42008ccf17062dfc50987ed0872206466584470ad2155c66480b719990a1e03686792431070e21c8cca80ef10ec668406d80da01dc90a40ff8ba2284c39681c280ef01dc8528e5c80db485403b8219198e03fc0368e8c81ff101c25f406d809a00c415491a30f1a1e143c48f6f10121df417e8a13249e01b436c85d501fe0d44167836d050d0a560158295086d02de278846b08ca453c38f90188167014c0598c49016634ac3558a3508aa02cc5548dbb006a013417f81a31b86372c15180b70872374a17fc2c91bb1096621c8dfe816f02640c58dcb0ee63612059c455146a1aac0d1805301662aa405b82ff18e60ffc12c430b8872324212cc1a307ca014c2148c5518ea0b2412c8c6085ff014c62640b7816e0a4420083e508523b747328e95059209661518998816f34cc8ae8e2c8167115451a86ab0346217c55480b300a610e463740b38bd202cc21c8d4c816710040268101006643cc3bd87790efa01d43e088091032485c8f084390db217542e98e291cc2082c5de800d059e0bfc05b80b3088e15a42ab847f104a209c42187bb061609641118229054216d435e8a1b01312ef63e9820b050a0a8c7484aa9887628d242fc455146a1aac0d1805310be100421d8aa890bf1aac22a8a350346014c21d885f15532aa461b8c4d02aa062c61f867918ce4c8c62d485f90be28fe33c8d5290bf0134879877b00ea1f4c5de8099012a0a8416480131c5e28fc73384f710be05425dec04d21e61dec03a818b0cf228fa554c099059231d251fc0331c5e3a5c8128da88ee7082c3b94a3588aa01da516cc81087e321203bc0771c49115636d86aa8183030422a40db86b6036a355ca2d198e28b40298c6b0d5628b46e78d4922ba3ada355ca2d08861aaa516c053087a28845168a35185128ee0609100946b333c8ae8ca4945b10f433c8a3e944310f46574a1b82aa034a509c04d206514be0d0852f222916ce0b6830d05621c4c2d949e1887a30a24cac47b24761cb4295c80f106e14aa42fc36b13411dce05a836f0ee61f544d0485785460fb23b7c76f0ef243ca3fdc99500f2255a03bc05318d601dc75c8291097f19e475b4291806a215a120c4411d6501de03b84bf00a60a4412086830ff610fc0888ecc8483014c7c386830482110c01a8ccf10af096c7b044bf897e3e1c50942918886331c7c3822a84af02248b384f70316004c00b905f0e5101de02980771b7631246e78683025b375c088c5d1080e096c2d891c9249d01de03b8053025a095c0d186830522044461b8d3b1aa2013401a840704b616c48228f59232d0a460d18053189a3864716804d0ba2101c822833910160b343d487d3015602b4007819d012a3de40aa82a11c3a4bd46c5916714250446341803b02220a4408093330fff101c42b42918222014c3fd41118076068c029868523fe0fec20e82910ffe013408088571d2a3994151811090af013412d8aa92089044601d8e9517e22fb47328da7022240923ffcc5518f2318463982a702da0c3438985b10b674bcc3ff863e84af12fc12b85af8886108e21f8cca84af014c8ff83fb083a09040268443199e28e42e8825b239509062218c28825b014c7128d4918d6013450a81a3204e04b4115c43f1d6504b60d18e5d00a631ac080803b17c22f74746816d061a0444800902501a602c46cf845709ee062c29191210e510446186820b00761e8c3cd87c71ede1dbc115822325460a2405b80b30b5e16cc12b8259059e090203bc443025a01dc029812b07ca36ec6248dcf1ba234ac657803b020a068c6e18423054e0444007805b012a372c186885f1ba611c442b485f9ba20f9434285710a3237746ea84950e2611ec51d442380a6112c341842a825b110c0968cc91c4e352c75881a32492068c72f820b1d1e05b418684230fef10fc75f44239d1e068c72f868505223b246d092f306de0a0c3fb412d888601dc029812b07ca04b4211810713c232e40d18e1910be28661558e1c90bf014c09583e50d061a142158e3314220bcc42f8e1c942710fc71449e18846041c1f289e1054e0ac450981a31c9d284e029812b0c761a0c2158133147228a24f0c0530256108c083863b07ca1a0c2158133142228a42d88e950d0a0bcc770885f8792288242bc4590e2e286c51a880d8d9a0c8a211c053189a30dc614803b0346315410582a718c20c3440687d508461d8463985b104552036153820b20f20a24166836f015630fc00791670ff710fc637442382da1f5c3fd92f30cfe31e2096c0531c4a35242138cc70206068c746830d14320c8c18e83570d221b341958a2106f628b41c48a1e80ef014c03b8c6d1d62101c3418ec280ef014c20280770d0631aa088c0531892013405582cd05b6370c10590790faa1fb43b990cd016a37549478d8480ef0f945a3840318e5014e0888053203e)) (q (ReplayFast.packedGroup 6 0x3ba1e8c43f1d2107867c3804322ca1a1439340ef81de27ec44e897f0086457c04383d116ce2702077c0431ef2459436d8b3d137203bc34181e113b6277c1a4c5fb0627087c71640ef8db62cf44dc80c501de186c18986bf13e103be36d8043012a3de48af9165031a021c07781e185e2264a077cb3d1372227409989f1043e1a14179844901de27344f4896503c236ea189c5e90c4a186c308899313e227dc1a4821f048a0c4a077c36709d23f6437984210d2604c419f80ef042e035237fc6850d063f621e8c0431ef20bcc4e68685012a25fc8af818d0dfe11244f487551d360f441c181e1137203644b246ff80863de417489ab012a0bc44c982430d06459436d89db0bfa38b437f89b9043e277e09989f08dff037406c89df12ca1ad437f4eb9887e384a6f9c8510c7d2f2638c86430e3e40da57ec57f036e46240568afd179240f2277cfad09dd3626018906e84eb069c13a4cbb854e419a65bd1f50e512f2635184f917b214fa57ec53d0a8213ec5ec435986b22cb2304d0eb06ba3ff21e8cdc906de36221e6c60921610c961e8832507992be61d2839315f11e9e1c2839f072e2bf2160ce97058232dc1538cba8ac7040487a454983421e9a23fc74b17911196232847e80db074c036420188d60802209c5630a91094612884129bdb1b848234c81803e47725f6c57517d913fe05d8f8888a70ed422940c189fe0302633c4f9224d090621e82409847083c8344c15831e4b32609c00f22cd131e36284c6981705ec605479d80661e72607c43522e5300e38184368f031dd43c04bfb880a48ea307c4bb007a183c3de47ff806a1ffa5f9c47b1663100c5984bf18356218a5f6c4f123a921ce20c88728f4f44542ab815702021e9a5f5c57d1d2516462c8925097d310444b641c183820dd494245b980b23d42241c5b9090513b6276879097c3004c83d4bdd874e2f6e80d92dc94a3069c5284bd98cbe0f0c39c4a39947232e25ebc013003601fa5e9c01d002a01fa5e8cccb08b232925e7c6a71e7d2f263a18749164d2f1e662805119392f1603785b119712ef60b79160976306947f14baf880a013491d909320a92eb603182fe930715643968983244a27aa127c46b0b062eaa085c0a9015a003c127810b23e23fa25d5c4f70312147a331c66304a20bfa5d4d0cd213247ca5d3c71d21b92e961fe918297471c748964b9d830643c2374cf99031e1b6437492cc972b25cc242872b23352e2e27e8b85811649123ecc7d902792dce0df853e96db3de400a909c8a67218c2258533247d2d9e1bf870b2579294e018809094a311ec84d91ec949f139c87546ef8c161bbc7ec8693065a1782524c6151ef90e46524839114a6293c1c28a5094a70e5c1c58a52966f1d0c4e64b2fa5de27aa554c4f10e663f448044a35a33e111a37cc0ab078202a2229c6f906e503d66a984591d89030e22980f50185201e0c584f70b0e1f2c04c852124d2004c15d88068137174404d4a2d887605ea3e2c05f07e91b660c7811b0d5711ac071414b86060c1c0d58181029505ee5fa817b178a1f14355417b8d560a041808097031a2eec5e88ba30db20c345d485a503062fa40bd896e943700fc7b649bba33e45f22d2c1850b49189e31391cc935f102c01981050f1d019e004806692b310347b846d986060c0436c45bd96e2067c2de485f80a241f2429c1572351209e20090f28f8b18b43e24825935e26ec1c789cc8f8b0c1418182c305390a061408b2e8d13021c34447bb858a17523bfc20b0edf00ec98f4689807a1a2235ec03b210116f60ce8303060e2dc45b981a502a613f45c542818d560a045d885bd23f219e459b45bda3f20b245ce8b65009616f479d84390f262fa43be91b321e62e8a2dec303060e06740cf81a5175216f45f545d584da1f12140cbb10d561af42ea8f5b001e0a045d191651f0e10ec21c8c1285031af414046d9861a0dbc4d6428180a60cdc19480c5025217547ad80491a5e0b8c59d81a306061b642e98b65060600cc080895d12b22ea45ec8bc5016a1004140876e8db3003c19983370396459c21c8c0e8bab0c0c36c85d30872175460746d980a60224354833506660ca41828337060e1b640e5877f07be017c8ba802d0262010c022830116ca2eec5d1810112b60c345e8477f8346014c2228329066e0c0c3bf87bb00da2eac5e4882502522e94080895d06de2f4a412cf870872300a3ddc445066a0ccc1948337175e1eec7c3843918291eee3bf81a3179e014c1948337060604a45d3810112ba0dbc5eb46d9866a0ccc19483370db202a400791650876308a36cc863088a01b4054800f22ca10ec60246bd888a0ccc19b85270d7a072c21c87bb1a5e218c4128f870db206845d6806d1755209660a806d18051b66431877f00a60ca419b812912a6040436c47bb86660cdc29381cb088a10f44318b8500da2e54335843b17251dfe0298b6d00da2d9a36ccba700da2e9235ec6bd08722fa235ec5a503161aae21e8b7e8d130c1418383df20e917560c585a48ba713f47d445bd89fa054a2dac0b52109169627b9290897f0c0c18084bf0b4a2c741c18b088b4b0c0c180838907362bea25fc30306022bfc589838f164d120e2de90ca88ff31b42048c7288cb10342058ec288ab017c1ef8089247e180c42940738efe01ca227c36f1cb90f3e24886a32349) (ReplayFast.packedGroup 6 0x12fe4f885650d521a9434b8333065229c434486830cfa1a1434f87390de212fc2ea85c500de2ff44df8add15c62b7c327874b15420bbc56044bf8d1229c42b286830d3e12ec19486970d0a1bc419986a50e7219f44f882e905e612fc5d08c27183e30142e8856105a22f3415d89c08ac32bbc57a874b15e512fe34486970d0a19f435287230d121a0c3dd8a710cfa1a5c35485c5137e1a142b2869f09762ff417882f306521bc419986a50e720cd425f856125ae26045ea4561a5da26f42b044bf8d1219f434186970d521eec2e282f105e6159434f83290d0a1bc419986a50e7221a47a48a87089212fc4de8bfc90d30c0c1808c210e2626fc43447bb85e21a2453886830d0a19f43dd8041132616b422189b88d1329c451689f10d4a1a5c1818301173e2a9c5c486890f7647e46008bbf181629dc17482f305763a345e582d122d617446048681181a1c8c3898a6c94ef29c45168aa71faa2e2253ad0cf1e8e42b2538ca2d14ea29c458f4a6d95e22bac1c18aec93730ca434b86f106661a942b287390d3e27c419a8305066e0c0c5b88b8f173226e497c82ed05ea0a5c5bb82d1153e2a943a58aa2937327c45cc83330d4a159439c8697066a0ca419b82e905e20ae43918b7716f60b4438989b915ee17cc5364a758cfa01bc8728a71945a27bc3418bde93df159435486a50d2e0cd419983290d3e2f7c5b28bef0cfa1a1436d85c317ea1ce43788bfd04f62eec9818a8704b60bcc224872313dd29be5b4867d16d5286e028903493e315945fc49ef94fa2a3c3a387510ea62d5a4e3c421089526fe7a48bee937b2a5c5ae49b98ca62bd457988550e8637ca4dbc4e70de5264e02092ae932328b45ef430786020c1c50d466986060c04538838f14ed178e181830114ea0c0c1808389073629ba2b2c66b17ea159419486970ce61bc42f186690d521a9419a86db0e4609ec2e289b9132216c44db8bc317721c4c4c9499186060c044d989bd133627c44f782f3071e26444e349b786060c042fc85b1137e26dc4fd838f177126e61808c2117aa38b438989931372087c4f849ed88762f7a4c6c5b1131926463a88e9a8bc719d43358c0b087619ac60586a90aca0cd433486890bc61a5c1948c090ce61eec37885c5177e16c44f6899b13de0bc42f9898e8cd32644334863b02f62c7e5538b88932343944e0498f9322263c2f5898c961b110c5c749c1a40a2e4a187ca9315162a543a4830e90d32cac5868383163d1596332866d181610ec3368bde8a7326e41c189c0892f14e41e280f906f21a8c24b456196461d445a543b38ac215946e743738882305a13fc27f07660dca345c1730d1632b465381571965210e9088b5e8d171a2c6548ca28d1705bc0ae8ca088b721a443388431f6a16dc345845a86830d0494e4f918866192a7c4c51f0e4d3db653485f915c53d667468c6108023a2a130c7cd04c13d4621f806e930317a42f18a8692cf25e44b3852913013d166e985571d6505a67a281691ba6056c6d14f459d22366c0ae8dca82d305d40b48d849e7f02540b34f3198820dbc62b41798486117a0b3c1671d22330c0bc8d429e57119475b4f218572492a670cce1209a3a5a670c7150e263b3a5b0c2a9056a399a5afcc731d52100475b4b5b99c23c8254bc7490e9e2d824ecc0d902511f9e66182ab1979059e0b387e7194205a465347e782c21f9a0b3c17702cd26264ec85f913112a1e5438b5b0bda17ec2fb8a9696b72d6c2f885f515252d6e54885fd16b5298653085f915ad2d765af8b5d0e8a2d2a78cc05d015139362218ccc82c700cc22c81629c8f048c02c841923f90fc624283f1109d2ea6235925c86b3154c5d4423184620d626ffc449084934767c886a708e5346e38187368a4b0c3411241cd8e3a1492030c56f09e212144278fbf233601840e64c918e6a0f0429f449590c602a402d8494845b18b414d4225845a001411246118b623b321e8c58f24a103be021915f1f0e03bc1e88c910e261c5c68e86111a3639847bc82a106de082c14487d50ec21a1434182f11dee3cbc3de85b11356324a68dc6db1c511846723818d0db6010c8af8f871ef20a848b280ef07a237fc64887130e2e347434286751cfe346c7258f330416067c3084e4787a203bc64887170e263e1c36d80531c8e1a1433a86831926392c79981111e5d391e1e880ef19221c5c38980431f0e3de434282e916763bda68ec3d101de324438b8f8712fe368a648c04322ca25fc6d4804322ca457c7c3809502aa03bc1e8818d1ef237fc7338e471c9a3474150820b1e3234641b78053192219d479889a10faa1fb450986831e553c661b7819f1e7d3476105836f05421c5479f819d033e3472726ce67054239340ce819f1e321c5468ecd1d05d202b268ec6851a393c6677988631a313936723820b06de3cfa723c6db1c8e1c543428e4c87db4a543d78f6f07d937fe78c8dff0e2a1a147094f3fa4ea04f278cc68520750f4602191651d2e3e1c1e84db985a22f725d4c1a108063f4c5d48833000e448a5b3c36f1b5127de03789df0b623a54732836f1b4d277e70e8d8b06de38621ecc3d91d8507860f08dd693b72c241c18b26939b1a9c3508502935700d497b49659b0a0dbc6e1485f8aca15ac2ac8f188c4b1a9c349846e8c3706940cf8db88c230b4442f41e19bb216c46dd40ef83c2))) (q (q (ReplayFast.packedGroup 6 0x960128ebd02fa005c66a87cb08723b4a0d8c3df108622320bec9b7004b05f466a802518f206346ab8033002e3a6c7bc82a10ed236b41ef8eaf009a1b6c15d8e330ee639aa0bec67d036103762218f02804b0f841ef8a5d004a05f42c5857f091e06e40d9869d08e211bc66e8ce711320374365847b03f623b44978e9b073624220dcca5d1d9106ce1f08a5d07be05f42bf848f0b1600947578cd51da63b6c0c6847b1aae1164491417d804a2974225842102fa06e466a8ec90d3a24940d989268d3b29740c6904f08e106e600b801f140d06ce1f083df097a1294451923d124505f622b802514ba10c466a8ec923aa06344148ed2804b271c218858b02fa147410d8431004a2ffc5e481b188863b920bed02107f605f40c781850b16297421883e1003e0f7c0d881ed247a02a429e8eaf1d92355c6d68d11115e3b6a0d8ca5d02fa063c10d902107f606142c58017003e01ec17a820507c211cc369869d1d360f7c7578ec91aae36b40d88d11115e3b6c0d981b910c922be869915123dd06c676483df1d5e0f8400f91a70df206c42478edb04ce11ec719830d11d905f60be8e9a914b127c25b88a49133005c1f08029022e2262414c4591aad05f643e817d1da600a421881651b5a054494892db0b161c0428f86cb17fe405a1cac8af11f20e5448944c1898246fc41449f18aea3e5a4f7c51d01ba1482279c4f31f6127666658439198d16fe2df8cce938f110476944cb89960fe24e0c4411d9926fe2208c2893731194635840f1d6126de21e8ebc93430b0c7bc48e79fae3eca3aec6fb0d821d74391432986560cb41948331065e47aa367c6cf1a392396473875111c91d7e3af8f9c84e309c4020808317a60d6c11b499589fa2dca4c9c6b525bd263e28c87651a89050e0a190e08b273eb42c986f4930f13c42904981a21e0fe232ccc030cb1256e7e2815f195e055c65546ada30e1ab2434cecf0c2238a2401c04d020a01c23f9c2331505176e221806e84ef10642ed82768f7717445a2472597b643a2379c58b138d094e2f28fa704a602aa0afc15f02ee366a1f8c58709e20fc2378cb5716b21d4459446bb8d461a4438584730a451aa6197832b039d1a7e1ad89d88d2f0b2400b8f788d131bf480345378ab24c021a8c53706a1036606c80788487090c12f40618ade0184640916e8cd30b240494163816a058a327c7cb2456190e00785e785d202aa2f1cd9b0a923a4a2eec4fd029917560c484f7200a13fc0e745c5a462069c05a917a8b5310f46e745958f2215963d4813c8a5f13e421b43f5886a43ec89c41cb8df2072a031c0630bba0fd2270c2c32081137602c84191ead0426204844681d71284075859b0b2a074c282810886c30d84378431587820c5217cc6bb07360be225fc4dd212d114e362836709c21bca1e5c03f00f90ed61b389b686971b1c5a1433982863f72199c6c509b21bca189c2a313410c3e01e8279254d0c0e2a88302860b0b6c43c4303880a265215ac101061a256a159c72d0a5d088e3df822284370c4c4c8867d04360c3c10c82b3056a2e4a159c31313221a0c33e821b061e0ce434b86a90432171419486850de20ccc35286750e721a7c150830506060acc5db8c27052e0bb41778a8708924bbc4c789f90bde27ca19ccb8f0566307a187c21b13221a0c33e831305420c14181833917822e4c18782ed052e261c5e6433984364392187c6a90d2e0c042e1823884371b6c5dd833913221a0c18982b117aa2644341831305421b6c19c89bf0cfa1a5c35485c5066a0ca47ea827b0d0a1bc419986a50cea1ce434f8301150e1124187825b04362dbc5878b050e922c2a187c31306720ac415389910d060a8436d89bf0cfa1a5c35485c5066a0ca47ea827b0d0a1bc419986a50cea1ce434f830306022a4c53c8a7315222a54545834b061e114c1da864f0e921fcc535880305de0f2c53f4339a65a264215ac33905660ad45dc433996ea0ac45bd4313862605ec19c8e8d06720c4c33e8e9686730c4c0bd84bf00a629bc4f8833506660ca419b86430bc6175436d85650d0619f43428c1f184e2e4c50984070ba2202c3c391a3176a03fc19c8c1d059a4a222b2c6430baa159419a86a90bce178c189817b097e014c53789f1181619e41638c090b5210a456545e3862605ec25f805314de27c42b286a9066a0ca432185e70baa1c94341867d0d12307c13d8bc104b617442f18a6515320bcc3344725862605ec25f805314de27c419a832918162efc05986790cf6302413d8c0d04b603fc2e88c0714ca0ba49444643862612fc04486a50d2e0c0c18083df16760bbc1748ab507221a24605867b0c86407439246898d4a1a5c33e86850e451756189817b180219f460245618aea06dc805431386261a0c4f643138626439422284bf00a627ba189c4bf06260ba459d805313e210ec5b48c09180204445df84430db62e22189c9ed097e014c22289ef0c761aa434b85c306521a5c34286f1097e159434f8053066a0c048ec827b06261584610930317850c4e56f8a6715662b942f783128ac312fc029833506520c048ec827b06661a942b286850e7215845718ab714d23db41894561897e014c19a83290602476413d86970d0a1bc42b2869f13e218ec39687430e9215845868a87089229822b0c3290d2e1bc43528a6315c22b4c60c85710e41) (ReplayFast.packedGroup 6 0x147225fc365043e12fc30f8e2c897f10c42f484bf09c614723f5c5cb00f618f23d2c07b00de10c40158017003e0f7c3108ff11f721b1428e84e313ea160c34382f10fd6235c468807d241a298a2e5c4e906ca21f403d802512320f8c28c85cb0f4a24c43aa893e8b97172c498874d0eba250a48cc9191129138e1ef861f09c637fa48cc07b0b96226c480c02511e313a4470c75111391bb63a489148c7b18f403746138b3e16da274c8bf11150d96012807b19c20d9224ec3df1d561c44753447780d23e821b2c8dd1139092e362892907c60f7c1b286ed09d21354125891f125e251c2f6892286cb0d941f083df1fb248f423b8613125e247c4a3849d07ce3a922e5c3e30d86172a46ec07b0e4d07ee01580170d9207ea46dcad11cce33441528e2e91af00ac3f58e5d002e3de466382ad1105233629a873a918b059c2c3895a9187005c01480df09b6039a45fc01705e63de4219802b05de0a6403d87e7110517ce1f183df0be517de2fb88968fcf269c3f382ad16c2393a1a4c8c9123e25041a488f4917710e4714444f9d1a113c6cf48af826e366a131c24504c5185e30b861511d9223e447891e910b1fa44a7874d12711fa63a98747127517f62fe894b0eaa24e2368c3e712111a764a6874712951a5e1e28f9c8cb7009448989110e861d3c48a92271215191e3a7890a8bfb1d443a989368be7196c2ef44e591921d1c46543778dbe0be637d9016853b24442f5890c84770d1c17c41d78be617d448e41b9913a226c3a8888a8367239446e407b8056005c00f86790cd619f411d86470c8a01ec0d989ff05da23c48b290c90156281c0eb81b8836701ec11d86450c8e0f7c33c83e30cd6177c012829d06ee19242728e95036617f434b88cf0ea2236a34bc3e307c21a744808913072e1d2c47a8697129d1a761f183e1074a0e7c3a188eb11f2245434bc6d11f4917f62fe88d889cb22ec27285f30bf919264f988c88bfb252c1cf89108bef1a7444043778c8e19f41ef83e30bbe00ac00b801f05de459405590c9037222ec1bb84e505460aa465c89f9145913961ef8e8b0ba23a621bbc3df1cb6174473441b99d2a06e4667407b84761914323867d07be19e41f1866b0bbe00ac00f837721922384272807b01562982272c02513fe0bd44e3407b928e009400b801f07be231414e89450bfa1d3c48d8933084a10a4272807a853b0f8c015801705390dde01283e30056005c17682ef138e0a768ed86c30b9108ee33e83df0cf20f8c33585df004a10cc01587e90d2e24f42fb8f910476471c14c829d06ee0bb41778949118a243c3a6874b0bf624cc4a28a67123517de33e83df05e60bc4324890f118a271c4a385fb0ea6246c53389328477005c33c83df07c619ac2ef87e90d2e459449e867d003e3e4446b823b05da347c05589450bee246c516842904da4c8211dc8d7127a00ac00b88c5047608749908cb88fd33a543f4867d002e459466781b9057a43fc71682af110506e61ef8e650552221402981b90852210c468488594c2220c17488848fd300ac00b801f05e20bb47bc90c90156333c7328a610552233234bc67d0cd619e421986970fd2192c15e82f1037222fc0eb85f511851fa633c86970cfa19ac012843300560f7c32488af0fd20a6417682ef151222fc461890d128617cc2fa874d127e24644988a6789c6109245fc017003e0f7c2f685eb0bde22fc463842508522356274807a915f00ac00b83df1fca08ec21488431a3e24642f5891c8fd31fa446a9321115e330a3f4c3df0bda17ac2f781d700a610a448e87e9117d29964ff823694c33b7c73282d11a15075e1ef8a2d03ae174413449c7938e251a503c0171ef20f7c1f185df14c6298450388d90be2235a531c0171ef2333c7168e65054a220a503ca07198a0ffc6634a6187be38941ff8e229177236446b85f3117528b61ef8c9d198a32f46698bc705a217448154a07854a10f472e49f987be210c8fc8cc5198e0ffc2df49f3917a1d4446349c7928a1d44487492387ce3aa2478c02507be09b44ff82f50852210c476c905123a1d4448f48af99720a8c65e43b387663acc2b68dd291473fe46348c6d07fa31aa44cc8ef0e9a23da447c069115522362208e6090f711046e9486588823bda414c7a90fa64c6225ec49907c20f7c44d84bd094a21ec91e888e8ed3460c673469d8be6226a2b1c0310f1d00962b1802507c60f7c34186750bbe225c77085d11dcd179e2218e128ac70f7c75741fb8d9a08f2012cebd087a00920dcc01f0bcd00960128cd482fb1b4c191402582fa005c00f8ebd004a43c47ea80ef0db645947ae8d571c6604cc7728e9b1dc20c342d888f101b24ab403d402582fa3af40128d11002e007c1ef8eaf18f21b6c7ad91650d0638cc7738ee502223b82012c3df1d5e31e40128ddd03720fec2028ec903f6355c01981010ac636b40ab8f75033e02d43c8879500ea1ea480792410272078c1c18e9a8ac700946ee81fb1aae04041ef8eaf009a05f475e839303163b4c5de92591db50e4e00b809483f705f40778ebc837305f475e81b901de355a0dccc79004a37741ef8eaf02fa3af42188029018a00cc2b1915702021de46d68fe3033a06940a68edb0316480476985771d9204ac2388459114505f600b916502f906ce0d983850712236a0d9c8cf0726244a0bec43b1dc9)) (q (ReplayFast.packedGroup 6 0x1d2c481838704763a5412e86e711723a3c2b785830b0e1a1c7ad81c8847708ec13f8244847700a40348155086207d40a8823503ae059a0fdc02502f222fc146806903ea23fc1c3806902aa01ec00b80290e4e07ec28a88f301ce08f449341f580d2055445f807b004a005c014823b051a07d40bc8701046648a40738245124e08fc47942f98732350a0fac025117e08ec146806902aa01ec00b8029122224543a189130e0208cc91488eb01ce07d2146c4bf209508ee45f802507c60f847d2823b051a17f4488864712250a36034815500f610c43658f88847701a40aa8231076106e645788f88193009406488bf037108c6218802902a223340a641798d3a1d443a5894e819317a4034815500f60094218802902f209bc18086cd046605441bb81d704621d2c25f823502ce231411d8515115a24ac25b80c91a9508d60aa839284630c04366837700d2055445f807b004a005c48a8749121603ac0498231117a1c9c191913d06a6141428a8219046a2284483890d096e264c35a845a81d722fc01283010d9a0ddc48a8749121600a40348155086201ec119815107c20f7c0b388c512b608ec28a858b0aea2284483848f06aa1ad406480eb1211075e03d823300d222fc012872711160c043668377005205542188151002e1d2c25f89030a2a0e1c070835b1b3609747d181d7117109be0348155117e009400b802907be09bc07380df0d96132413f846b0a2a0a3425f829f8dbe1bec10d9016851b242448584a50e922f945f382f9122909fe0348155002e00a407386cb117e01ec01283e108de1c8446186fb097e1bb4485426f917e01ec12288eb03eb1c9c06bc025117e01a410d8155002e035c48a87491216145448380cb1a860e8c1c688cf11f20a34380826f03ea34ac0b88095194907d60148431029a0f841ef858703ea02fc81e88a51a9509be6a1801f1a4a0df40ad88b3015e34ac67785751681035e37d86df02aa10c401490170d96241c28f80cb01ae350c0a6838d076223e2122c02507c60f843a582450d9611cc23a8515097e1b7c37d821b1f79091603d82450e4d097e0aa80171e7d09160348155004a10c428f82451a860f241cc83871a5623dc47485750e7509160aa84310052090c06b814d0762091412e88e9019623ea12ec387115d091645880cb1169090e49580cb11ed05e60348155117e009400b8029122205e446e8515124e07ec47980e7047f0e6411ec0cb1a8507ee0128069117e24440bc8515124e01ec11988ff070e07ec11d88a90192350a11dc6cd227907ee0aa8017005207ec07042338d9a0c7a0fdc35b0d9a05e40aa84310052054447f83871f46366c09b88b703af07d46e5909102b2330a0bcc1550862005c01484bf126e1b7c37d821b202e1b2c366851f01ce249c479850701963532034c8bf004a21f41b284e902f201a412f81d70466146425f86df0df6086c80b826f03f508ce2f482190056005c2fe85170466192411e86170c0e271c122889b0ea224a435a84b508bd08ce2f483e307be18643118fc911da271c119884510761ddc433823f11e608ec4a5423f8ea224a447a84b523a108ce1198751125225042cf86b50b6d08ce49f894b0d72184a0ebc25f00d205e410c84e9117e01ec012843307c608fc2e186910d9217f4037829f11e6252c34e83470e261c3c11d85f317b21f7c3f189c711ca1fc43e681d70c9208cc3f988d904fe447c47f41d7848e0f7c121825d03ae01942248428853f01ec012823f07c6170c36488f0847f05e400b825f005608f4178823e84bf01ec012806910fa0d9412f84e880d305e41b2887d00f60f8c01580170dba0a7c10d8261047a1b1c875834b00d218240c9875d09e6486a130c3e30d860d22034c06909c613a4012887d005605e414f801723b6263c44e8747124201ec037871306ca145c10d86dd07c6007c1ef86c71f5a43ac4d1886f09e63d62034c02b02f20a7c00b821909d20d94282887d00f600943f4889d0a361b041c1823d1f5a43ac1a589a30bd2187c3058499018a01a43a6889e80d32494460834d114e245c499845d00d20914130882287070f8c1a4c6150b850a7e0bc8fbb05e200ac00b8a65047d05e60bc8b3d02f213a41b2887d00f6009412fc89b0ea2227401285190d9a3ebc25f417980f6172c12f8179053e18f44a5429f920205e601284e904be21f41b285190a36172c0bc875511e60a7c10f822106920bc446c429f897e38741e483831b7623fc8dd83b082f3086c01284bf0dbe1bec80b86af151223bc492893711be0a7c460821f0bf205e424c84b7093e229c583892c853f086c36f86fb202e1abc2f58675151201ec2198431005600a43af8697077e054c47e829f0d0627da2f5c3e307be3f2449985eb068e17ec43387e11e820bc446945fb87be1b5c4c98499096a229c7d58916897f12fc49d874b126d12fe3aa874d12990d264608755118d097e274836510fa01ec012825f0a321b041a4875d1f7223043a688ca8693097c360887d06ca14642e584e900f600941a486a50e450d2636086dd202e1d743808899043e38741c188fd0e9a240a12fc5cb0b5a13a43f588f5068e1afc25f891f0c4223241a4821f0bf6182c4a382450b3e16dc42287cf04bd188625f891f06ca0f8c1ef8fc90c421e944a382210bda38b225fc365086212fc4648fdb145e) (ReplayFast.packedGroup 6 0xe6661a80b319310e3621c838c872b02cc76f439385920a3a1c6c6791d990e1e01a906e866f014419b4017802e1ab21c1c0170cb10de600b868886ef005c8444231802e08c21b3c0171ec90d9600b862686bb005c2414355802e11821a9c01720290d4600b86fc869f005c8e6434d802e461a0bcc01702f10d2e00b843681ab005c06a402d802e00b21a4c4131c050cde168902a86670a8c833427984f24612192d271227d09861308a20863f471c34886a121450bf61688e0a84cf099c835426184c231248fc82fc862334ac6ea80b5060f12c485f42fb86de0bea180d31705110bee05a92b085f31c2c1bf429f8f5a4b5214ecf5f09c1098621d82608533013427890090ae61ccc0ce8479013e3f348f0428fa0623d6a130c28f1bb209846e6866b1bae0a446ed428f8cf23762146c1610b8909fe151916884df0414695426385461dfa130ca210db636ea12ec4f12369092e0c0900c848b10142a3847b08b20414260423f802e1cba117cc6d00a6341208eccf91c4638c48be8e1881ef03bc66f40df832646cc04384f7002e02ec021811d029a13fc0e786a901da422407b90e301be0a3c11741df8e8e1d2c4fd40d389b604aa068c527034a260a001c0d3000603420edc2b9047106c600b87070c4e1cea0a1c0171536300c1bc4069802e02342b8843710023fd4607402b85223b8a014cdd70aae3b52012c43b18e9007e6fc81011add005e03480170eca08fa00bc23f002e1b0412e87630049005e0158029002e007c448824b111608fc1f1889b097a1d540128143110e1b3433d86810b8622540d886b30489050e125888b11360d3c3aa84bd047e1adc435880503b60ebc43f8889028621f40ef83990649097e225867f08550976449824b111608fc3a6829f113d092e11f876700d1091e38083b706f5090e81e80f90a7d08fe11f8069036310cc01580170d0219ec34282ed05e206c414c88831ef209b446d423f802e007c1ef8069047e1a0434281b1084a01fa11fc069047e091c44d82430d0a06c2121c017003e090a123c89d047e126403486b1048b1b9444083e307be19cc34285df0362225c2fb806504c5090e46a807e847f1a040344131867e0cb4098423d886a3f9a11dc30723cd059e19b8166846b0f842974231810e3fb20fdc05318c107d61cf8af883bb07bc94041d78ade4c320dcc45106a1019e000806683670a8c3b9417f83e24c520bcc66122f1059e19792e081d705bc88240e78ae62aa206bc0332481032e2d28874819300d481240c7886a4a7a053c5a5014d01ee1ab83b707b901a6012807b117e01a40aa80c901d6035c0738167036605e403780c7129e1c446a6824309b211c2063c07b019200940b384e904c201bc034815501ce06cc06b874711ea25041a38399019622ac0ee80c706221f943d9825f026a110c0bf40cb80f6032401280eb02ce13a4130894101ae23d445f817901ce01a4015801706ce114c1da84e71252092c97e80cb09ca087c6994179910a245448987451215059e06486c101ce01a40aa807b0862005c01487230e02054404a8137826e057c6618161195504de6a18d2502ca3292073c0d7019201a40aa80170052039a06bc07b01ae1c9c06486c700d20554218801700520d2c30480e1149e147a06bc0c906ba03ac0348155004a10c406b81670fd204dc199852282cf009407580d701923eec2728fad0c16187c8758017003e0f7c4a7891f128e1d3449c8a4f099a02044478fa1125d04de03d817901af03ac45f8025122a244c3a280d7121503ae064806902aa22fc03d802508620f8c1f0802907be059c075891303721b1c7d68fa502a223e406b890b0a42142424e8da3026e187c30588b3120a243c24b86d0837303240348155002e00a40dc80e781ce114c06f41b9917e059c0758913019201a40aa807b004a06cc670416781921b0414f40eb819201a40aa807b0862059c229852302f201a40aa801701d600a4064816708a6039c218852311ea24a40658d4d0a0e24e4118825e82cf059c0348155019203ac00b802901be06cc03d817982f201ba0d9c43107c2148429186c509b211ca0bcc069074241320b3c06902aa03ac00b802901be22ac47a80c705f103ae064806902aa01ec012843107c6005c1f0801f00520f7c3638fad21d63e940a880d70a423eec305861f02f207ec040816701c2131c07588ab125e247c4648477128d05e6034815508621484064807b004a0f7c22984d501d624bc494891f1272251c1f385071d4d03ae3a9849d125a245c1f3893281af03241ae806902aa005c0148a4f066603841a540c99136032406b817901d6091418086cd06ed05e606488e10049032606b802900d2055421881f502a2032445f807b004a0f8c1ef891111f21b5417d817912260e5403785f30d621c3c3a789c7121606e4459865b078a125c29a864d0cbe24241bc81b30d22091c2e1890d053a167c2eb8ea91daa211c23e884082f322fc48880d704360ddc366826e81d7075c13740d7805201a40aa843103ea054445f802502f2244448a8743122607ec07580d704fe059a06bc8bf02f203ac4758911004a24543a18913051a01a40aa80170052145407380d681d7009445f817903f6244448a87431226075c07541fb846a01a20bcc025117e0a34014806902aa10c40fa8151019201ec00f817903f6))))) (q (q (q (ReplayFast.packedGroup 6 0x11d476542999aee0a4424b4287825e060c87781a8825f10ec143812f08be0f9414c8261060e0d0c16e8d24868704bc3358da8860f0f9414c83d285bb45746d54299825e12c48d68da8850f04bc2588445050e0a6416e91f900a633d216ecc45185e0e4c0598c4685331b6c1f284b1025e0a1c130829923f2498422d8d8e853304bc61f4287a09e06448778c44825f10ec09741fb86f23f7a097c4b1025e13040fd8287016a055c14c805324c23a5c6868f75060e1e443c98f4f0f521fb440a8477143647b49638e871d063a2423c825c85330a1c0fd84c1025e074c258844505320b741cc915d1dc50b76258812f098207ec143829902ae117c16e804d104e1de43be88091032478496384791dca09741a142dd816a30d436d81a31eb634bc6288c5b0092067401d820b07423a5a14cc157016a3dd48ab83070f263d3c64a87ed102a286c8f692c7193211e412e8c9a850f07ec260812f0962117c1438c3d00a643c41da8cf102aa120c74b428783a6117c222828719e21b6c0d180b31a7235046bf83e91d2e34bc3bd815b06de06742b2428788be3dd43c887931e9e1ea43be87ed102a0fa450d92c71a7235fc6c082dd05323a5c6a092951af507ee26380b5059247e426085e9025e074c2588087088a0f9421484cd06ca114436d80b3133207ec026882702021dec14383dc83f7068c6298c5d054607ea228c08723f2133422884d5a2ba343a228c08723f213346184365a3f212c4043839306ca114461844cd82ae02d47ba9157060e1e4c7a787ed102a286c9638c7706ca199c64b44c7825e074c22f8445098e133467780b31aa913361c98cee898f1304097845f1eea1e4c3f68a1b0cd63552260c12f07ca074c1e9c08f0db60032097c3e504c204bc4be84b0825f0f9413084b1235e12c41f282610322130481f84c702c212c40c8904f088a0f9426691ad12ea109c2c3812f06de25c47ee83d30b4d04be67e812f1d0513360b084b10322413c22283e5235a25d421484270b0e25e42aa84cd06de25c41d88fdd12cd13363408e88898f12c40c8903f02c202d418384b10322413c22f844507ca131c1b7897512e2109c7ee85a70b0e0f4a263c191235a386c741830d17da3f7c4b786cb0645130622f84b107ca09848d68d52897f025c03744b78aae12dc88a42c38586026225ecf75033e13b225bc81b088d12d601d8051036511860268460896310e4258843b23f23b3a258c43918de10ec22f84391a9a00cc0268da31d9e025c7148e91063e06cc730431fa2ca0054164862d063e2db2252c03b2341127e01e849d83320252183c051060d125e6ba91f91875120e0cf8f7506de165223ec555088d11de0cf836f02b604f223ad1070aae28d222fcf8708bd11be5d4820184023f849614461806606ca22ed1f900a6117222fc04322ca06a222ec43b1a310a0e1b782828867096c55c44318872341a1d7c4fb06950e566708ed2871b10ec686434398ea354c6d485491dad0cf600681c30537025c0d4424986860cf40e38ff6801b10ec0068cd1001a19e466741b1888a02cc669400d871a06c421d800d0492098414d8395174a10cc76a439580a23b0476292ff0f261df41ca91f918d90e564138d4b070f0b248d9429b801a0924130839505360ebc6858ed5070e10c21d7c29b08660e1c33283ae8867199476b429b9d8a1994761400d88760a6c043834f0c660d941308433001a116e7338c7504163e1c9398d530d7a36a2006c26104920a6c2198087069e18cc1b28401006a01447628e67020e1a341058fe30ef600340ce819f016236a40c585dc853710ec124808706ca0a6c1d7c3af18e90a6e1308f8708b60ff42228065020e04ac14d445b810e0d947624433810e0d94717424988760922218c05318e50a066098f5a8493098414082491f0e19ac6a98e2f00a210c476b92ff0f221e4c3d4877d222a209c6d4927318e910c65fb803b010e13c41a7856f06a618bc3188e671f7a082c1b890811b510926140843304920e4c218424998ea2744124443384c20e547c38401009a19ac6868d531eb643cc609877b1d2e10cc6d444519a12152467943a186de42821cace2d0cca38ba0d8c43b03610a1e21b8e9883ab0ac4186816d148d06c61c68261072a01440d88ee303aa38bc14383a118e910de03a9000874300d41d08ec483ab014471781d518ea0a1e01e9261086e3de20eac051080200d42288d5322ae43cc080877b0efa3f8c03a8819033a111c0ea8da9050e2ec476b4287831613c42b78371050e0532228c043032646cc8c88437854210d68b48e66836306c41c643a1880243dc8ce83a087bf00544e4429b884e257a0d8c1b123f219e463941b1872a09841ef80350cf610d421b862d059246cc2008051010e114487981010ef21df45d88fe30f1e202440c819d059a47b49638447053611e476d854503621502228c6791aa110de16491b3006a100402884371aae34ec4dd92c6886f43cc080877d24ca20649638e6a886b19e476f43df88020144164867b236638cc1ef8d32886701d40644395872a01ba218d1f918610e562228679072a342a209c10312bd0f9e043834e87c700ec0d943e18fb6416a1efd0f3233a4b1a1eece31016633e21c6c38d03510ede1ab831c876b49846a043af80a63432124c03d1a1a2fdc12443a38c720d2a1d0c4011599) (q (ReplayFast.packedGroup 6 0x174c987911f0d4609c22dcc2db16f200740574225861a08922dbc05f091212140e540938592024c01080150bba432473145ab854e45a22d2c1af23ea177208ec2a30239167e1fd87c4845b0af41164365859a0b441b2459585a231522bcc70b069515ce0b0853f834e02d498087b1027514e60418bd724f514d6335921a8a5f1d9490f45299f0243ac7c18f7d2239148e0068eaa8a37003468043f387e6180c016451788062f7228ac505090113fe0068ea688bf016422f422b8202041c6a54225844a18fa0e7d00509ee022c023818909fe073a0d4c969035208aa284c00d1989141e0828d30892b451424a439998f6320c1cc8eea894b05b450143e98fa6082c25283e90511140e0818d5f18fd13ce76a85b11c55106e20d85b8844b1f2411244ef9c6e0c346ae44ed806a019a1fbc4790b9e0fda274c1a522b644441ff44e79a361cdc382834a83671554396881e80cf0c3415181b306de058482b87af00ce1eaa1f0c2d107c20cca1d6c74d0e8a0eb2272c04b04fd04be876812e89b348c45259300890309044ec44178982169c045834a880315e4240415183060542034c4f100d1018620b806087433df41d0439988020e621a0c40509b10cd619a834089c7086c5e443f1882e0fc2030c96d00c1136e3a08ce089b300cc40144d58a8a26f21a0c33f06810fb615383ec86ef466457e41d186ee0742266c2611bbd09c60db9193250e150a02ac04100fe09c402a44cb95b62afc3a38ad882bf10f40af447f8a3a27bc7c243a19f5a3e0c11c41a1834234246ea819f1b4906861d08cf7034233ca1a4c3b306910e464e292ef165e1d544fe40c387223a32016c0c30059077e4e781df166e272a1cbc39b072d0f1e4c489d487371bc423f8b550e8e2c92079c6e301e50e5e1cb8e9a86930d2475e438f871e276c58e438f878e0e6c1c78b12878f2bec1c48afe873f209429c8389073626b20fac3c7156a07d4581838b16290e5e265839f16120e5c593439f874a0e7c57f44cb955a2b641cd8abe898f431c5c243c7878e1e9c55a43499e520d22260c70b06f512c6080804b1779125e02f84cb0f89019e3e3879f00cd120e02f85ab0f8911de0218187012511d60d2817107fd072e0e580a888df1edc3da87a91e9e3f2a22fc41907e511760ad8cc2821b04341a2445b80b221ca228c43d1939102601f81b084cf102469140fb80aa06c205fc799014902ee0c78117008213dc05d80bf09fe03ec1334431830a10c2219c6e708f62cca086c03f021910c627b907e87ff15646c343fd86461b4c38f852287d302c48d543dda09e331a1d0c1a51f8d057e0af81651a4d0e6620284071e110e4e2c38c150db2046c235871d09dd0e360d5824a86cf00d421942dda14e273428186950b9106c604580bb0059036e0ce819f200a36a2015c1171ffe020c2358424801b10f421d800d05360034668800d076e111490482dd0362014401580db001a174419b847506cd0b7600682dd19a506c60068c9d05ba036c0e9800d03610b7633582dc860f022c27b834a81b710ec006830701b50b3e38a8e9681b70b741cc867907420f94130800d088a00ac06d9209009a1004167800d0ba232748158337059a0d9630e8cbc81b7036c1b282cf001a11141f283ff0ba20b1c2128c29008202dc4eb4365859e003416383650b7e30b47f2812325c50d961c685d107fe0034614836507250e362e882cf058e0f942c3800d071a010405b89e507a719ec2aa8cd4876f0ffc66743a18cf20e821d7c62b075d0e861d083e504c200342229209001a00ac1db8cd3001a3334267872b0ac10ede0068cd3001a0ed683284ce8743014c1c642cf801a10f465c82cf087610f400683078cd63342167c2cf060e0a4421e8399801a334a183c439060d0e4e64e90df19990e360068c28860f10f4006830718510d9619b8366860f0c1c33582cf06ca0c1c21e83ff001a334c2e883a7066e204440987ed10ba1e6440c86511ee6111c294838c86cb10f40068364871b332c1b3ccbd06aa33321b2c05319390d0e2358bab08dd07362c281cc867b32949608caa860f10f416ec00d00ed085610a91c6859f10f40068ccf087a10ec006829b8cf23342143c01323810a060c7823b13e1073e1bb81ce835b2de416d9010825f0c340bb8002823b0c343fd40db801a333a015c1c3001b1b6c0d6843b01b6111408e800d016602641648ee2801b047422f8287035a10ec1f280db04c2023c00683ff21e204bc0158c3109aa33ba08ec45f050e06b421d83e501b60984047800d07fe04bc01582810cd60e32015c4f721e20f9404e829b059e1e4c7b9819d029a004c8c88669023a00ac63a42cf8efa1fb41d38d551c4231da14dc66b00dd06b6143808f07ca06440c5800d07fe04ba06dc28721e2117c22283e502a204bc2008c4d059e3d6461f8c37061a161c0b0896f01b60edc10341518f96004c04c82bb09ee201c3948151238206b435d837a8533062c84842878536023c1f2828708020ffc1fe833d087231bc766883f1d7d0a1e143843908ba0f940978287087222ec14c8d07258a098421d8ecf18de0fa4148877d1da220641b386671e52111a14cc287025e023c1f2833d258a10c2143c45f011e0f941438261067a10ec21c8ecf05ba47e471482991da2457463742dd87ca0a1c21d8261087201440978ecf06ce) (ReplayFast.packedGroup 6 0x29e6c98d3b1b86152473140739f0e068c12b805f0df2105c033812b0db601cc7138d3313be04144ae40738346218c0ce8f8704ae1b6c02f86f9082e019c053812b0dc211140a48dcb1d1e350c6cd8e970456102c2b481570a920b244af80731d26255c217821d0262258a0a4c2a3023a08ac4ab895d05922d9a08ec1a31bb225941648996814f397c70c8d931a76370c72780c92486214a033c6db1f0e029c0d191ad235e36a47338e2f00ce354a049c43b1d9e45940218d4d005e0b2436d8e29034639840498dd302023534714811d1d21024e73092c51b46019c748402980ee10e4014851b09fe11140068ead08763aac14e8d47012619e44214093a35a09840808033001a1e3c8ab926517623f8c1668d9d033a062c049402980ee10e410d8211087609fc14e80291a1e3b8c6aa804b235a00cc6ed839302023f8c2068edf00c23b642ab85791d3100a614e81490052062c060909103ca34346778cf70592008408087290d524bc41b641e58316424406084f7053e0c44080833f0f261e543be900f1c4210341bf81a50aae07940b68e95078b19e403743b58aae47da1bfced70cf23b5219fc04b1e7602848ad90ad033a0b340498ed68623354c6a78ba322b606942ab8d570f2a1cb493c429f8096062c6ec8dbb05920084394819d1e7619e43c98dd70efa2562014c149053a09240d0802919de33cc67b85491a1100a60258f3b0f221e4c3ca80750f521df48078837053e42440aa831106fe0404710833f03ca103433c802886ff354c6a78d250cf614dc6ab43118622361214fc29f06fe38ac6c585491a650dfe025895906fe3b546d385491aa10dfe51f810100960dfc2ab85490fea05b46cd437f9b4a0324749433f9b52445476b429f80963614695831102c2372a0a4d1ad2456052436d82a10576012c21a8e2e84ff10ec2228d071da23b3c025827f1ba60a7c4bf8d4d0066040419f8ecb1e8a1fd41aec16d1d210cfe7688b8b0c5a398416890ad24ca1e5c1fd885d20e6173c329429f809609fc6e98da322a63d3c40a86791d9a1034963867b1da509fe04b90ef1d2238a40c1827f063e39820a4c5870f9648ac0c88807031a33fc36d802f057633cc677816119f2052467d80b501fa215c1b781ff053e1f5a060c18b09ee0304242856f171632047fa9177181d0926043848509e209240eb834300c20d2c7eb83c51302071c19f82fe842301dc0438439088a10ec108829d06ba34346828cef059246b42058105025633dc1b68045139233fc67985491a120d541d78cfb06fe0dbc50f8679085d0db68d68cf719de33e41b684f7031633e46778cff07fa12921b6d1ad19ee33cc2a480b519fe342480083550f4633ec7b7885686bb0a741ae836d1d8e3b146e88d4b05920ed47138045139236848ab867908c90ed616483b503160084092872906d6067479d87910fa60f4c168820b05150f4e27b823f1cbd0ed66d091530f2201d40648e8e86db0a741b6802f0066029c69582c5212208ac2b489c902aa34940cf846e86db102c14e836d04562ec47f1878f033a067c16683b505a236ac771818b0e520b2401043b5833a0ed40c587290126004c8c88e66876b36a40d083551b250db62058dd91a56376c16489af020a49947f182cd1b860d5427083df03410d7622291ad0f9648ac7718ec5248e354c01782bb020a4994733429d8086064c334919121223a5c7718d0d1cce139471742119a0e3b447678ebf081608446a68033135e041493282cd053a3982108c2c9031a11dc0b48dd30ab6368c08381b3833e444c8a9414999de05449158cff0db633cc15d8cf902c202d467d830d2472215a053c035006634ca04fc25b0b8901de21e809f0cd601da04fc4390436027c21e80a68283052411f413180be02241ae848b257e48fa053c4451996334c0538caf016628546628cd10422333c2068131199a155c22381b314ad04c65c18089088a13c424183af069618a433182ff10f204c42b784851f7a289c11e4131999e1034657844519923fbc2178131020e0db2053ccd30422333c21d8cd107a633341f780a7076a3312053cb830b0e029c6558ded21562cec43183d7197a0b340ce8f99194a330c05a836f02821ebc23ec85d20b6295a1f7ccd30422333c21d8cd107a633342228cc9085e0fbc662830314ad0fbe6f687c5247e0cbc19692d887a746642b08cc50e56133a04fc439043610f404f4393833a06940eb8ed8868715bc4b5433d833a075a14dd0050255099e3658a80839b43fc9358a7a813f332c64e81cd195e0844667840d013e10ec9638a5719a1027e025881510323d3c3be809f22a643cc19e421188760a6a0e6c00d198a32740258cd3170601dc1338cc90b0e19e4667840d039a3294019821119720d9433d80a119aa3d3c40a847d172a3332108c40d001a3314025825b1ee22ae43be819d1032075c22383d3199907362c3846b0726063c60a86d90022046c8db81cd1f5a0d0c275905121860fbc10842678cf2333c02585cb12b232e41b280a10cf63d3c66a881504cd172e3be881904ce295a097c101025d1726101885b040d146627b85192381171605a8161061a1e722bcc16d0fe913061dd8416871b06ac862838d25361302237c46f03c9141e3848578803f007c0838506882f0dec38484168b873e4c17b4271836e02a400d918909fa))) (q (q (ReplayFast.packedGroup 6 0x46634115a09e10ac8104109822238a2079cb9d0db649846a68d071b463a4471484b51cc101c612d85b100e21e0430240eb818e413c9308cf71b8636e46eb40c7993a333c1d38db90ba21b9c4088cbd0eea17fc2d68b01147102fe0008ebc809f0004751400d85a2145a003c23b1f2d00060068053000212cc8fc8450800310f4259800d23f212cc3358cd3087a12cc33c800d096647e405f8509009e0d940009181199a0694051847d0f2d000600684b323f2333c05f850900b2013c1b281d31992042440b881500ea1f4c7a780a1014600240008007033a067c0d28cab199a031c66580eb194a1024942820f06d60a2c65e40c789fa003425991f917060b1c1368355171632f4145836b018e054c2e09052817f10f402780f3001a137413084390966013c04b800d04da111433c804109ba46c4259804f001a09b416386f70b7e4b941fd80490c7605ec1b28b83199633147bd8587074e497c409819d017d03ce21c823f0966013c006827f00b23fcc8fc8caf1992332c66a91d3024203cc2b38ccd194a12cc02782c7001a09b4020821521a2009c2188cab026e14fa079c4b3009e0b1c006826d00b204848e980970836333c66480410aea13c41aa8cc321a219ec06d8cbd00460e8466a8cab0696159c373836f25762c6a027c04f096619ac08a800c809f10f425980f3001a47e465c8679001a12cc8fc804f04ba070a027c00d096647e411f8cd50ada333c284805916fa2e0431d9181083233340d2872d04c64b1c1da8833107220f43e0885d10621e6482d8651009e441c16982d50bea17b42f88009000208a411387570eb60e941a383270fba43f415b4263903a205442e877104c5097600684b323f208fc66a8ccf03a61114335810904ba166c0688ccc84bb205c3e984b306aa32f41998cc282133fbc0848cc8847f19ec25940f3887a03ca111d22703f903ce07982810966003422291f909020a7400684b323f219ac669823f001a12cc8fc825d0246106422d906d17c24ba415a843104450ad6259829f85da432212ec00d096647e412e8cbd001a12cc8fc8ccd1972330c1f08a5684bb003425991f9199a08fc02c867b19aa1cb4259800d23f219ec15e862d053e00fc08b818f04ba0ca417690d7004e432214fccc3199e332466a86e7197212cc3358ca5061a0a7c325871f1f363edc1918b10853f12cc33590a71492435439b8b10847f111400684b323f21204259800d23f233146668679001a12cc8fc866b19a6333c1db83a70ba2203c19b8837197a08fc33d84f719aa32ac2aa930081e703cc14ec679096503ce13f80f3050312cc00691f9195d03ce00684b3088a47e4240800d096647e402c80f306aa0a0406d8223896619ac6698cb9199e330c65e8ca5263a32ac15182d122d6082c18681ff1f1e17bc1114287807e045c140818f1eee0cc400d90d684ff003425991f90a1103360f192430199098e32883f70a6109760068445022e395c7bb422585620892125c2bb1335092675680511a1d091e23492b2843b33e45158cfe841b08347f292e724dd0856136804116020ae49738a7a83ff0ccc8b6826283a313f41a541818cc60d2a08dc18b196d00462c3818f1f3211ac08d86e9008e004407081ff10e2009c1dc81d0821706ac125818106ea042a108c1bf10c505360c584f7059200840a68125077a105a0d7c36f033e15943c881af221507962268f21239e0bda0ebc043030e46420d7c009000e0c020bcc2bb2455053e31684f1031e497487d8fdf08ce1c6410a40ed89e20d0c0eb931108d603b20a4c4f70316459c1438520823b04044b140e785c2475a030c1911fbe2fb4365857509e2021c1a78ff506f22084030840101cd03b634b914e80c3021c1a7862f03222fb42ba8fdf181e0de4245825c8053021c8a08191018100961f88060801b10e40148c6f01da00340d186db189a3e1c61b8c6118aa4ca412b8c3e801b00a40128029029e30c4076843918de31dc0bc8c71087631d41648387186e047402282cb1392055461f80b5001a165459f411d98ee047462481a5189a052461b843b18ea0b2462a800d238630fa006c43b18ea0474624800d18d2055c05a84b7167e0fec166860309c105e6014843918de03b408e8c49001a31a40a78445043603046368465085e10ec63a8387186e04ac20940c181820922012c66b0049053e014843b0cf231d20a4cc6102630a8c7c5411da35a0092076c02913c1036e0c28575035e053c7ef8247040501de1538a18805300a433580770876148a03bc0290cd601dc21c876b08763434767804b0cde3b7420680db1aa600cc0768dd9020238847f18bb10efa067476b881920124b1c77240eda4560aec07640db832606348488dd91c5e036c1b340ed9aa6399c8d781510db636a41f18e2e814f34ac69d8d4300ce3492049c2a707d1019e0ad819f221620a43c8402980ee10e401481a300ce10ec36d84ff1f0e024c130800d1cb63a2c6a38e231d560a8c080830d05921fea049cf87034646b496291af1d56399c7178d5308c236a2039c0c9217a215a033c0770052068c04384390436017c59d88630df20b3416f80931f0e095c36d84170876019c03981790b6e072c1fc832f01da173c18e80a71b1634cc6dd85491c55029e0d180a7023a04c42f18d4282630a8c15a916b1aa904766e582a30239) (ReplayFast.packedGroup 6 0xb5e16b8cd887971bd42e38a7a8467015421542298a2e0f2a0e6c1cd19b507ce8ac92dc80ab19f464e8683199249fc20180410d0a14a4114927f00aa336c66c8cdd0aa61b9c0f940558c9a49fc1148685008214a402a84f5039b460c6724055843609b402081d316020ae40e68a7b0d361a842d187371846418411983bb00f601540ef83fb0ed23372114d27f04da0104278857104521a140468cdb198233ac294805105a215ac4b993091349100e6628403199d0f2e65f8cd919ba0b440d2905b22b20292114c04104da13c4046927f09ea3312046c2b9011906be09b8023079619f4114415b82b606ba114cc9d0d063324614822900e301c46674229997200d40838fe3033a067c6678cab0d0a40141144445888a30ac2078cda888b10142018c2c879704dc22286830796031c66443cb8c9a0f2c66244bb8ae2261a1e5c03f260e12ec02c84150f7a0f2c9268bcf1e85031e33e868519a2333c20180c719a9111609b86830889142620183a689ff0a9c17e44f5880636e465e4445826e008c33e8ccf198632e46528cd10d0a2f142d98cd485af145c672410d841e0ae494581e505b20b5c08641e5841e0ae40f24399a4ee21da011c023013e1a0c15a409f8046027c1cc43798ae241241bc898687331a0c13f4203817e416c21a409f8046027c1cc81fb04050d061a08bfa83f706340fd4203831a106c8d684f5032242440bc815108de11142c68202888b103427f8ee51aa611146d485038aa215ca27fcee907b70b4c1da93290419080e0c883db1a52080c9698fe11f1913d60c8864d17da3f7c36584730d461a9c04381790c720d3a1ccc0230d0604da12ec25d0a790d0640987830681000600083988187000406144eb8002140a272c0011e61113e000844e89c7000437544e18002357a25bc001241512ce0008f1488fb0004789446f80023a32236c0011b5d11a60008df488cf00046b2446580022eca230c001190911460008e3a889b00047764447800239d2222c0011e1d10f60008f06887700047864439800237ba21ac0011d69106e0008d02882700046a4440d80023ac2205c00117c510260008d3c880300046b143f78002359a1f9c0011ac10fc60008c3887df00046b443e9800234b21efc0011d750f760008f0a87a7000478843c78002321a1dec0011e2d0ee60008db2876f00046f543b58002367a1d2c0011a4d0e4e0008d94870f00046da437f800236321b6c0011b610d9e0008c4086cb00046414347800237c219fc0011ce10cde0008c56866300047394329800239b2193c0011ced0c5e0008eee862300046ac42df8002312a169c0011c490b2e0008e3e84c300046de423f800238e211dc0011a69081e0008e3c8233000468b411580023452079c001186503ae23d8b34813f1bcc00083dc8047008c04f8dd280fb01f430180d4813f008c04f80eb19963b340c68685059503ae0118ecd013e03ac011864d031a0b4c36d926123f203cc6ad8d131d3a38d4737829d1de503ce0c680f281d7332c011c09f004603ac65780ef04c103ae6578f870db649848fc81e10501023640081cc8047027c011818d040e0452011c09f00460232038c0eb1991008e4ce8c9d199e08ec0c7858b023219f434286ff0046162c099807081d7103c614408d813e03ac667899d193a086c16f8cc9062219f40468c29194a32f4025823f20a90c46342867d045330a465c8ca519aa01bc98e804b020a08a216fc58b0c9a10ac926868513a60b7c4eb85d119ae33642a88cdc85bf168451986ef078d08fe3bc82d110c103ae667809f24c603ac11f8cc481d7027c33e809f1992498c6628cd101d605863428cd4813f0004759827f013e03a60c6813680570b54136802a813f027c09b4069800231aa011c18f0b16046437f868504363e1c6648c291706335402586e705be41247ef816108ce16b40348cbd05a20c44011826505ea1722011c46d01d2008c1bc431185d2238c1bc42df99aa1934666872d0aa22d5c49a84e682c31a147c38cd519a2086c0c790491fbe119c3868069197a0b440b088510fce18fa038cbc5199230a465c8cd119aa012c01a825b0dce2a4c03882f523710b5602c91d285a7021c01e8059082a2e741f942cb8db635347148d071d7e31bc769803b081e041402586e700e219f476742b7807a3f5417887bc856b0004759429d8b6207fa130c67d04c10a066958cf71b76372c0ff8dc284c31a1436d8ddd1a5631246e88dd719ee36ec6ec86e7009600cc207810500e1081e93181fb8b1606449158087235a1a140a882f3040e080c9698f8d1fc207ec5f641ed811613dc271927c82c32154130905b19990236342858b011a0ae41d0816124fa0de48dd4161994a33243428cc3195633545c1864d02c207b466685510a7d07b604684f5069618dc15c858b047a12342458069002e0a049258bd905de0bb416c82d725a20d140f6831685031c1c1be92d084ff00046e7409f8002340c00081511d1a098c04f8d4884c7000475b409f80023ac404f840f044d027e3e58045044e012c08280011c4a027c6cf420d800239720fbc26d058e3fcc0fb81ed041a3d3417b83c325a109863c88855014a19540ce872b25a1097634b853a847f100c664423b8b163e1c5c18007831e001a114c6e700e1089e000904f18d5070e215844a82f70e9c8748c9e826f)) (q (ReplayFast.packedGroup 6 0x4ad207bc0f70879038e7c080e2848f161412342138426439a132c32d0669092e3b6839681a319340684233888206bc24c842f00aa01a415a82330826420c0c783b5088601bc1aa8fdf08de113c2e6816514a908ce0bd822f859a0b44106861d0959036e08b80db03ef1a0c10e40db822e110408b803f043606bc020849904c6102c15a802b045e01647f98215041a036c221806f058e07dc33d8529017e3f7c237844f0dce17341548aba845f0ad4015826d04c61264212804f01060854006820c822f045c09b422b8cfa02e2114c3510e41053e2ae839a807f027c01f8223029d068622081a08447110433e81a188863b3a0bdc1050ac5053e04f81178cfa038624c8005017310fc668409f890200fe01f84990a0a06bc04f403f834205ec24c8505013e00fc10d85a90932019402a82d314ea12b405c84a90062096c55c819d096e40141da40b98816083415e9083029d00fe24c8505013e16a40bd84990a0a027c10d8069031e045c6948229045612e401f84a900b23ddc24c818f022e34a407189b70c9a1b9c396855113ce0bd411189fc807f12640c781171a52038c01f80bd084a123c8098be109460064070850d069602e41fa422b93e20bd414342298c9a1a1a071cfad212e038a10ec6790959068633c81a083b700e491741a189321414256809e82f706840bd84990a0a027c0ed821d0cfa16a210ec4f7030a0ff433e8413030a13dc5d3846f055e05dc1868a47017e0af406d820d07c210d20edc4990a0a027c0e08499095a061427b858b25b646ec36584730d0a29620e7c435017e14fc1da41cd886a0ed4027847b04e906860bd84990a0a068404f41c1888637620d0c1a1035f19f42ed41a1895a11bc0af83b50826068433d8355017e140c21a41a1876a11bc157820d089e14b4833417b8932141404f82d308864cba066c023000a029c0664167831611bc08d84a4819b0084341840c814f008c0028021019a029a0adc1570229029e34180a6822b041c8ab81151c2d049608381a112a5029e0538f870316074c09580f312a2104c0b6846e82370c8c36686d32551029e7c380a682330ed40ad820c814f03cc2098069014e0ed470b8157022b12bc0d940f389c213ac1f840d9942e283c1c48a0c819b0084341802123f20c3c9308f8724e611bc0668451088e354c22684b51b510336169804f1ed60832010c6db0041029e20983b522ae01a2045c25b131901564dc8f2a805f067c05a80cc804300bc010867d0835008633e91f905920b4c20691b300d200d402a818b00421ca40ce817b035d015601a816702f6067c1da402f805e3414685805519f204cc911808b03a603bc0958c31020e096c5049271043a2872045c1d3023203cc08a842f04b6103c0838a851f2a28a202ac06521e23e1c11792230266087402a80d913650156677810312c500be02a808b01de04cc046802f1d1e389c0538f1f039a0f64158824a814f074c077812b1d8a16c4636822b12c500be045808d03a603bc095802f039d0236077818b09ee459c08d809900260aec09291c1045100be09980ef005e023476e81d304d60a840e0804b1d2a029c73283e31b4d07060e08c64811b023463a8107006a08ca046c5b103b602346308c3703fe16cc3428c5e805f04cc15d915f005e099476e826b98e6041c4ab82b11d2909960ed8c75020e08ce207884b1fc5076e2d8899b056231840838962839f03bc0e781db0316459c08d81490026146409282298d7648da0edce2d189a103c6c591571a65073e71682bb22be0264017818b189a041c2078fe3033e362a0e6cc891ada39e40398db68383310c0ad8c58811b041c12d82f112a9022e2068f87011a022c237417b89c2103c7f1408b85a601bc106808b04c5023609981d3057646cc0bd818b1392004c017846f0e52067416981af011a491c230801f1fc506be1b28f2b09c23f8a0bdd1b302660b4c0b3806f08de0236158808c82cf0d9423383b91e56455a046c42f0b622b24207806881170ac483387d50ec216c44d581ff07e1015601e926122ce3de415080551d1e022c15b8e5f1d863b1475284ff1c4d022e19f815b08d9015601e8f7905423e1c8b3926101160adc02a808d1c5a39947548f6b1db9023604681671d2e056c6d441678a2e388c6a3829d1d15023628b8e5a80ab0b443268a611c32393c69d8d9300aa396a045c46f041a098c20982d3053a01ba02ac509020602d421b880a800b332c0118137035e19f40028c9c802f1cac0ce89a8800b3324341800500aa074c326816700e2022c00b8ccd1956117488b408b809607347a7915b1999005e04584f7039e0a5489740058d0601540bd8b7f0ae219340b38071002e02340258cbd05a225cc050872b0f2626a43be819d208600143f39162802f01540bd816700e2012c2b884f10c9a07347a78f3b014206742de82cd05a2402c29e848d091632f42b884f11fea0ae492580170e0e0efc38d930b225211fc36781da82cf0154614408d808e13c47fa82b9069a0234400826b04ca3d0c0b382d90382492c1be83b12015059e0b3834482f71a0c0bd41cd8ef230a48798ca482f73324119817b00aa111492681cd144a32f41688685045105ee02a8445046649340e68a2508060b3416b81a5014a1e4c3f6817b1989100e92682b900aa2a0c31a864d0bbe11140e6908b1989) (ReplayFast.packedGroup 6 0x10fc768416382c6073633581cd00dd06a601e90f1035207e48f441cd8cea0732103d2bb05f20d2a030c9ed00c201120ebc7130e2e10ea0e6c1cd040e075a107c04f175e104a103c207008a04940c881791f0e4244237820d05a60ed42768412840f04940a8804483db098c2d882d283af01140e68227024905460c68150839f27a47cd89e6839b19d490d41b39c0210fc70841b1887e3782092c005024a376c33a827f024b04940d8867d036506c633581248353105484740f1888233b2006c00d059d02f624780f1017905ee82482670975056e2b884f1205a26a2092c17b000a12640ad81a9024a06c40d980ef011a49341fd81c198ee35548ab8daa8363001404e803d0db649847c392731ef20a840d882b7049238c46aa8e991b560f8c73441b1840e0c9c1fb846f070e0dbc1058103016a1fba092c1a902b605ec0028499013a06c40d980ef025602340e4812518ed06ce00283de83631b6c93090f11f0e49cc0aa81b10d060adc7568249024236ac1ac8ede836312cc1e98207064e11bc1f683868353056c0b1c163000a334a033c06708dd056e0bd81a91f0e05ec0d4867502b600f436d926121e249cc7bc81550542104c169820d076a113c105819f016a0c020adc67502f606a424c812b082606c4034841302b60ed20d8c49901e6062c848816705a5043623d810c8353058c0d0c675026d061e2d882a7135505ee7a882b5000a19d4768400d8e2e1c440064163888612b433a80051dc5045612c8152821b0fac407882d098503ee10481b080fb43c402180870c1e105402c807c8177010c4d0407b9f0e06a2022c43f0569001e33e8c74800b011403d8007000a027e33e8f9e808b01ec0348007800a0114083800705a2110c2b1840f10560f141314007817612640038005008a01ec083809f01f617a420780311fc606740cf81150886043208ac42f07260a6c4af40fb9cca1a0c10640bb813e2234002409f813e001402281070176103c2b182cd0c3a176a05dc11501760014022844301f504560228107000a027c08a840f0ac60b3430e81a0822b02ec4e08004821b19f473340fb9d2a3b740b88355222e3b5207ac405081e3be2042c56b0abe10ea03dc09f010a4cb4002807b0cf203d203dc005095201ec237820d000a021425582c709320aa433d83a1017e1b9c4cf407b800a01ec13980f5810a12aa03dc49916020ae402083cb04da29ec00280070c9a0214255867b1f861c1c03d89b70c8a077a070c6831c5902ee04283c48173023c50a409f813e19f405c8241000902e604f80b90cfa0014022803985a6083401c911b219e0a940ce819f1ede0ed43c69005012205ac20940b9813e0d5433e867b000e12642cd8045086a034405f40a788de138c916409f8bb60012022c045000a001c0e040858886001605386db0009007e22c8412800b007c33e801f014e0014042810700ca001c24c80b90a0a157c04f83b512fe04ac238841308b228c433d859c814f007c33e8136810b007c022c67d000e09fa00fc00500ca001c24c8085008a1b6c077812b0176007c053850501ea11c44b040a7813a12640538ece817710fc00280bb020e001c24c8065010a0114077812b0db6012c04e80a71c5216ac73082bb12ae0ac4748404580de0214002804b0176041c02280e10abe027c1da818703ae08342d5909105a50386022808501720b148d982b48173027424c80a70569011621f80050176021404e8499056a029c02282c5212227240aa8413022a0ed204fc15d0365021604e80e0801b2fac74d4005813a126404286db000a003433c80b8801b021404f86db001a30a45bf8b83199e49fc66284f5018f09b402382b9041e043426b928b01f5027e09a8085801a027c042867d01de02e2006c00d02c61b6c61486830db649fc662809d018d058e00681358db604da006c00709320214282809f001a04ac2388c49186e1164919400d845647e415b92610d06003421f8eaa801b10fc733800d1db9027e042806904ea04da042c09d0932001405382b518de47e415b92611d4e39847148ecf09fe1a0c7664007800e1104042867d013d04867498d4f1c56398c1f18da4813f021404f8097026d027e04281d3013a027c877818d022f11bc0c180db863e032e1ed8412807f47e40344007800e19f40424007800e074c04e849900460ad40e9809d011e01a406d8435010a00fc0138f690f261fb45fd804f0816126433c805502f6104c33d80bf0aa2136406583b4804f0b34168861d0419001e042867d022e074c04e84990046023c01f808501b60ad44c8800704da19e4209867b017e154409a805902423fcc13682c70cf6104c020846f21a208540bb80270862073a09ac40b09320734212853903d9045e04280db0cfa10d2042c08500dd02ee04e84990465021621f81d3013a12642218022800f102c05d800705aa00ac04283b50a8a013c1fd8a5081b70a5433e8117031a036c08b8295013a12640e9808f0046104c09a83b5030643ba09ac13500d2058c3cd8f4b213e025c18f844e852b01bc08b809d0932074c0478233887e008a08bc0db03a6027401f8117052a1a0c119429583a6027408b803f01b608cc33c809d095a045a143c67d1ea1036e0e9809d01b61264047802304eb47e47a84271842209c20a5c097063d03463a080d08217052c085426b82ca)))) (q (q (q (ReplayFast.packedGroup 6 0x902004c0c7001200dc22d811f04f20314015910304c6013c1da827f095a17447ba803902b2067c3c882bd0c5a3f3c3d483fb027a4ba483840c7801200dc22d811f04f2031410d826d01060fec131804f081636e4063820c805720fc01586e88013002420980c5806e309411140a78b761bda051c005005a0f72020c02d0081020669b8d7905223572022c5db0cfa12e402c80a324621e5480782410102011401b8009013a029c11d846f0402110c13084510cf611d416540a78972016405192310f221e1c23782af02ca294a051c0450769020604084b9008a0164256861d1f860b341b58f690f221ea41da81a7027a05942374081808a0ed425c80592462069c3c887a908de09ac1064045806e02741208081013e11ac80285d503120114354810f008e1aac596926c813f00242094081806e0024209858709ee11ac8114059813e01a201bc1fb000a19f42064027805a31da00cc84f0032042a00ec559056500567e084530a3900260d7802d07be002400e85a8801312b410d801d006e031401382d30012013c0288185041a029c31682bd02d61e343c287c70ffa3d3c7a982cd219208b4104836b08de0abc186876f231a0eaa004c02705a6076c034840b02d6058c00e803700b210648c08435034a446c10682bd0c5a084c0f987910146441c1668009219208b400a82030f1a1e143e3886d076a0dd42379143055e0c348a680808407007401b80c5014d07ce01b80c50405009e01381db00d2058c33c826303e6137402741f383e63d4a0edc04b003a00dc062827f0202076c169821d04c6096c035877b04071e1c05341db83b6087413141db803a09fc0bb822f0202012c01b8f690ac61e5c3c9885d0efa01ac2fa8652830b0b447b390ce803b00742ed41239322102c15a83b50b0e06148dd830708c618a4607401d8cf2048c16681af003a00dc2ed81b505a2098c106802721920b4c104825b08de076c157830d0f8506d60d781768247110c09189c282ef00b41ef4123824606bc22082b5003a3da43cb885d0f221e1c0d7846f02ee294c154820d06aa19ec1014123835e19ac1ef410ba0e6213c5d6834e81e7392c71a8e4501fe38b2020c0051d8d0076079867d00d203cc33583df08de05dc0b1812301e6031400e8041009e106483692e917c20a7c23780c507b6110421882b4808311bc06280f302c605dc00e82d3055e0c3441f82630cd60f942e88041074e0fec836832514662ac415e82e7041a0b44574404184c617441f282af061a05dc079866b101620443e987f910ba0ccc120820d0b0e19ec15e862d017e084c2f28651075a2b5200ec40b107e098c2378123043619ac04e82c700821374013826d25ca3fcc027867b07f6007437b8f7b0ba20e9c05f823721a216b417b880b10220c2432082e50ff221743ba8c230cae17fc1b5874b0e860ea2079c443095600142218ec50886297463a40cb88de372c52e8c60803f106c00f82b4810b042c1c6405586de0aa43ec401f881a14547a8805322ca010c238801f00aa109c4518085025609fc0798a22810b0b245629165001e025c0d192c5036a11bc2d3820d162e0a8c1b7837e80ab4594021801f08e2014c06581d301e604ac02a86770109032e0658bf104fd032e8b28043012e068c065846e84674a241708270810b02142ce8a3080ab01542178a22842b010c09b41d780ea1f4c18541cd887e0db20d0c33722a60e4a030c3e9051a10e2016c66b000a00b476291df005a00140308ec481bf0014664406180c21fda049c1cd18dd00b601680678cd6176a022c871021e1752016c675005a03a4335804480c33e1c01640458cea00b4037813700c240e40224061805a09fc037809d086a01841698067076a0114021819308de46441f6820c80cf037c0224061805a0b148d98044805b19ac0378443005a068433a8061012500b60028215034219d40168093009609fc0228991081613c42b781d706a60ed4033820c8127024c33a84128127024c00282158cea1032049c0930cea10d2049c675142a024c01682170089024e01680930cea00cc025843504fe098c080915b09621e443c982b50f521df488a806b076a096c1698443053204da049c0930cda104a049c093000a19b42064093812600b43368a15008a10d42c382151322102c0eb4217900e08561da828d08dd024e016866d009610d413f915b09621e4415a87a9222a0ed450a818b20ee4244106809305a500b6016867500d1075e18383710c6218bc7de402d805a19d40378a150826013c0378051008a06a693086db24e60834169846f07c60ed2092c0b502ae48d2016c5db024a001401681a918da31d461b8c4d0b2219b46248c730ce216c463c85b318c106a600280631992334403192530845018e0d48fea805b04940348005013a1764099840d00de04dc209826305a646042d88e47086a09fc0d2841900c6391c043845f04ee016410a8217005a460401e8b390ce611bc1a4872703ae2d3210ac45f0912460420c846f064a0c341588aaf14b6129c1788bd2805b00f4939802c83f700142218ec4839b10fc63a41258cea12b40924163800a1032092c12524fe1b6c6144125800a01a426e840c800b001433e8124800b00140e683de824b07340028ee3042a07340028163024a0f7c7718233093202740fd4233839a0014092904f042b) (ReplayFast.packedGroup 6 0x64c8c891b30542046413f4063804e00ac0048005013a03dc06f819300c6028c84880cc80c7018c06f4045804e00ac0048005008a03dc06f80ef01be00ac004809d0236028a022c08d00560ad40138f8700890236022806381de009a022c02b0012332c0228009184a30a2013c0270d0a03a2030c1911a52137c8ea403f811a160c04f4027807e009c03180e900c200b436d81850b0638cc6dd80d11c61029e01681c11bb500fe01380a7007e032c014802d1bb63b9c76f816f1d31032e074806100c600a431d803f0432009c0158009013a03342c192530196034408b81e124c20a02065c0290c76060c7578ee124c2044463c409f831640fc0a4403f8d0603a2013c06300c203a4053802d000a009c01f8ec701e625f40c88005005200b476385911c6248ac31d81331dbe054417885b104b600dc5228e98807f0184074809d03a600ac00480230b22009c031897d0d0605e401f8e2d1c32027c711403f80c203a404e81d3005600240118591004e012c0318029005a18ec341815102f200dc0c181a70e5a00fc1688a610222396a013c06300c225f482781d301c2009c63c8c4d02f2032c1f08c54804f413c01340f3883a4082070c02d00560024002809d0046322a031c12502960184074802b0db6018c07083d101e638a4016802b1da205de014802b02223a9a079c67f00563b32070c02b01d2049403086db0a4e029c03180f301c200a4016863b0d063cbc7968e9f0e4e1c4c15883e11cfa0aec099861115c103ce36d814b005a00ac2f481771c9236fc2c880f282ef00a4016802b04b616c40bb8f3300ea3a820bbc0290b62096c0a5802b022205dc2c88dd282ef00a40158ef71d3a01d6389822480c703a403086db024a052c01580a514ba3f5493080630d0601d46df82a11b8a378417e8dfc829700b40158009000a02740118f1c82630ac4292412581d21a1407480610db6029c0158125009600cc080915b0f261df403581310fea1a0c2ac8e4b04b63cba098c02b06b904960748683014e018407481310db60492098c6db005200b40158e491e661a0c750816f1e5904960928fd524c20a840318029005604c47258f2f1dee13fc73f4131834a00a42ac872d02620f2438983990eb104c60158e1d1d3e3a7417e8e52824b018436d80a7005200ac6498c4f191e16c42d98c6281d300ac15a8061014e03a4034803d24c21b6c8b383db08dd046e36d80cc81d3029c025806101d200a413f915b0f221ea40bb9115076a062c84882d30b56083415d846f02360752074c061014e074c074802f042e089a074c02b0012027401180a280c3011403080df0d0a00b40048cd30d0604940048c2901d2494c0048ccf001203fc66241258b0600b40048a5d19a633540688cae814f002465286db0826029c69980051a9600a40168d550d06494c6a88d4709fe044469d9261186d029e0158d4c814b00ac6374075805600b4700402980de19f40144061805600246654029808a02940378029005f00ac15a4029a35a00bc877818b1b0a11bc8fc82df000a0edc23282c9236600b4234821b0432027403080290cf2029a017c2c9236647e40168075078e0fdc33d803502020ef404c802d02aa062c2378387061a0f240174075859246cc8fc867b00ea0fc41f790ef02aa062c23783a509d2067c200813109e208c42044075a3f201d4877818b08de052c0d082d106663da43eb836709ca1eb409240758f221f4c03a91f908de0ccc877818b0312052e0c5814a83130cdc0648392814b076c0c480a500dd076e0c484bf001219f4668410b805a042a0ebc411003106d62788577109206445f684bb098a137c297825c83134cbc169418580560024002809d1c820334721402b80563d420c1cee11cd63b9427f8eae805719f401540cf8202033a0b7c5b10b65058e11e813d0a75056635184fb027a090c29d413d89f61c0c1a5412d8d4e18e411a407d80fa018a08fc43f1e71045e6e68c49025a36ea087ccd30ba2333a085c00919a503b62038fce81bf002406f40e980123352063ca4d101a291a015c009026e00ac0c680bb043200ac7a8811721dd02ee21f80a1897e0b4a015c0a104fe00ac13a80ba80570014015840c818b36e402740bb882601a4258843481433d440219164805710fc03780450142083401584fd0461029e13084cd05220d1a015c02b008a141416180bb0331029604b8044814300b41ef804523f201a41688045059209f4015804b01421e443d480a508ee09fc1da844f13690296015827f08260b4402580a10f261df43c887d3008a102c8fc82c9010e05bc8798101006601ac12a80a7018a115c51d80a4818b1f4c03a8003019e075c005828b071611ba053c04b0b6a0ed2052c3fb043611bc19982d30cf2210c42783af014d027e2038db8808b002409b403f8cba0292015c287005500de6d58da71b3a1b6c0888d8a805700ac2098009026e1b6c1698037076a3d4401f846f063e012c01cc3e3041900de0c185a4805700240748009031a08aa004c5db0cfa0024034809f006e176c0da864d0012011401580ed048100ae1348037013e002402281f7005615bc2358bab108612a42148031036a19346dc82911ec2174412a89d7041a0b4c96481e4805711042ed81b51d4e3b345098291080e204c11f8db90f3242bc1984009818a00b41ef8009018a)) (q (ReplayFast.packedGroup 6 0x1ea019c01f026e00ac02b8033042a4424031846f034645942278fdd041a01bc15589968067104c13f802d00d20404015801f026e068c035803300560224030403380ae007c09b802d005604ac019828f07bd00ce02b802b00664464036407f85560a8c0504063805634bc431806280db02cc027406b805606fc1088d2f00c7013c05983de80af01ac0318413003e04dc016802b03460b14237918905a601e4094830d0656015c2d3844f135901ae00f8137059201ea031c27f005a01a420981010056007c09b80890346015c030c207089e257202bc4fd037e02241a585d3227602b2019c01f026e00cc016802b081626441328057009e02cc1ef82e3015a44cc1b1835f05ed015e01582650112102c4c8805f090642ac3b5821123161be42f0824d06b60d7c35080d50702030a019c263005a01a4015827f082604ac0d1820d23120994094835b06c60d7c17b82cd05c60f7c059804f12da120c431821107f6173c1e682ff033a0ed411c83e702ae02d416982b504b649543d787ab1ede1dd43cf90790c02088406b402fa156083200fc08f2436007c0168069006200ac1da846f035a113c0b2820d055202443c687851ede3d2c09f401f8056007c13f928d0481007e02b80b900de00ac036804f003e083417581410609007e016806900ae02e4037802f003e0b4c015806d009e017c019843500620a9410580910f0a1e2c3e8900f050a0b34057819d205e103412084f708de47141ff80be8067015c05c806f005606fc030827f0166013c1828879041a0b34019815502d6463c2094033805a01a4018803305a60a949094061837e16e41194057811e14d41ef4033895a007e00f867b017d007e016806900564294106846f0552294c3c5900f03a619ac1ef80b3009e007c21a917107fd007e016806900564294106846f0552294c3c5900f03a619ac1ef80b3009e023c2058991003e104c6338481058e02241a783af21b216ec18d91d8803f0f240e98101006607ac0f1840d067a0eca002c005003d01460028cf28097001467c4045800a3272020c00519dd00f60028d0e807700146184039800a342a019c56b254900be0b8846e805b014c015c005083500a601980ce804f00146844019800a341200bc0051a0100560028c6f00a6341a008c449166900266838005802e00240138005002200ec017846b0072160c36d803f24a6006401d80290c76009c002802f001200e436d8133002e00442798e9324a6160c235802b005a00f493090f11faa107c342851105e2020c03f8127002a015c2f28a871af238b40ff8e808077005c0088683086900be0138005005e309401c402f804e001401785830073005c0088434805f005c004802700220dc421a8017004e0024002801101de1b6c9298019805e012c00c817902410066014863b0266005c00884f31d2602740e48019007201e44c289e303b2258a01cc017005600444d98985010213bc8ae861a805f005c0088c708033005c0088dd4802f009c0048087000a00a4016863b013a15bc278801714be06d41a586db007e1a0c342924d004a121c262912906a21c8c34986391ec60aec01789a911ce071c1e085c2802f002436d801700a20024002802720720b4c209801904fe201c0bc846f00720ed200cc029002e006403082d3001200140139039082601140348063017e0104015808d0ef200ec02881010b5601ac25e820d043e0ed415d818b08de05b4063408d801200ac01380291e9e1f4465d820d02f20aec13f8f3b22a606744d883b480c700a4158846e80c30b4c2378009000a009c81c8061001200ac013841303fe08340bc827e80c300640048005004e40e401484130b6602fa022c017008a009c00480052072104a022c009004e01440d4401980121b6c1698681008a009c27880050012091c81c832300520064774404583da00a200cc46f061a00a41588009005618ec0ff820d057604cc5574017802e0064341804e80831c4c2374019802e009c27880050ade00240438029005a18ec04e8019009e00fc342924d0696009424384c522520d4439186930c723d8c15d802f13520df48fd81c6805f0ec45ec8296804b058c1a54019802e00240028027005600b40da904f02f20ca475488430189005e01384f1000a15bc0048087005a02742428343069e3fd409e823d043603040128061003100260148a1500220024666800514be1a0c0178027005600b40048c29199e043c267801701d900be0048005005a009c0eb8cc48057042c008802d1db200b41ef8027000a00fc01681b514be40e492683fb014d009e016802b1da200ac0048ccb000a0044014802b005e01040138c8d24ae498434186db1de239ec79184ff1c89009e017800514be009a020c02f0022019402080271d250106020804b005e0044014802b008a1b6c0778e451ae20ac42d58101061a39ec15d87fa808b00bc0328026808300ac15a8005002200ac0208a5d14be37ea020c6db000a0044014802b004e37ec6468e450d06164479181111de1009e36d8005005615dc3419251014a3b3401581771c6a00a40158108800b00ac0028ebf013a00ac00480410236037a008c009011a04dc0138063011a042c02285270056002404e8ccb049e00446558caf22b61e5441b853702c1023601380ef00560ad4031802708d60afc02187cb08de) (ReplayFast.packedGroup 6 0x262032c06900ca002402e849e80d301a40048007020e09ba034c05d00d601a4004816880d70174004819880d300240344065801201740cb868b00ca12642388bd112ed0196004887b088201ac047806480d7023c24c800902e6065c6a68103002e014c886406989324432032c0170012066c54e4063882e054a030c0090005017602e928f002d017600b84fd037e006c0a980ad05b60062015c01700123d6c077800f093900860448017804218340158675002d00f6099864105ba0d2a00bc017007901663488abc808b2d447cd8b4e80832b5c7cd84ca80771cb44318b3b033a0b3402040398a0e0e02018c6850ae219d4018402381120d2a00cc417037a0eec0564015882a14ca004c01500420054306843f00461a1400a8009002a00e400c8045004206441bc80228073110c01c403189e200940ac812d006100e601c867d004500e600a860c806340f40ad833b0e71005e00b8030804700ac00ac015004600e41bb402380724654044803b027a008a01dc561002a001201cc21b0b0206dc8ca8039002a0014805873109e200ec895808923324a2416d918907aa40f426486a7144e0e8a01dc1b70b0244ac1ea8039036e16048de80050a821cd4895811300ba469a01cc1b70b0244ac8cc918925120f5401d8c91078600e42a0403b8b0206dc8958f1907aa044c01d40579d3a3a840888e1e807716048cc90df04bd00e627c844b09a640f200ac21b0af5002e3968038800f01a4003867518ed001e034868500d200ec003800b0cfa31d4025864d011231e402c8c4900ae2fa459d90ab0d0631b4639856b0dce0bb4177843f002a004c278801f0cc60e0c1cd8a8d169e0d442f786390b462d2a02cc03b00d2001c5b2857b06ed015e634803b0c9a01a4003800b00a231e433e8c7500964624044843f002a13c492680250d060e0c1fd8479092631cc21589a90a3e436c26984d11022217496e82cd0156006c007839105e607747bc80e5032901462e987071329002e01d8069000e012c8c4864d0afe15f42bb800b0ba6084427e81bf0e0e02b42a182db207a1a8c1bd400780d21a146388c790e5a001c2a2803b00a2418c638400780d200ec0038c4918e2193404486850896139c63c83fb0e5a15640194051800e3124638806900761934044805f18d20144342868304a6139c63c8c730e5a15642e88b5280a3003c003806900160164614803f22ca024a003c069000e00ec21f80150886193c614404190b2416a005c5451892002c01d8c3f008200542b885890b0631c463c8c6d0e5a4ae441c883510ba1fb40288c6900be2cec43181cb059a03e49338f3c80a343a43418c728097071494d4041937e30fc624800b008200540288c7101de30dc025801d0b1e31e2028cc3f1892010400a800b0aee03bc025cc6d187e31240ae8c37025611c422c810303322812020c00b0ae216247c38c7118f2007461b403988f614ac8744035811206fc2e981d1015a0a4c26040238e720714011403393d611244ee403188860112016c4cb15861d34573402997362e345c38b9101fe2d8a013c027031a000a013c097004e036c01092c50005009e33e846e80470f0c05640218cfa00aa00cc0870112011200bc43f002e1b6c02540178042006401d800924a61a0c00b811100710086004808f00461a0c01040198056006420f8065087e47fc00a401980ca00a401590f10c9a01f404785050326062c01180210842493400c8017004e01044268050805310fc00a401f9f36425c894401381120d3a005c1d30007007c16981350006002c10682a908dd002e047801f00ae0b4a001c08f090200b4034803104fe00cc0b58a530f12040400984570f3e00a400190f9076a002c058878b201e1e347b7808f003e0b4c27b846f006a0a2410680578056429490d403586d60452019c41308de007c169804704fe00b4034808f00660f7c009802b02e202cc50a804f00de017c852820d0552468c3c687850f163dbc7a5900f00ae0b34057819d04d600d41da40579f1e0a1407d83b4806b0904015846b200a4b3c206819d205e10d2019c53500c2007e009845704fe00ac237805300d2007c15a8175006a0c340808033000604dc3d1879b0f3e068c7b78f4b0f7220bc10680630546082c0ce908d076a01ac21a854d03ce3d542854035803e0ad42098035026e08548b28f50806b090400fc02b00a601a401a846f0026115c13f801f026e0abc0b891a30f1a1e243c58f6f0efa403c019841308d61034346804f00ae0c140ce81e9017e19ec90d405788de0834189836b225e113a019c2af025e468a00fc02b00a601a423782190026115c13f81a3041a3e1c0318413033a05b4186810100061e8c3cd8f6f1e96007c0379319076a059c0698148803f00ac7c3841303460834029806908de053403983b4802711bc00f81370056068c106807f005609fc00f8137034608342378033086a015c16482c500de0b4c1f683b5087e0ad41b892a922ce004c28c405784fe007c09b80630056068c02b841308de05b40168069020200cc21a806d076a06ec8e182b50a9a01e419c80bb08de0864186807b1416203418e835701b101ee978869f06be2ab40fa87650b3101e6237841321222804169807925d501b600f81370056068c1068057082611bc016806909da018636d82d280af007c10a813722ca))) (q (q (ReplayFast.packedGroup 6 0x2c01a86831b4d00d600b82a70416007c0ce806902aa1a0c029800701de00d40c387bf1e960a0c09d80b51a8500d601f87af1aa202d401a8138807f0a9c1058f6f051200d61b78e94801b04dc36d8017001a04dc001800b006a3fec237803f039a005c0068137000600d47fd846f007e068c0298007031a10fc198823f09da0fca01fc0170346002c02980071b52111c22884ed12f500d600b80430346002c2378035041a11bc02180771dd200fc0058c7c807f0dbc95b87af1ede0a2410582d2806b36a422384512652354a019c0c9061a1e8c3fe92f2804f0cbc8924019802e017c3969312801b009c09b400b802e0064005800d251a1202015c01705de2cea00cc017258a0036001800b8d0a19d401581af002e014c00380190016104420e800d0037333c666801b19a900c67538ecd1d9603fc768402b80164cb48ff85af0033005c34181a304ae0a1c7668021002e002c0188411050e068c12b86db0d0619f443481330e4e00640158035028603bc9968053000e19d40348449003e015c0a2802300b20c8c019803f05de0bcc92d403f871e1354769403386c20e7a018c017050e068c12b86db00161a0c33e8869258a03bc996826500a6001c33a844b00d2007c0a2802305fe125c0188ea702123b42018ce2d1ae63a7c79785b31bf9007e00b80a9015a003c998401b998a03fc66940118e2200b2006c0170aee0142005c6850cea19f4005801f00161a0c015805d0e7a19f4018803f001a1a3c34c87210036011400b84950d06014c00380330021011600b859704ca179460d804500c6304200dc017035602b417786dd03bd0036006801700ba00fc005868300a60b6c05681ab00e5003600b806504ca086c015834500ba00fc24a803100161a0c39e867d00a6001c00685510066004496281ab07ae02b4174804d0892006c393801903be164c84b83a103ea0b045a38ac5158e1284508401b802e00ac02980070cfa017439e8683001600c401f8495001a00cc00881ab23ca006c2a883d700e2013600b81ab040a1c9c7c0839a802315442cb81b30e5a00440268de50dce4caa026c0fd0aa200440d8806c8067005c2a88053000e074c0838597009a103c373803326561cb477a80791e01013600b8053000e041c0e98551009a3dfc77e404d802e154424a8053000e11ec5a48a37009a03bc095400d802e1a0c132803f0bca00c4005805d0cfa014c003800d0b2e0114083856b00d6018c79a871108823394077812b0e4e2902031c0170ad6014c003810704ca1794373806300f6174408f407b8dce15ac77d80798e22073a035cf231de23c9c37385d100c7153c51e400d802e1a0c01f8053000e017407a800b0cfa4b140d580ad059a00347928ce31e463bc47938e7b055a026a006c017035602b417491e500360f5c341803f00a6001c02e80f50062002c015873d0cfa01ac224806300f207f40a387271d2600345908acf070a2c6203cc017005606ac8f2801b00e3018c0fc850080d7005c0d582050e4e3e040a740458b2e37ec6f18e071c123814388855d0dce1744022403f802e00c4005821b0056017439e80650cfa09945f886e1167642ac1a282ef05d201c4248803f10be01aa018c0170016086c015805d0e7a019433e82651db600c45f886e1167642ac1a282ef05d201c4248803f0aa6151c7014071802e1b8410d86950d461a9c31c84c6807f005c010859700be0fe491f82510dde1a9c349862504520e741ad824a8063005c02e8edb00161a0c13280530bca00fc018807103a601ce2cb81c280e3005c24a807119ba4b146f44071802e3b6c03892c5035633ac05682cd0e4901c676d847b0b2e380c70785470f7500c600b800b00ba19f4029800700e200c475c8e028063005c005805d1db600fc0398683035602b41668373010a1c9401840738cfa0372038cedb1b12219201fc01700a6001c7998f05048a360c07780f08017005c341805d00ca19f41328053000e4a3401f830705fe01cc0058edb00f201c46768e151b123c1203cc01700be42ac1e783f880e3005c02e8edb007e4a34341849500e233746758cb508f617445988449064101c600b928d0cfa179c00b805d1db619f402980071b120372008c72d080a11ec0088b48809b3cdc6748e0d1b123bf2019c04d0219002e039802b00ba1cf433e806f002e1a0c132830705fe00fc946805d00a601e42a8800b006633a4038872d00f6125421580eb19b501ee01d80168067005c2a88053000e3b7c6eb872d1b1200cc2cf8ea8801701e422180170aa200fc669800b0076331203cc03f00ba3932039c0170d0600fc946805d0cfa2d6c7638ec11d86005c029800701fe005c6e88ea50ab200ea036c72d1692290c0838de680d715442ae8dfa80cb005c02d81bb015100c600b805d1db619f40298007003e3cbc6be82451dfd00ae00b82e1037a02b200fc7f71d89004e2b880210d0a004c02e800909e200940ca817a8027008400b91890096099402e86db0d0a005400f84f10ae2004c0188ff500da016410d8b3b068a0c8c1778368802b19f47a8801500ca00ac92c8ebe8057107475f4015802e01ac0328009005600545f48007025637dc6b58f1b02660f6408e406b80d64242015cecd002e0024029802b000e374c6a68ea722ba3b42034c069002d01b600b82ed05e2496a034c0950c86) (ReplayFast.packedGroup 5 0x110c996800d00ce005c0048863033a2cec16690ab001a002c237801902be003c00d82a905f60054006800b088611040918da88037005c01780088033005c00a8009043637b41eb800d1f320902007c00d00160e940af80550811002600783df0032005c00680150012023c02980070cf6013c21a920901fe02fa00cc679001f003c255800c802b000c009c67d0023176c006400f88860036006867d00de005c0068013002a18ec33a80090d0a1cf400782db05de0ba400c86db0c9e01a400f872703e2009400d801d005a00441ca401d80ee393a00dc713005a01dc1588e18803300343428cd5004600340098675001216446668cd300323322007c0170156003c00e802705e23de400d401d802e00340568b3b0d061a1400980150cea086c004826500a60f5c0f78fe900d20072013c017001a02ac02d8049015a2cec0098009002a19d4342868300160bdc00d80ef0db6068c32780691a8a05fc01280170c76002c029800709b604844f4854b0061009621f8ed28037005c0298007001a004c3428b3b0035008e00b8053000e00340098685003719d40048683003500760148b96802b039c00b4013802e004c0068053000e1a143418675002a006c0068685002633540108017001a007413286830cea0054005805f0396218c10d80270df24a0c79e82ff004648fc22492530dfe1b8459d83150056009434284e7002600cc2a88559196100ce00b925300760e6c763850f093500960098ccd002b008400b800d0c76004c3428675003a49342b8868304ca012c10d918909e23fd41a280150706014c215802b167642ac6578ccf19aa3324174856b0dce1f9c02040158042005c2b884f1004a493400584d3098a44a48248351032a005439190a906324b2a00ec42300270034009801700421b6c00f80690cea1a140d180ef0c76002c01982f31c3a081c0cc8015003a0e7a019c0170042007c03486750d0a068c36d80ef00163de400780ab0df20bbc01c8e1d033200540fa801d863a05f48948026802b008400b83510a261c8c02c80228027005c01081a3001a1b6c07782650016014c0038683003e00d40098015004e00f413d808b1cc9004e00b803500d205543418685034603bc0058053000e00dc0098d3f1d0a371c72a82b10065004e00b8035034603bc69d801700a6001c12d85b1006a1a140d180131b9201d46e04013802e002c07781a30d0a1a0c33a8035006e18ec0298007007e3a6c72c8111003a39447498be90256004a01fc25b0b6203243d08130806f36146908d991b2e05bc6c84035802e19d43418053000e002c1538035007e061c3df87d120f20b3459d8036807f)) (q (ReplayFast.packedGroup 3 0x1034029800704b6000418b834107ed000600b8435002200242068053000e000418883030cf60fba000c01700a600242168001001610d4008866b081a001c08287ff001e0ca4175867b0e7e262c757400fa65211ba005c00b0769003621a800f001a005c0048053085e0054206820f000d005600b8021247e1f1459d886303720602007c679002100361318017008e0044163866b0012014c2f4842f08aa02dc0018017002219ac2f4800908aa10340298007081e10d4002818f001a02f433d8317077a038c219400d802e004433585e9001211542068053000e103c21a8005031e02f433d80e317e62aac7574009801a) (ReplayFast.packedGroup 2 0x1300c2004433c801700020024029842f0029000600682d3002e014c0048435002219ac002840d000e000400183df04c6013c0c787ff060603f469480be8003005c21a80110cd600242068053000e000423e8ea9060619ec7704001802e10d400880090cd6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27990 : (runProg 6 (evenMask 217) (s27990,get4 s27990 0) p27990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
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
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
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
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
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
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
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
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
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
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h88 h94 h98 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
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
  have good : Claims4 f s27990 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z826,Z4906,Z826,Z826⟩,⟨Z1825,Z6570,Z1825,Z1825⟩,⟨(R Z2670 u56 56),Z7477,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z191,(R (R Z3988 u8 8) u72 72),Z191,Z191⟩,⟨Z1053,Z5370,Z1053,Z1053⟩,⟨Z2197,Z6857,Z2197,Z2197⟩,⟨(R u120 (R u88 Z2903 88) 120),Z7623,(R u120 (R u88 Z2903 88) 120),(R u120 (R u88 Z2903 88) 120)⟩⟩,⟨⟨Z576,Z4508,Z576,Z576⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5603,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2322 101),(R (R Z7128 u34 34) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3138 121),Z7794,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z698,(R (R Z4767 u8 8) u72 72),Z698,Z698⟩,⟨Z1499,(R (R Z6063 u34 34) u98 98),Z1499,Z1499⟩,⟨Z2471,Z7291,Z2471,Z2471⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3708,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z901,Z5002,Z901,Z901⟩,⟨Z1863,Z6698,Z1863,Z1863⟩,⟨(R u120 Z2691 120),(R Z7519 u94 94),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z4080,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1095,Z5425,Z1095,Z1095⟩,⟨Z2227,Z6901,Z2227,Z2227⟩,⟨(R u121 Z2939 121),(R Z7721 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z608,Z4588,Z608,Z608⟩,⟨(R Z1356 u94 94),Z5715,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R Z2379 u102 102),Z7175,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3205,Z7831,Z3205,Z3205⟩⟩,⟨⟨Z728,(R (R Z4813 u8 8) u72 72),Z728,Z728⟩,⟨Z1516,Z6158,Z1516,Z1516⟩,⟨(R u121 Z2516 121),(R (R Z7355 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3776,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z935,Z5040,Z935,Z935⟩,⟨(R u38 (R u37 Z1914 37) 38),Z6771,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u120 Z2780 120),Z7546,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u65 Z450 65),Z4288,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1128,Z5458,Z1128,Z1128⟩,⟨Z2245,Z6967,Z2245,Z2245⟩,⟨(R u121 Z2973 121),(R (R Z7749 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4688,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u91 Z1391 91),Z5793,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2433 u103 103),Z7224,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3264⟩,⟨⟨Z766,(R (R Z4847 u8 8) u72 72),Z766,Z766⟩,⟨(R u91 Z1596 91),Z6390,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2585,(R Z7412 u94 94),Z2585,Z2585⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1013,Z5320,Z1013,Z1013⟩,⟨(R Z2143 u34 34),(R (R (R Z6829 u34 34) u94 94) u98 98),(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨Z2843,(R (R Z7591 u34 34) u98 98),Z2843,Z2843⟩⟩,⟨⟨Z507,Z4404,Z507,Z507⟩,⟨(R u88 Z1182 88),Z5497,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2265,Z7021,Z2265,Z2265⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7765 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z677,(R (R Z4742 u8 8) u72 72),Z677,Z677⟩,⟨(R u91 Z1427 91),Z5862,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2449,Z7266,Z2449,Z2449⟩,Z3293⟩,⟨⟨Z796,(R (R Z4878 u8 8) u72 72),Z796,Z796⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6539 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2642,Z7455,Z2642,Z2642⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3642,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z830,Z4946,Z830,Z830⟩,⟨Z1835,Z6614,Z1835,Z1835⟩,⟨Z2676,Z7481,Z2676,Z2676⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4004 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1067 u5 5) u53 53),Z5379,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z2205,Z6865,Z2205,Z2205⟩,⟨(R u57 Z2917 57),Z7631,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z588,Z4524,Z588,Z588⟩,⟨Z1307,Z5636,Z1307,Z1307⟩,⟨Z2345,(R (R Z7132 u34 34) u98 98),Z2345,Z2345⟩,⟨(R u121 Z3149 121),Z7799,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z704,(R (R Z4789 u8 8) u72 72),Z704,Z704⟩,⟨Z1504,Z6070,Z1504,Z1504⟩,⟨Z2475,Z7306,Z2475,Z2475⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z5015,Z907,Z907⟩,⟨(R Z1867 u98 98),(R (R Z6721 u34 34) u98 98),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u101 Z2732 101),(R (R Z7525 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4112,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1103,Z5432,Z1103,Z1103⟩,⟨Z2231,Z6917,Z2231,Z2231⟩,⟨(R u121 Z2943 121),(R (R Z7737 u34 34) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z612,Z4616,Z612,Z612⟩,⟨(R u91 Z1378 91),Z5737,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2392,Z7182,Z2392,Z2392⟩,⟨(R Z3210 u94 94),Z7836,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z751,(R (R Z4823 u8 8) u72 72),Z751,Z751⟩,⟨Z1523,(R (R Z6254 u34 34) u98 98),Z1523,Z1523⟩,⟨(R u121 Z2532 121),(R (R Z7359 u34 34) u98 98),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3443⟩⟩,⟨⟨⟨Z88,Z3793,Z88,Z88⟩,⟨(R u91 Z967 91),Z5090,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u120 Z2054 120),(R (R Z6783 u34 34) u98 98),(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u120 Z2794 120),Z7555,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z472,Z4308,Z472,Z472⟩,⟨(R u88 Z1137 88),Z5467,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2253,(R (R Z6994 u34 34) u98 98),Z2253,Z2253⟩,⟨(R u121 Z2977 121),(R (R Z7753 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z660,Z4708,Z660,Z660⟩,⟨(R u27 Z1396 27),Z5822,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2437,(R (R Z7249 u34 34) u98 98),Z2437,Z2437⟩,Z3270⟩,⟨⟨Z772,(R (R Z4854 u8 8) u72 72),Z772,Z772⟩,⟨Z1622,Z6414,Z1622,Z1622⟩,⟨(R Z2591 u98 98),Z7422,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3496⟩⟩,⟨⟨⟨Z161,Z3862,Z161,Z161⟩,⟨(R u88 Z1021 88),Z5326,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2155,(R (R Z6839 u34 34) u98 98),Z2155,Z2155⟩,⟨(R u120 Z2888 120),(R (R Z7595 u34 34) u98 98),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z511,Z4424,Z511,Z511⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5516,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z2269,Z7032,Z2269,Z2269⟩,⟨Z3075,Z7769,Z3075,Z3075⟩⟩,⟨⟨Z681,(R (R Z4752 u8 8) u72 72),Z681,Z681⟩,⟨Z1446,Z5998,Z1446,Z1446⟩,⟨Z2453,Z7271,Z2453,Z2453⟩,(R u120 Z3308 120)⟩,⟨⟨(R Z801 u8 8),(R (R Z4887 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z6546 u34 34) u98 98),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2647,Z7460,Z2647,Z2647⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z866 65),Z4956,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1849,Z6656,Z1849,Z1849⟩,⟨Z2681,Z7486,Z2681,Z2681⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z4022 u8 8) u72 72),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1077,Z5403,Z1077,Z1077⟩,⟨Z2219,Z6871,Z2219,Z2219⟩,⟨(R u121 Z2931 121),(R (R (R Z7691 u34 34) u94 94) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z596,Z4544,Z596,Z596⟩,⟨Z1330,Z5651,Z1330,Z1330⟩,⟨Z2362,(R (R Z7136 u34 34) u98 98),Z2362,Z2362⟩,⟨Z3172,Z7810,Z3172,Z3172⟩⟩,⟨⟨Z712,(R (R Z4796 u8 8) u72 72),Z712,Z712⟩,⟨Z1508,Z6088,Z1508,Z1508⟩,⟨Z2479,(R Z7321 u94 94),Z2479,Z2479⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3750,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z920,Z5022,Z920,Z920⟩,⟨(R u101 Z1898 101),(R (R Z6738 u34 34) u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2740 101),(R (R Z7529 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z406,Z4204,Z406,Z406⟩,⟨Z1113,Z5438,Z1113,Z1113⟩,⟨Z2235,Z6939,Z2235,Z2235⟩,⟨(R u57 Z2947 57),(R (R Z7741 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z616,Z4652,Z616,Z616⟩,⟨(R u91 Z1382 91),Z5763,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2407 u39 39),Z7199,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3240,Z7840,Z3240,Z3240⟩⟩,⟨⟨Z755,(R (R Z4828 u8 8) u72 72),Z755,Z755⟩,⟨(R u27 Z1559 27),(R (R Z6310 u34 34) u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2554,Z7371,Z2554,Z2554⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3811,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z980 91),Z5116,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2102 121),Z6803,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R (R Z2827 u39 39) u53 53) u56 56),(R Z7579 u94 94),(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R (R Z2827 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z482,Z4332,Z482,Z482⟩,⟨Z1164,Z5475,Z1164,Z1164⟩,⟨Z2257,(R (R Z6998 u34 34) u98 98),Z2257,Z2257⟩,⟨(R u121 Z2981 121),(R (R Z7757 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z669,(R (R Z4733 u8 8) u72 72),Z669,Z669⟩,⟨(R u27 Z1402 27),Z5845,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2441,(R (R Z7253 u34 34) u98 98),Z2441,Z2441⟩,Z3277⟩,⟨⟨Z776,(R (R Z4859 u8 8) u72 72),Z776,Z776⟩,⟨(R Z1632 u24 24),(R (R (R Z6494 u34 34) u94 94) u98 98),(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2600,(R (R Z7446 u34 34) u98 98),Z2600,Z2600⟩,Z3517⟩⟩,⟨⟨⟨Z165,Z3875,Z165,Z165⟩,⟨Z1029,Z5341,Z1029,Z1029⟩,⟨(R Z2165 u98 98),(R (R Z6843 u34 34) u98 98),(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R u120 Z2893 120),Z7605,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u91 Z548 91),Z4448,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5540,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u101 Z2304 101),Z7050,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3100,Z7782,Z3100,Z3100⟩⟩,⟨⟨Z685,(R (R Z4756 u8 8) u72 72),Z685,Z685⟩,⟨Z1456,Z6030,Z1456,Z1456⟩,⟨Z2463,Z7278,Z2463,Z2463⟩,Z3319⟩,⟨⟨Z807,(R (R Z4892 u8 8) u72 72),Z807,Z807⟩,⟨(R Z1812 u103 103),(R (R Z6555 u34 34) u98 98),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2655,Z7464,Z2655,Z2655⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,Z4981,Z883,Z883⟩,⟨Z1853,Z6674,Z1853,Z1853⟩,⟨(R u120 Z2686 120),(R (R Z7491 u34 34) u98 98),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4038 u8 8) u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1091,Z5410,Z1091,Z1091⟩,⟨Z2223,Z6881,Z2223,Z2223⟩,⟨(R u121 Z2935 121),(R (R (R Z7695 u34 34) u94 94) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z603,Z4568,Z603,Z603⟩,⟨Z1349,Z5670,Z1349,Z1349⟩,⟨Z2371,Z7160,Z2371,Z2371⟩,⟨Z3192,Z7818,Z3192,Z3192⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4803 u8 8) u72 72),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1512,Z6098,Z1512,Z1512⟩,⟨Z2485,Z7331,Z2485,Z2485⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3755,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z931,Z5033,Z931,Z931⟩,⟨(R u38 (R u37 Z1907 37) 38),Z6756,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2748,Z7540,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z434 65),Z4252,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 Z1122 88),Z5443,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2240,(R (R Z6949 u34 34) u98 98),Z2240,Z2240⟩,⟨(R u57 Z2951 57),(R (R Z7745 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4668,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1387 91),Z5774,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2427,Z7212,Z2427,Z2427⟩,⟨Z3259,Z7846,Z3259,Z3259⟩⟩,⟨⟨Z760,(R (R Z4836 u8 8) u72 72),Z760,Z760⟩,⟨(R u91 Z1585 91),(R Z6358 u94 94),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2568,Z7388,Z2568,Z2568⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3822,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1003,Z5162,Z1003,Z1003⟩,⟨Z2130,Z6814,Z2130,Z2130⟩,⟨(R u120 Z2834 120),(R Z7586 u94 94),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z497,Z4360,Z497,Z497⟩,⟨(R u88 Z1176 88),Z5492,(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z2261,Z7004,Z2261,Z2261⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7761 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z673,(R (R Z4737 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1422 91),Z5852,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2445,Z7257,Z2445,Z2445⟩,(R Z3288 u56 56)⟩,⟨⟨Z784,(R (R Z4865 u8 8) u72 72),Z784,Z784⟩,⟨Z1651,(R (R Z6534 u34 34) u98 98),Z1651,Z1651⟩,⟨Z2626,(R (R Z7450 u34 34) u98 98),Z2626,Z2626⟩,Z3524⟩⟩,⟨⟨⟨Z187,Z3891,Z187,Z187⟩,⟨(R u88 Z1034 88),Z5357,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2170,(R (R Z6847 u34 34) u98 98),Z2170,Z2170⟩,⟨(R u120 (R u88 Z2898 88) 120),Z7614,(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩⟩,⟨⟨(R u91 Z557 91),Z4472,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5587,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2313 101),(R (R Z7085 u34 34) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3118 57),Z7787,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z689,(R (R Z4761 u8 8) u72 72),Z689,Z689⟩,⟨(R Z1494 u94 94),Z6052,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2467,Z7283,Z2467,Z2467⟩,Z3351⟩,⟨⟨Z816,(R (R Z4897 u8 8) u72 72),Z816,Z816⟩,⟨(R Z1817 u103 103),(R (R Z6562 u34 34) u98 98),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2662,Z7471,Z2662,Z2662⟩,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z827 u72 72),Z4908,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1826,Z6578,Z1826,Z1826⟩,⟨(R Z2672 u56 56),Z7478,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z3992 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1063 u5 5),Z5372,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z2198,Z6859,Z2198,Z2198⟩,⟨(R u120 (R u88 Z2904 88) 120),Z7624,(R u120 (R u88 Z2904 88) 120),(R u120 (R u88 Z2904 88) 120)⟩⟩,⟨⟨Z578,Z4512,Z578,Z578⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5606,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2325,(R (R Z7129 u34 34) u98 98),Z2325,Z2325⟩,⟨(R u121 Z3142 121),Z7795,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z699,(R (R Z4777 u8 8) u72 72),Z699,Z699⟩,⟨Z1501,(R (R Z6064 u34 34) u98 98),Z1501,Z1501⟩,⟨Z2472,Z7292,Z2472,Z2472⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3712,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z904,Z5012,Z904,Z904⟩,⟨Z1864,Z6702,Z1864,Z1864⟩,⟨(R u120 Z2692 120),(R (R Z7522 u34 34) u98 98),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z4088,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1100,Z5428,Z1100,Z1100⟩,⟨Z2228,Z6902,Z2228,Z2228⟩,⟨(R u121 Z2940 121),(R (R Z7733 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z609,Z4592,Z609,Z609⟩,⟨(R Z1358 u94 94),Z5732,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2380 u102 102),(R Z7177 u94 94),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R Z3206 u94 94),Z7833,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z729,(R (R Z4816 u8 8) u72 72),Z729,Z729⟩,⟨Z1517,(R (R Z6194 u34 34) u98 98),Z1517,Z1517⟩,⟨(R u121 Z2519 121),(R (R Z7356 u34 34) u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3780,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u27 Z941 27),Z5041,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u38 (R u37 Z1915 37) 38),Z6775,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u120 Z2781 120),Z7550,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z455,Z4292,Z455,Z455⟩,⟨Z1131,Z5462,Z1131,Z1131⟩,⟨Z2248,(R (R (R Z6982 u34 34) u94 94) u98 98),Z2248,Z2248⟩,⟨(R u121 Z2974 121),(R (R Z7750 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z647,Z4692,Z647,Z647⟩,⟨(R u91 Z1392 91),Z5799,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2434 u103 103),(R (R (R Z7238 u34 34) u94 94) u98 98),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3265⟩,⟨⟨Z768,(R (R Z4849 u8 8) u72 72),Z768,Z768⟩,⟨(R u91 Z1597 91),Z6398,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2588 u98 98),(R (R Z7413 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3835,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1014 u24 24),Z5321,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z2144,(R Z6833 u94 94),Z2144,Z2144⟩,⟨Z2845,(R (R Z7592 u34 34) u98 98),Z2845,Z2845⟩⟩,⟨⟨Z508,Z4410,Z508,Z508⟩,⟨(R u88 Z1184 88),Z5498,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2266,Z7022,Z2266,Z2266⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7766 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z678,(R (R Z4745 u8 8) u72 72),Z678,Z678⟩,⟨(R u91 Z1428 91),Z5956,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2450,Z7267,Z2450,Z2450⟩,(R u120 Z3301 120)⟩,⟨⟨(R Z798 u8 8),(R (R Z4883 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6540 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2644,Z7456,Z2644,Z2644⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z836 1),Z4953,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1836,Z6618,Z1836,Z1836⟩,⟨(R u120 Z2678 120),Z7482,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4008 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1068 u5 5) u53 53),Z5397,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z2207,Z6867,Z2207,Z2207⟩,⟨(R u57 Z2926 57),(R (R (R Z7688 u34 34) u94 94) u98 98),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z592,Z4528,Z592,Z592⟩,⟨Z1321,Z5640,Z1321,Z1321⟩,⟨(R Z2352 u45 45),(R (R Z7133 u34 34) u98 98),(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨(R u121 Z3150 121),Z7801,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z706,(R (R Z4792 u8 8) u72 72),Z706,Z706⟩,⟨Z1505,Z6082,Z1505,Z1505⟩,⟨Z2476,(R (R Z7310 u34 34) u98 98),Z2476,Z2476⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3727,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z908,Z5018,Z908,Z908⟩,⟨(R Z1868 u98 98),Z6722,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u101 Z2734 101),(R (R Z7526 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4116,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1104,Z5433,Z1104,Z1104⟩,⟨Z2232,(R (R Z6922 u34 34) u98 98),Z2232,Z2232⟩,⟨(R u121 Z2944 121),(R (R Z7738 u34 34) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z613,Z4620,Z613,Z613⟩,⟨(R u91 Z1379 91),Z5741,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2403 u39 39) u45 45),(R (R Z7192 u34 34) u98 98),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3211,Z7837,Z3211,Z3211⟩⟩,⟨⟨Z752,(R (R Z4824 u8 8) u72 72),Z752,Z752⟩,⟨Z1525,Z6258,Z1525,Z1525⟩,⟨Z2537,(R (R Z7360 u34 34) u98 98),Z2537,Z2537⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z971 91),Z5091,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6785,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R Z2804 u102 102),Z7556,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z478,Z4312,Z478,Z478⟩,⟨Z1140,Z5468,Z1140,Z1140⟩,⟨Z2254,(R (R Z6995 u34 34) u98 98),Z2254,Z2254⟩,⟨(R u121 Z2978 121),(R (R Z7754 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z665,Z4724,Z665,Z665⟩,⟨(R u27 Z1398 27),Z5840,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2438,(R (R Z7250 u34 34) u98 98),Z2438,Z2438⟩,Z3271⟩,⟨⟨Z773,(R (R Z4856 u8 8) u72 72),Z773,Z773⟩,⟨(R Z1628 u24 24),Z6418,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2592 u98 98),(R (R (R Z7434 u34 34) u94 94) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3508⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3864,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 Z1026 88),Z5334,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z2156,(R (R Z6840 u34 34) u98 98),Z2156,Z2156⟩,⟨(R u120 (R u88 Z2889 88) 120),(R (R Z7596 u34 34) u98 98),(R u120 (R u88 Z2889 88) 120),(R u120 (R u88 Z2889 88) 120)⟩⟩,⟨⟨(R u27 Z522 27),Z4428,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u88 Z1232 88),Z5519,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2272,Z7033,Z2272,Z2272⟩,⟨Z3076,Z7772,Z3076,Z3076⟩⟩,⟨⟨Z682,(R (R Z4753 u8 8) u72 72),Z682,Z682⟩,⟨Z1447,Z6018,Z1447,Z1447⟩,⟨Z2454,Z7272,Z2454,Z2454⟩,(R u120 Z3310 120)⟩,⟨⟨(R Z803 u8 8),(R (R Z4888 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z6550 u34 34) u98 98),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2649,Z7461,Z2649,Z2649⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z868 65),Z4959,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1850,Z6662,Z1850,Z1850⟩,⟨Z2682,Z7487,Z2682,Z2682⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4024 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1083,Z5405,Z1083,Z1083⟩,⟨Z2220,Z6873,Z2220,Z2220⟩,⟨(R u121 Z2932 121),(R (R (R Z7692 u34 34) u94 94) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z598,Z4548,Z598,Z598⟩,⟨Z1331,Z5656,Z1331,Z1331⟩,⟨Z2365,Z7139,Z2365,Z2365⟩,⟨Z3173,Z7813,Z3173,Z3173⟩⟩,⟨⟨Z715,(R (R Z4797 u8 8) u72 72),Z715,Z715⟩,⟨Z1509,Z6090,Z1509,Z1509⟩,⟨Z2480,(R (R Z7322 u34 34) u98 98),Z2480,Z2480⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3752,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z922,Z5026,Z922,Z922⟩,⟨(R u101 Z1899 101),Z6740,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2742 101),(R (R Z7530 u34 34) u98 98),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R u1 Z408 1),Z4212,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1114,Z5440,Z1114,Z1114⟩,⟨Z2236,Z6940,Z2236,Z2236⟩,⟨(R u57 Z2948 57),(R (R Z7742 u34 34) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z617,Z4656,Z617,Z617⟩,⟨(R u91 Z1383 91),Z5765,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2415,(R (R Z7205 u34 34) u98 98),Z2415,Z2415⟩,⟨Z3245,Z7842,Z3245,Z3245⟩⟩,⟨⟨Z757,(R (R Z4832 u8 8) u72 72),Z757,Z757⟩,⟨(R u27 Z1564 27),Z6320,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2559,Z7373,Z2559,Z2559⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z982 91),Z5127,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2106 121),Z6804,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),(R Z7582 u94 94),(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z485,Z4344,Z485,Z485⟩,⟨Z1167,Z5488,Z1167,Z1167⟩,⟨Z2258,(R (R Z6999 u34 34) u98 98),Z2258,Z2258⟩,⟨(R u121 Z2982 121),(R (R Z7758 u34 34) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z670,(R (R Z4734 u8 8) u72 72),Z670,Z670⟩,⟨(R u27 Z1403 27),Z5846,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2442,(R (R Z7254 u34 34) u98 98),Z2442,Z2442⟩,Z3280⟩,⟨⟨Z777,(R (R Z4861 u8 8) u72 72),Z777,Z777⟩,⟨(R u88 Z1640 88),(R Z6498 u94 94),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2606,(R (R Z7447 u34 34) u98 98),Z2606,Z2606⟩,Z3519⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3881,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1031,Z5346,Z1031,Z1031⟩,⟨(R Z2167 u98 98),(R (R Z6844 u34 34) u98 98),(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u120 (R u88 Z2894 88) 120),Z7606,(R u120 (R u88 Z2894 88) 120),(R u120 (R u88 Z2894 88) 120)⟩⟩,⟨⟨(R u91 Z550 91),Z4460,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5578,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u101 Z2307 101),(R (R Z7058 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3101,Z7784,Z3101,Z3101⟩⟩,⟨⟨Z686,(R (R Z4757 u8 8) u72 72),Z686,Z686⟩,⟨Z1469,Z6038,Z1469,Z1469⟩,⟨Z2464,Z7279,Z2464,Z2464⟩,Z3321⟩,⟨⟨Z809,(R (R Z4893 u8 8) u72 72),Z809,Z809⟩,⟨(R Z1813 u103 103),(R (R Z6556 u34 34) u98 98),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2656,Z7465,Z2656,Z2656⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3692,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,Z4982,Z894,Z894⟩,⟨Z1854,Z6676,Z1854,Z1854⟩,⟨Z2687,Z7498,Z2687,Z2687⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4040 u8 8) u72 72),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1092,Z5415,Z1092,Z1092⟩,⟨Z2224,Z6882,Z2224,Z2224⟩,⟨(R u121 Z2936 121),(R (R (R Z7696 u34 34) u94 94) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z604,Z4572,Z604,Z604⟩,⟨Z1353,Z5690,Z1353,Z1353⟩,⟨Z2374,Z7162,Z2374,Z2374⟩,⟨Z3196,Z7820,Z3196,Z3196⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4807 u8 8) u72 72),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1513,Z6100,Z1513,Z1513⟩,⟨Z2486,(R (R (R Z7343 u34 34) u94 94) u98 98),Z2486,Z2486⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,Z5034,Z932,Z932⟩,⟨(R u38 (R u37 Z1908 37) 38),Z6758,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2753,Z7543,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z437 65),Z4256,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u88 Z1124 88),Z5451,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2241,(R Z6960 u94 94),Z2241,Z2241⟩,⟨(R u57 Z2953 57),(R (R Z7746 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4672,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1388 91),Z5776,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2429 u103 103),(R (R Z7217 u34 34) u98 98),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3260⟩,⟨⟨Z761,(R (R Z4838 u8 8) u72 72),Z761,Z761⟩,⟨(R u91 Z1590 91),(R (R Z6362 u34 34) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2574,(R (R Z7401 u34 34) u98 98),Z2574,Z2574⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1005,Z5241,Z1005,Z1005⟩,⟨(R Z2138 u34 34),Z6815,(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨(R u120 Z2837 120),(R (R Z7588 u34 34) u98 98),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z501,Z4364,Z501,Z501⟩,⟨(R u88 Z1177 88),Z5493,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2262,Z7005,Z2262,Z2262⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7762 u34 34) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z674,(R (R Z4738 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1423 91),Z5854,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2446,Z7259,Z2446,Z2446⟩,(R Z3289 u56 56)⟩,⟨⟨Z787,(R (R Z4866 u8 8) u72 72),Z787,Z787⟩,⟨(R u88 Z1652 88),(R (R Z6536 u34 34) u98 98),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2632,(R (R Z7451 u34 34) u98 98),Z2632,Z2632⟩,Z3525⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z3976 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1039,Z5361,Z1039,Z1039⟩,⟨Z2175,Z6848,Z2175,Z2175⟩,⟨(R u120 (R u88 Z2900 88) 120),Z7618,(R u120 (R u88 Z2900 88) 120),(R u120 (R u88 Z2900 88) 120)⟩⟩,⟨⟨Z560,Z4480,Z560,Z560⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5591,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2316 101),(R (R Z7097 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3132 121),Z7788,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z690,(R (R Z4762 u8 8) u72 72),Z690,Z690⟩,⟨(R Z1495 u94 94),(R Z6058 u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2468,Z7284,Z2468,Z2468⟩,Z3352⟩,⟨⟨Z819,(R (R Z4901 u8 8) u72 72),Z819,Z819⟩,⟨Z1818,(R (R Z6564 u34 34) u98 98),Z1818,Z1818⟩,⟨Z2663,Z7474,Z2663,Z2663⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z828 u72 72),Z4912,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1827,Z6590,Z1827,Z1827⟩,⟨(R Z2673 u56 56),Z7479,(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z3996 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1065 u5 5) u53 53),Z5376,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z2201,Z6860,Z2201,Z2201⟩,⟨(R u120 (R u88 Z2905 88) 120),Z7629,(R u120 (R u88 Z2905 88) 120),(R u120 (R u88 Z2905 88) 120)⟩⟩,⟨⟨Z580,Z4516,Z580,Z580⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5632,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2329,(R (R Z7130 u34 34) u98 98),Z2329,Z2329⟩,⟨(R u121 Z3143 121),Z7796,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z701,(R (R Z4778 u8 8) u72 72),Z701,Z701⟩,⟨Z1502,Z6066,Z1502,Z1502⟩,⟨Z2473,(R (R Z7297 u34 34) u98 98),Z2473,Z2473⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3721,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z905,Z5013,Z905,Z905⟩,⟨(R Z1865 u98 98),Z6704,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2693,(R (R Z7523 u34 34) u98 98),Z2693,Z2693⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z4092,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1101,Z5430,Z1101,Z1101⟩,⟨Z2229,(R (R Z6907 u34 34) u98 98),Z2229,Z2229⟩,⟨(R u121 Z2941 121),(R (R Z7734 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z610,Z4596,Z610,Z610⟩,⟨(R u27 Z1363 27),Z5735,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2381 u102 102),(R (R Z7178 u34 34) u98 98),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z3207 u94 94),Z7834,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z733,(R (R Z4819 u8 8) u72 72),Z733,Z733⟩,⟨Z1518,Z6198,Z1518,Z1518⟩,⟨(R u121 Z2525 121),(R (R Z7357 u34 34) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u27 Z945 27),Z5082,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2011,Z6776,Z2011,Z2011⟩,⟨(R u120 Z2790 120),Z7552,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z459,Z4296,Z459,Z459⟩,⟨(R u88 Z1133 88),Z5464,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2251,(R (R Z6992 u34 34) u98 98),Z2251,Z2251⟩,⟨(R u121 Z2975 121),(R (R Z7751 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z648,Z4700,Z648,Z648⟩,⟨(R u91 Z1393 91),Z5818,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2435,(R Z7242 u94 94),Z2435,Z2435⟩,Z3267⟩,⟨⟨Z770,(R (R Z4852 u8 8) u72 72),Z770,Z770⟩,⟨(R u91 Z1598 91),(R (R Z6410 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2589,Z7417,Z2589,Z2589⟩,Z3493⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨(R u88 Z1016 88),Z5322,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2147,(R Z6835 u94 94),Z2147,Z2147⟩,⟨(R u120 Z2886 120),(R (R Z7593 u34 34) u98 98),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z509,Z4412,Z509,Z509⟩,⟨Z1200,Z5500,Z1200,Z1200⟩,⟨Z2267,Z7027,Z2267,Z2267⟩,⟨Z3052,(R (R Z7767 u34 34) u98 98),Z3052,Z3052⟩⟩,⟨⟨Z679,(R (R Z4749 u8 8) u72 72),Z679,Z679⟩,⟨(R u91 Z1429 91),(R (R Z5990 u34 34) u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2451,Z7268,Z2451,Z2451⟩,(R u120 Z3304 120)⟩,⟨⟨(R Z799 u8 8),(R (R Z4884 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1765,(R (R Z6542 u34 34) u98 98),Z1765,Z1765⟩,⟨Z2645,Z7457,Z2645,Z2645⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3645,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u65 Z859 65),Z4954,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1837,Z6626,Z1837,Z1837⟩,⟨(R u120 Z2679 120),Z7484,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),(R (R Z4012 u8 8) u72 72),(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1070,Z5400,Z1070,Z1070⟩,⟨Z2214,Z6869,Z2214,Z2214⟩,⟨(R u57 Z2929 57),(R (R (R Z7689 u34 34) u94 94) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z593,Z4532,Z593,Z593⟩,⟨Z1324,Z5641,Z1324,Z1324⟩,⟨Z2356,(R (R Z7134 u34 34) u98 98),Z2356,Z2356⟩,⟨Z3158,Z7807,Z3158,Z3158⟩⟩,⟨⟨Z708,(R (R Z4793 u8 8) u72 72),Z708,Z708⟩,⟨Z1506,Z6084,Z1506,Z1506⟩,⟨Z2477,Z7312,Z2477,Z2477⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z909,Z5019,Z909,Z909⟩,⟨Z1869,Z6727,Z1869,Z1869⟩,⟨(R u101 Z2736 101),(R (R Z7527 u34 34) u98 98),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4120,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1105,Z5436,Z1105,Z1105⟩,⟨Z2233,Z6926,Z2233,Z2233⟩,⟨(R u121 Z2945 121),(R (R Z7739 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z614,Z4624,Z614,Z614⟩,⟨(R u91 Z1380 91),Z5744,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2404 u39 39) u45 45),Z7194,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3219,Z7838,Z3219,Z3219⟩⟩,⟨⟨Z753,(R (R Z4826 u8 8) u72 72),Z753,Z753⟩,⟨Z1526,Z6286,Z1526,Z1526⟩,⟨Z2541,(R (R Z7361 u34 34) u98 98),Z2541,Z2541⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3795,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z977 91),Z5100,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u57 Z2067 57),(R (R Z6796 u34 34) u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2806,Z7565,Z2806,Z2806⟩⟩,⟨⟨Z480,Z4316,Z480,Z480⟩,⟨Z1148,Z5470,Z1148,Z1148⟩,⟨Z2255,(R (R Z6996 u34 34) u98 98),Z2255,Z2255⟩,⟨(R u121 Z2979 121),(R (R Z7755 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z666,Z4728,Z666,Z666⟩,⟨(R u27 Z1399 27),Z5841,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2439,(R (R Z7251 u34 34) u98 98),Z2439,Z2439⟩,Z3274⟩,⟨⟨Z774,(R (R Z4857 u8 8) u72 72),Z774,Z774⟩,⟨(R Z1630 u24 24),Z6438,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2593 u98 98),(R (R Z7444 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3512⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3866,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u88 Z1027 88),Z5338,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2162,(R (R Z6841 u34 34) u98 98),Z2162,Z2162⟩,⟨(R u120 Z2891 120),Z7597,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4440,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5530,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z2274,Z7036,Z2274,Z2274⟩,⟨Z3092,Z7773,Z3092,Z3092⟩⟩,⟨⟨Z683,(R (R Z4754 u8 8) u72 72),Z683,Z683⟩,⟨Z1449,Z6022,Z1449,Z1449⟩,⟨Z2455,Z7274,Z2455,Z2455⟩,Z3313⟩,⟨⟨Z804,(R (R Z4889 u8 8) u72 72),Z804,Z804⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z6553 u34 34) u98 98),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2650,Z7462,Z2650,Z2650⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z875 65),Z4960,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1851,Z6666,Z1851,Z1851⟩,⟨(R u120 Z2684 120),Z7488,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4028 u8 8) u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1086,Z5407,Z1086,Z1086⟩,⟨Z2221,Z6875,Z2221,Z2221⟩,⟨(R u121 Z2933 121),(R (R (R Z7693 u34 34) u94 94) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z600,Z4552,Z600,Z600⟩,⟨Z1347,Z5661,Z1347,Z1347⟩,⟨Z2367,Z7145,Z2367,Z2367⟩,⟨Z3174,Z7815,Z3174,Z3174⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4800 u8 8) u72 72),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1510,Z6094,Z1510,Z1510⟩,⟨Z2482,Z7324,Z2482,Z2482⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3753,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z927,Z5027,Z927,Z927⟩,⟨(R u101 Z1901 101),Z6745,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2745 101),Z7533,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R u1 Z411 1),Z4220,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1115,Z5441,Z1115,Z1115⟩,⟨Z2237,Z6945,Z2237,Z2237⟩,⟨(R u57 Z2949 57),(R (R Z7743 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z618,Z4662,Z618,Z618⟩,⟨(R u91 Z1384 91),Z5767,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2418,Z7207,Z2418,Z2418⟩,⟨Z3247,Z7843,Z3247,Z3247⟩⟩,⟨⟨Z758,(R (R Z4833 u8 8) u72 72),Z758,Z758⟩,⟨(R u27 Z1566 27),Z6338,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2562 u34 34),Z7375,(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3820,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,Z5128,Z989,Z989⟩,⟨Z2112,(R (R Z6808 u34 34) u98 98),Z2112,Z2112⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),(R Z7584 u94 94),(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z486,Z4348,Z486,Z486⟩,⟨Z1168,Z5489,Z1168,Z1168⟩,⟨Z2259,(R (R Z7000 u34 34) u98 98),Z2259,Z2259⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7759 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z671,(R (R Z4735 u8 8) u72 72),Z671,Z671⟩,⟨(R u27 Z1404 27),Z5850,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2443,(R (R Z7255 u34 34) u98 98),Z2443,Z2443⟩,Z3283⟩,⟨⟨Z781,(R (R Z4862 u8 8) u72 72),Z781,Z781⟩,⟨Z1642,(R Z6518 u94 94),Z1642,Z1642⟩,⟨Z2613,(R (R Z7448 u34 34) u98 98),Z2613,Z2613⟩,Z3521⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3886,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u88 Z1032 88),Z5350,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z2168 u98 98),(R (R Z6845 u34 34) u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u120 (R u88 Z2895 88) 120),Z7609,(R u120 (R u88 Z2895 88) 120),(R u120 (R u88 Z2895 88) 120)⟩⟩,⟨⟨(R u91 Z554 91),Z4464,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5580,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R u101 Z2310 101),Z7065,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3102,Z7785,Z3102,Z3102⟩⟩,⟨⟨Z687,(R (R Z4758 u8 8) u72 72),Z687,Z687⟩,⟨Z1487,Z6046,Z1487,Z1487⟩,⟨Z2465,Z7280,Z2465,Z2465⟩,Z3326⟩,⟨⟨Z810,(R (R Z4895 u8 8) u72 72),Z810,Z810⟩,⟨(R Z1814 u103 103),(R (R Z6558 u34 34) u98 98),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2657,Z7466,Z2657,Z2657⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3694,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z896,Z4985,Z896,Z896⟩,⟨Z1861,Z6678,Z1861,Z1861⟩,⟨Z2688,(R (R (R Z7512 u34 34) u94 94) u98 98),Z2688,Z2688⟩⟩,⟨⟨Z300,(R (R Z4044 u8 8) u72 72),Z300,Z300⟩,⟨Z1093,Z5417,Z1093,Z1093⟩,⟨Z2225,(R (R Z6891 u34 34) u98 98),Z2225,Z2225⟩,⟨(R u121 Z2937 121),(R Z7699 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z605,Z4580,Z605,Z605⟩,⟨(R Z1354 u94 94),Z5691,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R Z2376 u102 102),Z7171,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3198,Z7821,Z3198,Z3198⟩⟩,⟨⟨Z724,(R (R Z4808 u8 8) u72 72),Z724,Z724⟩,⟨Z1514,(R (R Z6130 u34 34) u98 98),Z1514,Z1514⟩,⟨Z2487,(R (R Z7353 u34 34) u98 98),Z2487,Z2487⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3757,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z933,Z5037,Z933,Z933⟩,⟨(R u38 (R u37 Z1909 37) 38),Z6761,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨(R u38 Z2770 38),Z7544,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u65 Z441 65),Z4272,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u88 Z1125 88),Z5452,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2242,(R (R Z6961 u34 34) u98 98),Z2242,Z2242⟩,⟨(R u57 Z2954 57),(R (R Z7747 u34 34) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4676,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1389 91),Z5780,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2430 u103 103),Z7219,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3262⟩,⟨⟨Z764,(R (R Z4843 u8 8) u72 72),Z764,Z764⟩,⟨(R u91 Z1591 91),(R (R Z6364 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2578,Z7403,Z2578,Z2578⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3824,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1010 u24 24),Z5297,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z2139 u34 34),Z6816,(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨(R u120 Z2839 120),(R (R Z7589 u34 34) u98 98),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z504,Z4380,Z504,Z504⟩,⟨(R u88 Z1178 88),Z5494,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2263,Z7008,Z2263,Z2263⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7763 u34 34) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z675,(R (R Z4739 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1424 91),Z5860,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2447,Z7260,Z2447,Z2447⟩,Z3291⟩,⟨⟨Z789,(R (R Z4867 u8 8) u72 72),Z789,Z789⟩,⟨(R Z1655 u94 94),(R (R Z6537 u34 34) u98 98),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2639,(R (R Z7452 u34 34) u98 98),Z2639,Z2639⟩,Z3531⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z3980 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1042,Z5366,Z1042,Z1042⟩,⟨Z2181,Z6849,Z2181,Z2181⟩,⟨(R u120 (R u88 Z2901 88) 120),Z7619,(R u120 (R u88 Z2901 88) 120),(R u120 (R u88 Z2901 88) 120)⟩⟩,⟨⟨Z565,Z4488,Z565,Z565⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5596,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2317 101),Z7104,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3136 121),Z7792,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z691,(R (R Z4763 u8 8) u72 72),Z691,Z691⟩,⟨(R Z1496 u94 94),(R (R Z6061 u34 34) u98 98),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2469,Z7289,Z2469,Z2469⟩,Z3353⟩,⟨⟨(R Z824 u72 72),(R (R Z4902 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1823,(R (R Z6566 u34 34) u98 98),Z1823,Z1823⟩,⟨Z2667,Z7475,Z2667,Z2667⟩,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z829 u72 72),Z4945,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1828,Z6610,Z1828,Z1828⟩,⟨(R u120 Z2674 120),Z7480,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4000 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1066 u5 5) u53 53),Z5377,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z2203,Z6861,Z2203,Z2203⟩,⟨(R u120 Z2906 120),Z7630,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z583,Z4520,Z583,Z583⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5633,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2342,(R (R Z7131 u34 34) u98 98),Z2342,Z2342⟩,⟨(R u121 Z3144 121),Z7797,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z702,(R (R Z4788 u8 8) u72 72),Z702,Z702⟩,⟨Z1503,Z6068,Z1503,Z1503⟩,⟨Z2474,Z7301,Z2474,Z2474⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3724,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z906,Z5014,Z906,Z906⟩,⟨(R Z1866 u98 98),Z6706,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u101 Z2729 101),(R (R Z7524 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z347 u72 72),Z4096,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1102,Z5431,Z1102,Z1102⟩,⟨Z2230,Z6911,Z2230,Z2230⟩,⟨(R u121 Z2942 121),(R (R Z7735 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z611,Z4612,Z611,Z611⟩,⟨(R u27 Z1377 27),Z5736,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2382,Z7180,Z2382,Z2382⟩,⟨(R Z3208 u94 94),Z7835,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z739,(R (R Z4820 u8 8) u72 72),Z739,Z739⟩,⟨Z1521,Z6226,Z1521,Z1521⟩,⟨(R u121 Z2529 121),(R (R Z7358 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z954 27),Z5089,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z2036 u8 8) u39 39) u56 56),Z6777,(R (R (R Z2036 u8 8) u39 39) u56 56),(R (R (R Z2036 u8 8) u39 39) u56 56)⟩,⟨(R u120 Z2792 120),Z7554,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z471,Z4304,Z471,Z471⟩,⟨(R u88 Z1134 88),Z5465,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2252,(R (R Z6993 u34 34) u98 98),Z2252,Z2252⟩,⟨(R u121 Z2976 121),(R (R Z7752 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z654,Z4704,Z654,Z654⟩,⟨(R u27 Z1395 27),Z5820,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2436,(R (R Z7248 u34 34) u98 98),Z2436,Z2436⟩,Z3268⟩,⟨⟨Z771,(R (R Z4853 u8 8) u72 72),Z771,Z771⟩,⟨Z1606,(R (R Z6412 u34 34) u98 98),Z1606,Z1606⟩,⟨(R Z2590 u98 98),Z7419,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3495⟩⟩,⟨⟨⟨Z149,Z3859,Z149,Z149⟩,⟨Z1018,Z5324,Z1018,Z1018⟩,⟨Z2150,(R Z6836 u94 94),Z2150,Z2150⟩,⟨(R u120 Z2887 120),(R (R Z7594 u34 34) u98 98),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z510,Z4416,Z510,Z510⟩,⟨(R u88 Z1228 88),Z5508,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2268,Z7030,Z2268,Z2268⟩,⟨Z3069,(R (R Z7768 u34 34) u98 98),Z3069,Z3069⟩⟩,⟨⟨Z680,(R (R Z4751 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1430 91),Z5994,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2452,Z7270,Z2452,Z2452⟩,(R u120 Z3305 120)⟩,⟨⟨Z800,(R (R Z4886 u8 8) u72 72),Z800,Z800⟩,⟨Z1773,(R (R Z6544 u34 34) u98 98),Z1773,Z1773⟩,⟨Z2646,Z7458,Z2646,Z2646⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z862 65),Z4955,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1838,Z6654,Z1838,Z1838⟩,⟨(R u120 Z2680 120),Z7485,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z247,(R (R Z4020 u8 8) u72 72),Z247,Z247⟩,⟨Z1073,Z5401,Z1073,Z1073⟩,⟨Z2217,Z6870,Z2217,Z2217⟩,⟨(R u121 Z2930 121),(R (R (R Z7690 u34 34) u94 94) u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z595,Z4536,Z595,Z595⟩,⟨Z1329,Z5642,Z1329,Z1329⟩,⟨Z2361,(R (R Z7135 u34 34) u98 98),Z2361,Z2361⟩,⟨Z3160,Z7809,Z3160,Z3160⟩⟩,⟨⟨Z710,(R (R Z4794 u8 8) u72 72),Z710,Z710⟩,⟨Z1507,Z6086,Z1507,Z1507⟩,⟨Z2478,Z7317,Z2478,Z2478⟩,Z3382⟩⟩,⟨⟨⟨Z35,Z3745,Z35,Z35⟩,⟨Z914,Z5021,Z914,Z914⟩,⟨(R Z1870 u98 98),Z6732,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u101 Z2738 101),(R (R Z7528 u34 34) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z352 u103 103),Z4148,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1112,Z5437,Z1112,Z1112⟩,⟨Z2234,(R (R Z6936 u34 34) u98 98),Z2234,Z2234⟩,⟨Z2946,(R (R Z7740 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z615,Z4644,Z615,Z615⟩,⟨(R u91 Z1381 91),Z5761,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2406 u39 39) u45 45),Z7196,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3233,Z7839,Z3233,Z3233⟩⟩,⟨⟨Z754,(R (R Z4827 u8 8) u72 72),Z754,Z754⟩,⟨(R u27 Z1554 27),Z6288,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2548,Z7370,Z2548,Z2548⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3799,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z979 91),Z5115,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2093 121),Z6800,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2824,(R (R (R Z7578 u34 34) u94 94) u98 98),Z2824,Z2824⟩⟩,⟨⟨Z481,Z4328,Z481,Z481⟩,⟨Z1163,Z5471,Z1163,Z1163⟩,⟨Z2256,(R (R Z6997 u34 34) u98 98),Z2256,Z2256⟩,⟨(R u121 Z2980 121),(R (R Z7756 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z668,Z4732,Z668,Z668⟩,⟨(R u27 Z1401 27),Z5844,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2440,(R (R Z7252 u34 34) u98 98),Z2440,Z2440⟩,Z3276⟩,⟨⟨Z775,(R (R Z4858 u8 8) u72 72),Z775,Z775⟩,⟨(R Z1631 u24 24),Z6442,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2594,(R (R Z7445 u34 34) u98 98),Z2594,Z2594⟩,Z3515⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3868,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 Z1028 88),Z5340,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z2164 u98 98),(R (R Z6842 u34 34) u98 98),(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R u120 (R u88 Z2892 88) 120),Z7599,(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩⟩,⟨⟨(R u91 Z546 91),Z4444,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5537,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z2275,(R (R Z7043 u34 34) u98 98),Z2275,Z2275⟩,⟨Z3099,Z7774,Z3099,Z3099⟩⟩,⟨⟨Z684,(R (R Z4755 u8 8) u72 72),Z684,Z684⟩,⟨Z1455,Z6026,Z1455,Z1455⟩,⟨Z2462,Z7275,Z2462,Z2462⟩,Z3317⟩,⟨⟨Z806,(R (R Z4891 u8 8) u72 72),Z806,Z806⟩,⟨Z1799,(R (R Z6554 u34 34) u98 98),Z1799,Z1799⟩,⟨Z2651,Z7463,Z2651,Z2651⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,Z4964,Z878,Z878⟩,⟨Z1852,Z6672,Z1852,Z1852⟩,⟨(R u120 Z2685 120),(R Z7490 u94 94),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4032 u8 8) u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1089,Z5409,Z1089,Z1089⟩,⟨Z2222,Z6877,Z2222,Z2222⟩,⟨(R u121 Z2934 121),(R (R (R Z7694 u34 34) u94 94) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z602,Z4564,Z602,Z602⟩,⟨Z1348,Z5663,Z1348,Z1348⟩,⟨Z2368,Z7148,Z2368,Z2368⟩,⟨Z3178,Z7817,Z3178,Z3178⟩⟩,⟨⟨Z719,(R (R Z4801 u8 8) u72 72),Z719,Z719⟩,⟨Z1511,Z6096,Z1511,Z1511⟩,⟨Z2484,Z7328,Z2484,Z2484⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z930,Z5029,Z930,Z930⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z6754 u34 34) u98 98),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u101 Z2746 101),Z7534,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R u1 Z415 1),Z4244,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1119 u24 24),Z5442,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2239,(R Z6948 u94 94),Z2239,Z2239⟩,⟨(R u57 Z2950 57),(R (R Z7744 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z621,Z4664,Z621,Z621⟩,⟨(R u91 Z1385 91),Z5771,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2421,Z7210,Z2421,Z2421⟩,⟨Z3258,Z7844,Z3258,Z3258⟩⟩,⟨⟨Z759,(R (R Z4835 u8 8) u72 72),Z759,Z759⟩,⟨(R u91 Z1580 91),Z6340,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2565 u34 34),Z7379,(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3821,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,Z5149,Z992,Z992⟩,⟨Z2117,Z6810,Z2117,Z2117⟩,⟨(R (R Z2831 u39 39) u56 56),(R Z7585 u94 94),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨Z496,Z4352,Z496,Z496⟩,⟨(R u88 Z1175 88),Z5491,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2260,Z7002,Z2260,Z2260⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7760 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z672,(R (R Z4736 u8 8) u72 72),Z672,Z672⟩,⟨(R u91 Z1421 91),Z5851,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2444,(R (R Z7256 u34 34) u98 98),Z2444,Z2444⟩,(R Z3285 u56 56)⟩,⟨⟨Z783,(R (R Z4863 u8 8) u72 72),Z783,Z783⟩,⟨(R u88 Z1649 88),(R Z6526 u94 94),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2616,(R (R Z7449 u34 34) u98 98),Z2616,Z2616⟩,Z3522⟩⟩,⟨⟨⟨Z183,Z3887,Z183,Z183⟩,⟨(R u88 Z1033 88),Z5352,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z2169 u98 98),(R (R Z6846 u34 34) u98 98),(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u120 Z2896 120),Z7610,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u91 Z555 91),Z4468,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5584,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u101 Z2311 101),(R (R Z7072 u34 34) u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3103,Z7786,Z3103,Z3103⟩⟩,⟨⟨Z688,(R (R Z4759 u8 8) u72 72),Z688,Z688⟩,⟨Z1493,Z6050,Z1493,Z1493⟩,⟨Z2466,Z7281,Z2466,Z2466⟩,Z3339⟩,⟨⟨Z815,(R (R Z4896 u8 8) u72 72),Z815,Z815⟩,⟨Z1815,(R (R Z6560 u34 34) u98 98),Z1815,Z1815⟩,⟨Z2661,Z7468,Z2661,Z2661⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z4992,Z898,Z898⟩,⟨Z1862,Z6690,Z1862,Z1862⟩,⟨(R u120 Z2690 120),(R Z7516 u94 94),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z4048 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1094,Z5420,Z1094,Z1094⟩,⟨Z2226,Z6896,Z2226,Z2226⟩,⟨(R u121 Z2938 121),(R Z7719 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z606,Z4584,Z606,Z606⟩,⟨(R Z1355 u94 94),Z5696,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2377 u102 102),Z7173,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3201,Z7827,Z3201,Z3201⟩⟩,⟨⟨Z726,(R (R Z4810 u8 8) u72 72),Z726,Z726⟩,⟨Z1515,Z6138,Z1515,Z1515⟩,⟨(R u57 Z2490 57),(R (R Z7354 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z934,Z5039,Z934,Z934⟩,⟨(R u38 (R u37 Z1913 37) 38),(R (R Z6769 u34 34) u98 98),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R (R Z2775 u53 53) u56 56),Z7545,(R (R Z2775 u53 53) u56 56),(R (R Z2775 u53 53) u56 56)⟩⟩,⟨⟨(R u65 Z443 65),Z4276,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1127,Z5457,Z1127,Z1127⟩,⟨Z2243,Z6962,Z2243,Z2243⟩,⟨(R u57 Z2955 57),(R (R Z7748 u34 34) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4684,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1390 91),Z5789,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2432 u103 103),Z7223,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3263⟩,⟨⟨Z765,(R (R Z4846 u8 8) u72 72),Z765,Z765⟩,⟨(R u91 Z1592 91),Z6370,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2580,Z7405,Z2580,Z2580⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3825,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1011 u24 24),Z5304,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2140,Z6817,Z2140,Z2140⟩,⟨(R u120 Z2841 120),(R (R Z7590 u34 34) u98 98),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z506,Z4396,Z506,Z506⟩,⟨(R u88 Z1180 88),Z5496,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2264,Z7016,Z2264,Z2264⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7764 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z676,(R (R Z4741 u8 8) u72 72),Z676,Z676⟩,⟨(R u91 Z1426 91),Z5861,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2448,Z7265,Z2448,Z2448⟩,(R u120 Z3292 120)⟩,⟨⟨Z793,(R (R Z4874 u8 8) u72 72),Z793,Z793⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6538 u34 34) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2641,Z7453,Z2641,Z2641⟩,Z3563⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z3984 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1044,Z5367,Z1044,Z1044⟩,⟨Z2193,Z6856,Z2193,Z2193⟩,⟨(R u120 Z2902 120),Z7622,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z570,Z4504,Z570,Z570⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5601,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2320 101),(R (R (R Z7118 u34 34) u94 94) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3137 121),Z7793,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z692,(R (R Z4765 u8 8) u72 72),Z692,Z692⟩,⟨(R Z1498 u94 94),(R (R Z6062 u34 34) u98 98),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2470,Z7290,Z2470,Z2470⟩,Z3355⟩,⟨⟨(R Z825 u72 72),(R (R Z4903 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1824,(R (R Z6568 u34 34) u98 98),Z1824,Z1824⟩,⟨(R Z2668 u56 56),Z7476,(R Z2668 u56 56),(R Z2668 u56 56)⟩,Z3604⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27990 ok27990)
