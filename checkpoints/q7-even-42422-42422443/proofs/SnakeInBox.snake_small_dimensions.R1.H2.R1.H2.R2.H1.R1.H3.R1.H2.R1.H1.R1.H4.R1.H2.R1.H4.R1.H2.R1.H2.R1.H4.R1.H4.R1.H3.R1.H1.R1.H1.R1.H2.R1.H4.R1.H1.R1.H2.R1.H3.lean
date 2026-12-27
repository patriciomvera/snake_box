import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s34429 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658067577) (lf 1071964470836330564) (lf 57349)) (node (lf 999903581552427150) (lf 954849991749959710) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575611) (lf 9150611967044938924060) (lf 12953575611) (lf 12953575611)) (node (lf 70925010313297) (lf 84671790792716) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 13355901063) (lf 3326235) (lf 13355901063) (lf 13355901063)) (node (lf 828759099802173576) (lf 900822189384204346) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436416071) (lf 12013600776) (lf 5436416071) (lf 5436416071)) (node (lf 991305) (lf 122055320911886) (lf 991305) (lf 991305))) (node (node (lf 96766755192972) (lf 3359063) (lf 96766755192972) (lf 96766755192972)) (node (lf 1466419) (lf 1117010364661170262) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 15838666860) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 1062930883168305172) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393353) (lf 109960827043907) (lf 12416393353) (lf 12416393353)) (node (lf 16711622837) (lf 864793392700719162) (lf 16711622837) (lf 16711622837)) (node (lf 6376104027) (lf 103363220307976) (lf 6376104027) (lf 6376104027)) (node (lf 16846119099) (lf 122059079008326) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1204359) (lf 141304224751841) (lf 9445795924111591833670) (lf 1204359)) (node (lf 10773348927599102173188) (lf 900827139132686376) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 11806492703664705601584) (lf 9150485872852442087464) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 55531981545509) (lf 140746884644876) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 110512261111941) (lf 3309873) (lf 110512261111941) (lf 110512261111941)) (node (lf 12684927117) (lf 954870336271843392) (lf 12684927117) (lf 12684927117)) (node (lf 876635) (lf 9529876494) (lf 876635) (lf 876635)) (node (lf 1126030764565946594) (lf 8781532962685419290638) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 29139004497941) (lf 3178861) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568007182266614972436) (lf 1035953271707844708) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16443482325) (lf 107764152664132) (lf 16443482325) (lf 16443482325)) (node (lf 9224480056518695862450) (lf 792718202181648410) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120407194820755) (lf 810731505138958360) (lf 120407194820755) (lf 120407194820755)) (node (lf 855787295844221082) (lf 9371846792941266337816) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1810525) (lf 8707601867903835865096) (lf 1810525) (lf 1810525)) (node (lf 141304224768189) (lf 130857722298476) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 3154452519) (lf 900827139535339566) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 9298167918430513791028) (lf 1630403) (lf 1630403)) (node (lf 1062975421309026468) (lf 8191237151226128269324) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 17985282052) (lf 3350935) (lf 17985282052) (lf 17985282052)) (node (lf 7449468943) (lf 963880280748900424) (lf 7449468943) (lf 7449468943)) (node (lf 8634058124478226382986) (lf 891797393312735258) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 69826438291503) (lf 7305604288900155785236) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136316053) (lf 3539321) (lf 117110136316053) (lf 117110136316053)) (node (lf 417815) (lf 711654512695427100) (lf 417815) (lf 417815)) (node (lf 14430134423) (lf 630578719991365640) (lf 14430134423) (lf 14430134423)) (node (lf 16980549861) (lf 11006509092) (lf 16980549861) (lf 16980549861))) (node (node (lf 51131384569869) (lf 1135014318682636312) (lf 51131384569869) (lf 51131384569869)) (node (lf 11658630518499585720348) (lf 9150341751067296202780) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 139103322218653) (lf 891787498379329544) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513899808129212) (lf 990882084149657636) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1006706695) (lf 3293453) (lf 1006706695) (lf 1006706695)) (node (lf 3288670245) (lf 954870335466537012) (lf 3288670245) (lf 3288670245)) (node (lf 56630687899719) (lf 8486529204579442917448) (lf 56630687899719) (lf 56630687899719)) (node (lf 843877) (lf 9445804899425009385484) (lf 843877) (lf 843877))) (node (node (lf 87420906365063) (lf 3342663) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416622121) (lf 1008922874092453972) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989263) (lf 16577495108) (lf 6375989263) (lf 6375989263)) (node (lf 7449747505) (lf 8117306064141126238228) (lf 7449747505) (lf 7449747505))) (node (node (lf 10671546515) (lf 85771571781660) (lf 10671546515) (lf 10671546515)) (node (lf 2023575) (lf 1026907586123563038) (lf 2023575) (lf 2023575)) (node (lf 16711950549) (lf 666607517010395144) (lf 16711950549) (lf 16711950549)) (node (lf 16712114361) (lf 108864268189756) (lf 16712114361) (lf 16712114361))) (node (node (lf 990895282651824268) (lf 1008892087766876188) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953559197) (lf 8265042150715703230492) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195679) (lf 6493893502061884063756) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445881521099734106334) (lf 990888681219424304) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 286727) (lf 8658067521) (lf 8707863109667572662340) (lf 286727)) (node (lf 811043) (lf 1035935127282958366) (lf 811043) (lf 811043)) (node (lf 12819325103) (lf 9297996769550045495326) (lf 12819325103) (lf 12819325103)) (node (lf 17248821469) (lf 8117261023746805940236) (lf 17248821469) (lf 17248821469))) (node (node (lf 22541666164743) (lf 3309861) (lf 22541666164743) (lf 22541666164743)) (node (lf 7181131823) (lf 1008908580441292858) (lf 7181131823) (lf 7181131823)) (node (lf 44535120437257) (lf 98415418146824) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196221107966115880) (lf 6936714440123032567822) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 1543675923) (lf 3539287) (lf 1543675923) (lf 1543675923)) (node (lf 417811) (lf 1144031962425442390) (lf 417811) (lf 417811)) (node (lf 64327672045637) (lf 16577839214) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007251) (lf 96767358402586) (lf 2007251) (lf 2007251))) (node (node (lf 50031738740763) (lf 123154967126112) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416524441) (lf 1135017066924834888) (lf 12416524441) (lf 12416524441)) (node (lf 6376087579) (lf 120955406614536) (lf 6376087579) (lf 6376087579)) (node (lf 70926889492573) (lf 14764703824) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1335435) (lf 1157564759124410592) (lf 1062971565098647632) (lf 1335435)) (node (lf 12148056227) (lf 963877533915988008) (lf 12148056227) (lf 12148056227)) (node (lf 141300197728433) (lf 9150611973642008690728) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852564517) (lf 738667310071709708) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261243017) (lf 3506485) (lf 110512261243017) (lf 110512261243017)) (node (lf 103365905514636) (lf 1008913531800387648) (lf 103365905514636) (lf 103365905514636)) (node (lf 1794253) (lf 693635709898276884) (lf 1794253) (lf 1794253)) (node (lf 8389501029) (lf 8191246159524894654478) (lf 8389501029) (lf 8389501029))) (node (node (lf 83417800140907063963435012) (lf 3285391) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702591025301) (lf 1135032463510175844) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443416725) (lf 1062957276212330564) (lf 16443416725) (lf 16443416725)) (node (lf 8121131093) (lf 882790194729222170) (lf 8121131093) (lf 8121131093))) (node (node (lf 8043618171440365453450) (lf 900803497686532120) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126004372998078618) (lf 8412426952121298173980) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057693) (lf 792708306576998408) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719069) (lf 792723699739787300) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (node (lf 11342766215) (lf 1026916381881040942) (lf 11342766215) (lf 11342766215)) (node (lf 55531042054213) (lf 9150611983537613340730) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 8117459182130410602508) (lf 1892455) (lf 1892455))) (node (node (lf 10537279629) (lf 3473729) (lf 10537279629) (lf 10537279629)) (node (lf 105015240155279) (lf 1026930675532202056) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906611405) (lf 1071941381091909658) (lf 15906611405) (lf 15906611405)) (node (lf 1144045712696983726) (lf 96766955749396) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822230220957885309074) (lf 3391869) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564857) (lf 864776900026302492) (lf 1564857) (lf 1564857)) (node (lf 9076798001593970114710) (lf 6051171642093026263048) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547829) (lf 130852890460196) (lf 16443547829) (lf 16443547829))) (node (node (lf 103914386186381) (lf 878294296783290396) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187765) (lf 7379508363183486566428) (lf 106115557187765) (lf 106115557187765)) (node (lf 9298167940976811344028) (lf 9445624753240890982408) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023726687) (lf 1153011673150914596) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1543626759) (lf 3244303) (lf 1543626759) (lf 1543626759)) (node (lf 89462576903014139050622984) (lf 1026919680415924276) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 98531217821732469624815622) (lf 9150620998433449492552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 991335) (lf 8117234003248553295886) (lf 991335) (lf 991335))) (node (node (lf 113811198828687) (lf 3260747) (lf 113811198828687) (lf 113811198828687)) (node (lf 1369129474381430824) (lf 1035944471856726100) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 13893165199) (lf 655411) (lf 13893165199) (lf 13893165199)) (node (lf 8657936465) (lf 8117360107336654782484) (lf 8657936465) (lf 8657936465))) (node (node (lf 14429642887) (lf 92368641548328) (lf 14429642887) (lf 14429642887)) (node (lf 3825639465) (lf 864783497096069160) (lf 3825639465) (lf 3825639465)) (node (lf 16711852185) (lf 84671522357256) (lf 16711852185) (lf 16711852185)) (node (lf 8523849851) (lf 129754989428796) (lf 8523849851) (lf 8523849851))) (node (node (lf 52228882882575) (lf 1035935127148740636) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980091061) (lf 9298059818845317169180) (lf 16980091061) (lf 16980091061)) (node (lf 140202699612319) (lf 8190993956846249820172) (lf 140202699612319) (lf 140202699612319)) (node (lf 9408965512754617893054) (lf 8191345257408394657840) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 548899) (lf 70926620958785) (lf 999907975236288582) (lf 548899)) (node (lf 1017911383462019235) (lf 1144001176099864606) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114325167) (lf 7379508369780556333096) (lf 17114325167) (lf 17114325167)) (node (lf 15504023779) (lf 103363488743436) (lf 15504023779) (lf 15504023779))) (node (node (lf 9740205152082650513412) (lf 3195179) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 163834346553378) (lf 1116994971498381370) (lf 163834346553378) (lf 163834346553378)) (node (lf 110514274869385) (lf 12013633548) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255299691) (lf 9445471634152094990350) (lf 8255299691) (lf 8255299691))) (node (node (lf 14161191059) (lf 3342685) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 1035951072684589152) (lf 1466515) (lf 1466515)) (node (lf 12544308434414017740820) (lf 98417297195044) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023635) (lf 10335420442) (lf 2023635) (lf 2023635))) (node (node (lf 10404369013426501156891) (lf 126456924602470) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1531963) (lf 1135030261064368224) (lf 1531963) (lf 1531963)) (node (lf 16846135515) (lf 140746616209416) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672658419804) (lf 17180917840) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1597603) (lf 1157564758855778496) (lf 8707863122861712195676) (lf 1597603)) (node (lf 15369314469) (lf 1035935127954047016) (lf 15369314469) (lf 15369314469)) (node (lf 1153027620231151800) (lf 7379562419573154644020) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130307497681061) (lf 792710505600253964) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 7379454317793297612932) (lf 3424567) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 129754989887628) (lf 1116998270033264704) (lf 129754989887628) (lf 129754989887628)) (node (lf 1794255) (lf 98416223453204) (lf 1794255) (lf 1794255)) (node (lf 16980484325) (lf 8707854072781503954958) (lf 16980484325) (lf 16980484325))) (node (node (lf 86321931657363) (lf 3391859) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424759972) (lf 1117019164512288870) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 120958292295760) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566517) (lf 990876586591518746) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537051025429) (lf 1008889888743620632) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311931) (lf 6862945485923151052828) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441861148) (lf 8781442887394336833544) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224522429) (lf 9445579732637779984420) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13221568645) (lf 3211529) (lf 13221568645) (lf 13221568645)) (node (lf 11745419399) (lf 1116999921649516590) (lf 11745419399) (lf 11745419399)) (node (lf 125907840344261) (lf 9150593972437638709312) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526599) (lf 999876089399083020) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7526974222789667537028) (lf 3195205) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131404458745999) (lf 1117002668079775816) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465223) (lf 11811577904) (lf 5436465223) (lf 5436465223)) (node (lf 9372022478413690945710) (lf 9932767252) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1237015) (lf 3539325) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 1116978479159509020) (lf 1564851) (lf 1564851)) (node (lf 14430150809) (lf 9445372551661757775880) (lf 14430150809) (lf 14430150809)) (node (lf 974935) (lf 108863462883376) (lf 974935) (lf 974935))) (node (node (lf 121506572181645) (lf 837755301926486044) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685107381) (lf 7379535384781250838556) (lf 12685107381) (lf 12685107381)) (node (lf 1826911) (lf 1152996279988125704) (lf 1826911) (lf 1826911)) (node (lf 141304358985967) (lf 882802289357127728) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 79187223900077411688054791) (lf 3408153) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 101716705222821) (lf 1116991672963498036) (lf 101716705222821) (lf 101716705222821)) (node (lf 7896134315035445444742) (lf 9150621013826612281444) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121016361) (lf 9445426598155821203470) (lf 8121016361) (lf 8121016361))) (node (node (lf 7600842271574581174410) (lf 3211601) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 106114751783081) (lf 1135023663659057236) (lf 106114751783081) (lf 106114751783081)) (node (lf 6510223433) (lf 14764703795) (lf 6510223433) (lf 6510223433)) (node (lf 663601) (lf 882786896194338836) (lf 663601) (lf 663601))) (node (node (lf 10330428896601853558792) (lf 107214061830190) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543129) (lf 1026913083681701928) (lf 4362543129) (lf 4362543129)) (node (lf 16711753881) (lf 7231817306008113594376) (lf 16711753881) (lf 16711753881)) (node (lf 17114833147) (lf 13153992772) (lf 17114833147) (lf 17114833147))) (node (node (lf 122606218076303) (lf 1135014318951071772) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592315) (lf 8265105201110486532124) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194654) (lf 6493920523659648335884) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841377) (lf 8117459208518689669180) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1204357) (lf 141304359002305) (lf 8707854103567829532742) (lf 1204357)) (node (lf 10773348927599102173218) (lf 878304193193394216) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 70922862567473) (lf 7379562412976084877352) (lf 70922862567473) (lf 70922862567473)) (node (lf 15772442787) (lf 120955675049996) (lf 15772442787) (lf 15772442787))) (node (node (lf 84122371432583) (lf 3359023) (lf 84122371432583) (lf 84122371432583)) (node (lf 15906250917) (lf 1144021520219095098) (lf 15906250917) (lf 15906250917)) (node (lf 745551) (lf 76973800554508) (lf 745551) (lf 745551)) (node (lf 15906726115) (lf 9445579720543152078862) (lf 15906726115) (lf 15906726115))) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 1135030264486920288) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295916693) (lf 891809487940640816) (lf 14295916693) (lf 14295916693)) (node (lf 2056371) (lf 130852219371546) (lf 2056371) (lf 2056371))) (node (node (lf 102815008792731) (lf 138551552508028) (lf 102815008792731) (lf 102815008792731)) (node (lf 94905178124558541550665754) (lf 1135032460087623780) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070875) (lf 7305649318299359805448) (lf 14967070875) (lf 14967070875)) (node (lf 114852565098911132447113276) (lf 140752253354076) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1409359877) (lf 3227907) (lf 1409359877) (lf 1409359877)) (node (lf 15369412773) (lf 1135014319756378152) (lf 15369412773) (lf 15369412773)) (node (lf 565315) (lf 8412616116499787612212) (lf 565315) (lf 565315)) (node (lf 130307497435301) (lf 8117414146134136815628) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1171595) (lf 3391803) (lf 1171595) (lf 1171595)) (node (lf 7449485359) (lf 1144019867797536832) (lf 7449485359) (lf 7449485359)) (node (lf 1925315) (lf 16577151002) (lf 1925315) (lf 1925315)) (node (lf 1957999) (lf 9445795893325266255886) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 3408249) (lf 117110136283283) (lf 117110136283283)) (node (lf 516153) (lf 1135043458626453624) (lf 516153) (lf 516153)) (node (lf 12618104422856248672278) (lf 76974940848136) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980582645) (lf 96768029491236) (lf 16980582645) (lf 16980582645))) (node (node (lf 51131384569883) (lf 1035935126880305176) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738221977629) (lf 7895963154052764991516) (lf 35738221977629) (lf 35738221977629)) (node (lf 121510733455517) (lf 7305793433487435923464) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104127525053) (lf 891802891542118436) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11074183301) (lf 3178765) (lf 11074183301) (lf 11074183301)) (node (lf 1384489) (lf 878307492533633076) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 9372081002112122585152) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846502) (lf 8707854071681992327180) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1216014782356905990) (lf 3342661) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1071961176731410574) (lf 1144024265844047944) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6375989319) (lf 12616958003) (lf 6375989319) (lf 6375989319)) (node (lf 1056879) (lf 130851816718356) (lf 1056879) (lf 1056879))) (node (node (lf 10268893331) (lf 3441023) (lf 10268893331) (lf 10268893331)) (node (lf 1564823) (lf 837756401773658142) (lf 1564823) (lf 1564823)) (node (lf 16711868617) (lf 6493920521460625080328) (lf 16711868617) (lf 16711868617)) (node (lf 2023639) (lf 129754184122416) (lf 2023639) (lf 2023639))) (node (node (lf 990878240020267148) (lf 900805696709787676) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 139100906021021) (lf 9150449837458353291292) (lf 139100906021021) (lf 139100906021021)) (node (lf 52232909938719) (lf 9445795890026731372552) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304358887615) (lf 8781532981377116962864) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13355786375) (lf 3195163) (lf 13355786375) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 1144013270727770164) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646665) (lf 1112466082901360648) (lf 1646665) (lf 1646665)) (node (lf 827433) (lf 107761669537806) (lf 827433) (lf 827433))) (node (node (lf 97316511015049) (lf 3375445) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879653521) (lf 1008923973604081750) (lf 11879653521) (lf 11879653521)) (node (lf 14698586323) (lf 14899634270) (lf 14698586323) (lf 14698586323)) (node (lf 958547) (lf 8781541973183208931348) (lf 958547) (lf 958547))) (node (node (lf 10268893321) (lf 107214867136570) (lf 10268893321) (lf 10268893321)) (node (lf 8120639513) (lf 900815592649981998) (lf 8120639513) (lf 8120639513)) (node (lf 1117010369560772760) (lf 8781343808202534502408) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17114816747) (lf 130855037943876) (lf 17114816747) (lf 17114816747))) (node (node (lf 855771350710796430) (lf 810734803673841694) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228341791) (lf 8412724189696705167388) (lf 4228341791) (lf 4228341791)) (node (lf 1843297) (lf 8117234002149041668108) (lf 1843297) (lf 1843297)) (node (lf 70927023808577) (lf 8781541999571487998020) (lf 70927023808577) (lf 70927023808577)))))) (node (node (node (node (node (lf 155653) (lf 70926889590881) (lf 1153029265336959044) (lf 155653)) (node (lf 8191210140077751713934) (lf 1008893187278503966) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 9298185919634883772444) (lf 12953575599) (lf 12953575599)) (node (lf 15101321437) (lf 6936669403027247153164) (lf 15101321437) (lf 15101321437))) (node (node (lf 13356032135) (lf 3178789) (lf 13356032135) (lf 13356032135)) (node (lf 828759099802157192) (lf 900827140340645946) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 44535120453641) (lf 16577003528) (lf 44535120453641) (lf 44535120453641)) (node (lf 991273) (lf 129751902421006) (lf 991273) (lf 991273))) (node (node (lf 96766755192968) (lf 3408215) (lf 96766755192968) (lf 96766755192968)) (node (lf 434227) (lf 1117010368419266646) (lf 434227) (lf 434227)) (node (lf 8043744303020015894674) (lf 16577822828) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023669) (lf 1071938082557263892) (lf 2023669) (lf 2023669))) (node (node (lf 828746454143238280) (lf 109964250185800) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526441) (lf 1135012668878323776) (lf 12953526441) (lf 12953526441)) (node (lf 6241869851) (lf 107761266884616) (lf 6241869851) (lf 6241869851)) (node (lf 9372081034554964132026) (lf 129755660517446) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1335431) (lf 141304224751809) (lf 999920069864292432) (lf 1335431)) (node (lf 11342749859) (lf 954855489308098600) (lf 11342749859) (lf 11342749859)) (node (lf 11806492703664705568816) (lf 9298059825442386935848) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7852630117) (lf 6493992581253686394892) (lf 7852630117) (lf 7852630117))) (node (node (lf 92919001391241) (lf 3375413) (lf 92919001391241) (lf 92919001391241)) (node (lf 15906349221) (lf 963875882702389312) (lf 15906349221) (lf 15906349221)) (node (lf 1486246157188972610) (lf 12013649934) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1941613) (lf 9445615749340171108366) (lf 1941613) (lf 1941613))) (node (node (lf 46731190542357) (lf 3244397) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025196665124454420) (lf 1117018061242564708) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832803989) (lf 107760126132292) (lf 14832803989) (lf 14832803989)) (node (lf 2007157) (lf 7231970438291049119770) (lf 2007157) (lf 2007157))) (node (node (lf 6862900449933387776138) (lf 878300893584719896) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126004373065261234) (lf 6198817663272125448220) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332555817045) (lf 8781388844198808289288) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067180253) (lf 140753327095916) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630618117) (lf 3326211) (lf 4630618117) (lf 4630618117)) (node (lf 6912548903) (lf 954858787842981934) (lf 6912548903) (lf 6912548903)) (node (lf 1728707) (lf 9298194940028278063156) (lf 1728707) (lf 1728707)) (node (lf 1099004218327990436) (lf 8707745985290935238668) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 17985404941) (lf 3375425) (lf 17985404941) (lf 17985404941)) (node (lf 91277957943850287122137102) (lf 963880284506996808) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832738501) (lf 98416626106394) (lf 14832738501) (lf 14832738501)) (node (lf 140203773485287) (lf 693635711844433940) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 117110136348821) (lf 3187075) (lf 117110136348821) (lf 117110136348821)) (node (lf 516119) (lf 756690508969213980) (lf 516119) (lf 516119)) (node (lf 14967038151) (lf 8707493781512778776584) (lf 14967038151) (lf 14967038151)) (node (lf 16980549845) (lf 120957285662756) (lf 16980549845) (lf 16980549845))) (node (node (lf 86322065875085) (lf 1143997877564981272) (lf 86322065875085) (lf 86322065875085)) (node (lf 11658900736126696767516) (lf 9297915703657241051164) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 139103053717661) (lf 8191246156226359771144) (lf 139103053717661) (lf 139103053717661)) (node (lf 9335178535360133824700) (lf 999889283538616356) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1543577607) (lf 3326221) (lf 1543577607) (lf 1543577607)) (node (lf 3825541157) (lf 963869285632622644) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821735768226848834) (lf 9150611991234194735176) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121016421) (lf 81373390077966) (lf 8121016421) (lf 8121016421))) (node (node (lf 96216999387271) (lf 3162443) (lf 96216999387271) (lf 96216999387271)) (node (lf 3288719401) (lf 1008922877850550356) (lf 3288719401) (lf 3288719401)) (node (lf 7449731087) (lf 13288128563) (lf 7449731087) (lf 7449731087)) (node (lf 1056877) (lf 8707601874500905631764) (lf 1056877) (lf 1056877))) (node (node (lf 14429642899) (lf 107212853870620) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361316282518) (lf 1144001176435408926) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101239449) (lf 8117233999950018412552) (lf 15101239449) (lf 15101239449)) (node (lf 17249018041) (lf 12617121852) (lf 17249018041) (lf 17249018041))) (node (node (lf 1302559) (lf 1008913529384468508) (lf 1302559) (lf 1302559)) (node (lf 16980123837) (lf 8412616103305648078876) (lf 16980123837) (lf 16980123837)) (node (lf 123710025097375) (lf 6936615359831718608908) (lf 123710025097375) (lf 123710025097375)) (node (lf 9445881521099734106302) (lf 999895880608383024) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 548871) (lf 70926889394241) (lf 8781650085962545086532) (lf 548871)) (node (lf 11208532131) (lf 1116979578335592478) (lf 11208532131) (lf 11208532131)) (node (lf 12819325087) (lf 8412616104405159706654) (lf 12819325087) (lf 12819325087)) (node (lf 140752589668572) (lf 9445426597056309575692) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 40134926082057) (lf 3326245) (lf 40134926082057) (lf 40134926082057)) (node (lf 163831125229602) (lf 1026922978950807610) (lf 163831125229602) (lf 163831125229602)) (node (lf 4899512329) (lf 135798813491208) (lf 4899512329) (lf 4899512329)) (node (lf 1925227) (lf 7231862345302922264590) (lf 1925227) (lf 1925227))) (node (node (lf 1812111379) (lf 3178845) (lf 1812111379) (lf 1812111379)) (node (lf 1482931) (lf 1144031966183538774) (lf 1482931) (lf 1482931)) (node (lf 51132995510293) (lf 792723697793630244) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007219) (lf 103364428267546) (lf 2007219) (lf 2007219))) (node (node (lf 50031738707987) (lf 123158389719136) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622825) (lf 1144024266179592264) (lf 16711622825) (lf 16711622825)) (node (lf 6107586587) (lf 122054918258696) (lf 6107586587) (lf 6107586587)) (node (lf 70926889492541) (lf 14898937936) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1597579) (lf 1157564759124410560) (lf 1071986461069115472) (lf 1597579)) (node (lf 15369281699) (lf 1008898684836642856) (lf 15369281699) (lf 15369281699)) (node (lf 141300197695665) (lf 9150620980841263448104) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778560549) (lf 8707601870102859120652) (lf 6778560549) (lf 6778560549))) (node (node (lf 6198790635083801870468) (lf 3522869) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129754989985956) (lf 1026926277485690944) (lf 129754989985956) (lf 129754989985956)) (node (lf 1925325) (lf 9932529684) (lf 1925325) (lf 1925325)) (node (lf 1639378441399517284) (lf 8781541969884674048014) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 83418980840616371656237074) (lf 3457393) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 103915996881045) (lf 1144039659006836836) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705007206597) (lf 1071964475467087940) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131061) (lf 8117450182627737239578) (lf 8121131061) (lf 8121131061))) (node (node (lf 8043618172539877081226) (lf 900827138058944536) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548349) (lf 9150296715071022415900) (lf 1548349) (lf 1548349)) (node (lf 68725718556701) (lf 8117360100739585015816) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719037) (lf 8117360116132747804708) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 15503532199) (lf 1026927929101942830) (lf 15503532199) (lf 15503532199)) (node (lf 11953868501719538221060) (lf 8412616123096857378880) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6913024071) (lf 8707754992490189996044) (lf 6913024071) (lf 6913024071))) (node (node (lf 13758505101) (lf 3522881) (lf 13758505101) (lf 13758505101)) (node (lf 131404458762415) (lf 1026930679290298440) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832738445) (lf 1153006175593095194) (lf 14832738445) (lf 14832738445)) (node (lf 1076488969238724782) (lf 103364025614356) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7822230218758660702340) (lf 3416479) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515687) (lf 900805697045331996) (lf 1515687) (lf 1515687)) (node (lf 15101255893) (lf 6493893499862860808200) (lf 15101255893) (lf 15101255893)) (node (lf 16443416757) (lf 140748495257636) (lf 16443416757) (lf 16443416757))) (node (node (lf 121506572230797) (lf 878297595318222876) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953559227) (lf 8264952078723155656732) (lf 12953559227) (lf 12953559227)) (node (lf 9298167940976811278492) (lf 990866690986868744) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 115457138711704186634747966) (lf 8781641061171104284708) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2617368583) (lf 3326223) (lf 2617368583) (lf 2617368583)) (node (lf 97318121824421) (lf 1026927929504596020) (lf 97318121824421) (lf 97318121824421)) (node (lf 127008023060679) (lf 9372081006510169096264) (lf 127008023060679) (lf 127008023060679)) (node (lf 843849) (lf 84671925010446) (lf 843849) (lf 843849))) (node (node (lf 6420178585566483398790) (lf 3293515) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702697) (lf 1035944475614822484) (lf 11879702697) (lf 11879702697)) (node (lf 16040845519) (lf 1466448) (lf 16040845519) (lf 16040845519)) (node (lf 7315529777) (lf 7231970434992514236436) (lf 7315529777) (lf 7315529777))) (node (node (lf 7895918115861830975622) (lf 92368640958504) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 900812294115098664) (lf 3825639449) (lf 3825639449)) (node (lf 16711950537) (lf 6051225685288554807304) (lf 16711950537) (lf 16711950537)) (node (lf 8389615723) (lf 130854501072956) (lf 8389615723) (lf 8389615723))) (node (node (lf 87421577519247) (lf 1116978478823964700) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905971869) (lf 9371846795140289593372) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202699579551) (lf 9445372553860781031436) (lf 140202699579551) (lf 140202699579551)) (node (lf 2105473) (lf 8707854091473201627184) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 9518817198302440767492) (lf 8657838145) (lf 1062958370958999622) (lf 9518817198302440767492)) (node (lf 1351717) (lf 878297596123529256) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 7084387486198430908456) (lf 17114325151) (lf 17114325151)) (node (lf 15772459235) (lf 107761535320076) (lf 15772459235) (lf 15772459235))) (node (node (lf 79791760605869319544422404) (lf 3244331) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1342130966965370914) (lf 1116999922454822970) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 13490512009) (lf 16577036300) (lf 13490512009) (lf 13490512009)) (node (lf 909419) (lf 7231916388498450808846) (lf 909419) (lf 909419))) (node (node (lf 10403111059) (lf 3162463) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 1117015862219309152) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509764628) (lf 135800692539428) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023603) (lf 120956614574106) (lf 2023603) (lf 2023603))) (node (node (lf 10404369013426366930962) (lf 136349106659448) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4094124059) (lf 1144037460319125600) (lf 4094124059) (lf 4094124059)) (node (lf 14832853147) (lf 6493992579054663139336) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792889672658419772) (lf 122060555403356) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 7158066364012550996100) (lf 1157563659344150720) (lf 8781650099156684619868) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 1116985075893731368) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620231151792) (lf 9150449850652492824628) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 125909316706469) (lf 8117360102938608271372) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7379454317793767399558) (lf 3506487) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1062952877964951692) (lf 1116999922857476160) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1925327) (lf 1071938082557026324) (lf 1925327) (lf 1925327)) (node (lf 15906676941) (lf 8781641049076476379150) (lf 15906676941) (lf 15906676941))) (node (node (lf 99516071190675) (lf 3539315) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 1135033563021803622) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 135805524607056) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 1062934181703188506) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129237069845) (lf 1008913529116033048) (lf 51129237069845) (lf 51129237069845)) (node (lf 33539064504349) (lf 7084306414808068325404) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492372788973043740) (lf 7231970428395444469768) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104664527069) (lf 882795692287361060) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10000375941) (lf 3227913) (lf 10000375941) (lf 10000375941)) (node (lf 15503581351) (lf 1144021519413788718) (lf 15503581351) (lf 15503581351)) (node (lf 125908377215173) (lf 9298167925027583557696) (lf 125908377215173) (lf 125908377215173)) (node (lf 127008828350631) (lf 1062926485121794060) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1171471) (lf 3227973) (lf 1171471) (lf 1171471)) (node (lf 855780697969049742) (lf 1117002671837872200) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6376005711) (lf 12013928496) (lf 6376005711) (lf 6376005711)) (node (lf 909421) (lf 120956211920916) (lf 909421) (lf 909421))) (node (node (lf 2080579607) (lf 3359103) (lf 2080579607) (lf 2080579607)) (node (lf 1466535) (lf 1134992877669023772) (lf 1466535) (lf 1466535)) (node (lf 15101255881) (lf 5682263782215928414216) (lf 15101255881) (lf 15101255881)) (node (lf 2040055) (lf 11811815472) (lf 2040055) (lf 2040055))) (node (node (lf 121508719730837) (lf 878304192388087836) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021045) (lf 8264979100320919928860) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825498701911) (lf 8707863076682223829000) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358985951) (lf 8117450194722365145136) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 9597689991) (lf 3424537) (lf 9597689991) (lf 9597689991)) (node (lf 97318121808009) (lf 1116999922052169780) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486430125394151096454) (lf 9298276031209849946212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6912811049) (lf 90169483231246) (lf 6912811049) (lf 6912811049))) (node (node (lf 7600842271574514024582) (lf 3244369) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524493969) (lf 1135023667417153620) (lf 97318524493969) (lf 97318524493969)) (node (lf 1513262256791076936) (lf 14765416540) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8657707057) (lf 8117450179329202356244) (lf 8657707057) (lf 8657707057))) (node (node (lf 1261038683667218440) (lf 98965711314996) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8120705081) (lf 1035920282936459304) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867253227720) (lf 7305604282303086018568) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16980599019) (lf 120959433146436) (lf 16980599019) (lf 16980599019))) (node (node (lf 122608365592731) (lf 1144000076588236828) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592303) (lf 8412679153700431380508) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161129118) (lf 6936642381429482881036) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023841345) (lf 891820483728162884) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1335429) (lf 141304358969569) (lf 8781641079862801956934) (lf 1335429)) (node (lf 10773348921001831055364) (lf 864783496760524840) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 11806208975238779568176) (lf 9298023796645367906344) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8634112179769926238370) (lf 122055186694156) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 92919001325703) (lf 3440943) (lf 92919001325703) (lf 92919001325703)) (node (lf 12685025421) (lf 900825487919087680) (lf 12685025421) (lf 12685025421)) (node (lf 876623) (lf 135799081926668) (lf 876623) (lf 876623)) (node (lf 16846266603) (lf 882783597659455502) (lf 16846266603) (lf 16846266603))) (node (node (lf 29138736029715) (lf 3514795) (lf 29138736029715) (lf 29138736029715)) (node (lf 64324987297813) (lf 1144037459983581280) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330785989) (lf 135801497845808) (lf 121510330785989) (lf 121510330785989)) (node (lf 1859795) (lf 7231862351899992031258) (lf 1859795) (lf 1859795))) (node (node (lf 120407194837147) (lf 139651064135806) (lf 120407194837147) (lf 120407194837147)) (node (lf 105016045559963) (lf 1135043455203901560) (lf 105016045559963) (lf 105016045559963)) (node (lf 14698569883) (lf 738665111048454152) (lf 14698569883) (lf 14698569883)) (node (lf 114852675792886373586534460) (lf 129757271130206) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 15369281669) (lf 1144006673658003496) (lf 15369281669) (lf 15369281669)) (node (lf 581699) (lf 9298059832039456702516) (lf 581699) (lf 581699)) (node (lf 134705543946405) (lf 8781496932788888633356) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1269899) (lf 3178813) (lf 1269899) (lf 1269899)) (node (lf 61026184060943) (lf 1144021520621748288) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925339) (lf 738675004706947098) (lf 1925339) (lf 1925339)) (node (lf 8523735143) (lf 84672327663636) (lf 8523735143) (lf 8523735143))) (node (node (lf 86321931657349) (lf 3424633) (lf 86321931657349) (lf 86321931657349)) (node (lf 466967) (lf 1144050654123114616) (lf 466967) (lf 466967)) (node (lf 12618104419007622332438) (lf 6493884492663606050824) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114405) (lf 103365099356196) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537050976269) (lf 1116976279800709144) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311925) (lf 8264898035527627112476) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053766813) (lf 882780299124572168) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 8117459195324550135844) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221666949) (lf 3195149) (lf 13221666949) (lf 13221666949)) (node (lf 2751782949) (lf 900818890849321012) (lf 2751782949) (lf 2751782949)) (node (lf 8412670170696942895236) (lf 9371900862525073948744) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108012517094375590) (lf 8781641047976964751372) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1216014783430647814) (lf 3162439) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 8781505959783715618958) (lf 1144024264971190339) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449731143) (lf 12617932860) (lf 7449731143) (lf 7449731143)) (node (lf 909393) (lf 6493992585651732906004) (lf 909393) (lf 909393))) (node (node (lf 10671562903) (lf 125353654517827) (lf 10671562903) (lf 10671562903)) (node (lf 2023615) (lf 864777999537930270) (lf 2023615) (lf 2023615)) (node (lf 14430052505) (lf 6936642379230459625480) (lf 14430052505) (lf 14430052505)) (node (lf 2039929) (lf 130853695766576) (lf 2039929) (lf 2039929))) (node (node (lf 990895282651873428) (lf 900827138327379996) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559221) (lf 9298023790048298139676) (lf 12953559221) (lf 12953559221)) (node (lf 69825364418591) (lf 9445804897225986129928) (lf 69825364418591) (lf 69825364418591)) (node (lf 140204578824415) (lf 891809488611885104) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 10134610055) (lf 3244315) (lf 10134610055) (lf 10134610055)) (node (lf 828759099802173604) (lf 1144021519816441908) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 44535120453701) (lf 1112467182413004808) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121000009) (lf 108861181181966) (lf 8121000009) (lf 8121000009))) (node (node (lf 97316510998665) (lf 3391829) (lf 97316510998665) (lf 97316510998665)) (node (lf 12953460881) (lf 1026938372113596502) (lf 12953460881) (lf 12953460881)) (node (lf 14295916691) (lf 16577708126) (lf 14295916691) (lf 14295916691)) (node (lf 958515) (lf 9445624759837960749076) (lf 958515) (lf 958515))) (node (node (lf 101715094446217) (lf 105562781081664) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526453) (lf 864790094165835828) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867253129368) (lf 9445426594857286320136) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17114816731) (lf 140750642741316) (lf 17114816731) (lf 17114816731))) (node (node (lf 999886538786652302) (lf 864777999202385950) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341883) (lf 9150593952646429409308) (lf 8523341883) (lf 8523341883)) (node (lf 53332690051153) (lf 8191020978444014092300) (lf 53332690051153) (lf 53332690051153)) (node (lf 8658083937) (lf 990899676335702084) (lf 8658083937) (lf 8658083937)))))) (node (node (node (node (node (lf 286725) (lf 70926889590849) (lf 8707854102468317904964) (lf 286725)) (node (lf 1335331) (lf 1026907585788018718) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 9150620974244193681436) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490653) (lf 7231817308207136849932) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 7305658333200028598407) (lf 3195173) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3959808035) (lf 954865384912748602) (lf 3959808035) (lf 3959808035)) (node (lf 4899528713) (lf 1112479277041090568) (lf 4899528713) (lf 4899528713)) (node (lf 598057) (lf 130851414065166) (lf 598057) (lf 598057))) (node (node (lf 96766755176584) (lf 3424599) (lf 96766755176584) (lf 96766755176584)) (node (lf 483379) (lf 1135024763170685014) (lf 483379) (lf 483379)) (node (lf 1744981) (lf 15972810803) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 8707854076080038838292) (lf 2056437) (lf 2056437))) (node (node (lf 1269787) (lf 116561319952468) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 1035937875122503752) (lf 12953526425) (lf 12953526425)) (node (lf 6376087635) (lf 108860778528776) (lf 6376087635) (lf 6376087635)) (node (lf 2072701) (lf 130855172161606) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597575) (lf 141304224555201) (lf 1062970465587003472) (lf 1597575)) (node (lf 99517145063587) (lf 954870334661230632) (lf 99517145063587) (lf 99517145063587)) (node (lf 11806492703664571351088) (lf 9371846801737359360040) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7315693637) (lf 7231862344203410636812) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187435657) (lf 3391797) (lf 110511187435657) (lf 110511187435657)) (node (lf 15906152589) (lf 963877535526600768) (lf 15906152589) (lf 15906152589)) (node (lf 1695949) (lf 16577052686) (lf 1695949) (lf 1695949)) (node (lf 7315742821) (lf 891790796914212878) (lf 7315742821) (lf 7315742821))) (node (node (lf 46732801155093) (lf 3309933) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447573) (lf 1117018065000661092) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443416773) (lf 990899676335603763) (lf 16443416773) (lf 16443416773)) (node (lf 8389599349) (lf 8117414153830718210074) (lf 8389599349) (lf 8389599349))) (node (node (lf 8043492070650799079562) (lf 864774700667502616) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9224227824150620029082) (lf 7895918118056491204636) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057749) (lf 7231916385199915925512) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180221) (lf 140753461313646) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 11342766243) (lf 954870335063883822) (lf 11342766243) (lf 11342766243)) (node (lf 1859779) (lf 8265042167208377647162) (lf 1859779) (lf 1859779)) (node (lf 9003074083391570215076) (lf 9445615748240659480588) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 147336437276676) (lf 3408193) (lf 147336437276676) (lf 147336437276676)) (node (lf 97318524477583) (lf 1008916277022687304) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480325) (lf 135800021450778) (lf 15906480325) (lf 15906480325)) (node (lf 140203773452463) (lf 8117261028144852451348) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123072213014) (lf 810733704497758236) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967038103) (lf 5460875831733246869512) (lf 14967038103) (lf 14967038103)) (node (lf 16980549813) (lf 122056797306916) (lf 16980549813) (lf 16980549813))) (node (node (lf 103914386186389) (lf 1144021517937393688) (lf 103914386186389) (lf 103914386186389)) (node (lf 11658900734477227950108) (lf 6862999529118679597084) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 9298167940976811344076) (lf 8707754990291166740488) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9445872510601273245884) (lf 1062939679261327396) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2617319431) (lf 3162383) (lf 2617319431) (lf 2617319431)) (node (lf 2751766537) (lf 1008905281906409524) (lf 2751766537) (lf 2751766537)) (node (lf 98530627489893313900199942) (lf 9298185943824139583560) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6913040457) (lf 6051198666989325418510) (lf 6913040457) (lf 6913040457))) (node (node (lf 96217938927759) (lf 3195211) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362477615) (lf 1026937272601968724) (lf 4362477615) (lf 4362477615)) (node (lf 14966972615) (lf 13289021510) (lf 14966972615) (lf 14966972615)) (node (lf 893009) (lf 7231916391796985692180) (lf 893009) (lf 893009))) (node (node (lf 10671546503) (lf 86871083409438) (lf 10671546503) (lf 10671546503)) (node (lf 1515577) (lf 810740301567524904) (lf 1515577) (lf 1515577)) (node (lf 16711852233) (lf 8191020976244990836744) (lf 16711852233) (lf 16711852233)) (node (lf 1153058410315284664) (lf 120958896275516) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 52228882915343) (lf 1026906486276390940) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472861) (lf 8486403079600620503068) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202833862815) (lf 7231763265011608305676) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881521099733975230) (lf 1062946276331094064) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 286739) (lf 8658034785) (lf 8781713136357328388164) (lf 286739)) (node (lf 15235063971) (lf 1116999920575774750) (lf 15235063971) (lf 15235063971)) (node (lf 17114325179) (lf 9371846796239801221150) (lf 17114325179) (lf 17114325179)) (node (lf 7181475939) (lf 90169349013516) (lf 7181475939) (lf 7181475939))) (node (node (lf 9740061028098481635332) (lf 3424553) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 163834346455074) (lf 1026927929907249210) (lf 163834346455074) (lf 163834346455074)) (node (lf 5436416009) (lf 639588116323221516) (lf 5436416009) (lf 5436416009)) (node (lf 7449976939) (lf 738668409583337486) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 3195229) (lf 10134659219) (lf 10134659219)) (node (lf 1532083) (lf 1026943869671735392) (lf 1532083) (lf 1532083)) (node (lf 12544308438262509879364) (lf 891802890870874148) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056439) (lf 107762474844186) (lf 2056439) (lf 2056439))) (node (node (lf 10404224882845128286226) (lf 125353990381668) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16711622809) (lf 1008923973939626070) (lf 16711622809) (lf 16711622809)) (node (lf 14967087323) (lf 129751499767816) (lf 14967087323) (lf 14967087323)) (node (lf 70926889361469) (lf 15838576720) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1335443) (lf 9482770506747171569856) (lf 1153051255569743952) (lf 1335443)) (node (lf 12148088997) (lf 1026913083346157608) (lf 12148088997) (lf 12148088997)) (node (lf 869299194305118384) (lf 8412616113201252728878) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 59930162274341) (lf 9445471633052583362572) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 7379382255801213173892) (lf 3359031) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129754184581260) (lf 1026927930309902400) (lf 129754184581260) (lf 129754184581260)) (node (lf 1679499) (lf 12013699092) (lf 1679499) (lf 1679499)) (node (lf 139104127639781) (lf 990869989521752078) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 83418980840616371454885892) (lf 3482023) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702322458773) (lf 1144039662764933220) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 108863664291910) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566565) (lf 9445615755937240875034) (lf 8389566565) (lf 8389566565))) (node (node (lf 1286173) (lf 954870333587488792) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 9371657643955939688476) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492374438441861204) (lf 8191147077034557440008) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224653533) (lf 8191147092427720228900) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 10000343173) (lf 3424519) (lf 10000343173) (lf 10000343173)) (node (lf 11745419427) (lf 1035935128356700206) (lf 11745419427) (lf 11745419427)) (node (lf 11953940559313576148996) (lf 9298059838636526469184) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927751) (lf 8781541968785162420236) (lf 7449927751) (lf 7449927751))) (node (node (lf 10537246853) (lf 3547567) (lf 10537246853) (lf 10537246853)) (node (lf 131403519221903) (lf 1035937874786959432) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906480269) (lf 12013830180) (lf 15906480269) (lf 15906480269)) (node (lf 1144045712696787118) (lf 107762072190996) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 7822230220957683957892) (lf 3441021) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515671) (lf 1026906486611935260) (lf 1515671) (lf 1515671)) (node (lf 14430150857) (lf 7231763262812585050120) (lf 14430150857) (lf 14430150857)) (node (lf 991351) (lf 103365904662576) (lf 991351) (lf 991351))) (node (node (lf 121508719730843) (lf 810733704162213916) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557187741) (lf 9297969746852769595420) (lf 106115557187741) (lf 106115557187741)) (node (lf 9298154428528259072156) (lf 999873890375827464) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 115457138711704186634616894) (lf 8781713118765142343716) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764852231) (lf 3227925) (lf 4764852231) (lf 4764852231)) (node (lf 92919941079177) (lf 1035926879670681652) (lf 92919941079177) (lf 92919941079177)) (node (lf 127007083520135) (lf 9298185957018279116896) (lf 127007083520135) (lf 127007083520135)) (node (lf 843817) (lf 6051225688587089690638) (lf 843817) (lf 843817))) (node (node (lf 7600770206283894702214) (lf 3342667) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12953460911) (lf 1117009265149542484) (lf 12953460911) (lf 12953460911)) (node (lf 14966972559) (lf 974928) (lf 14966972559) (lf 14966972559)) (node (lf 1056849) (lf 7305757411287486660628) (lf 1056849) (lf 1056849))) (node (node (lf 1253401) (lf 107213659177000) (lf 1253401) (lf 1253401)) (node (lf 8120639541) (lf 954855489643642920) (lf 8120639541) (lf 8120639541)) (node (lf 15101141145) (lf 6493947543058389352456) (lf 15101141145) (lf 15101141145)) (node (lf 8389615675) (lf 140750105870396) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606218076311) (lf 1116999920441557020) (lf 122606218076311) (lf 122606218076311)) (node (lf 16980091037) (lf 8412670146501176623132) (lf 16980091037) (lf 16980091037)) (node (lf 9371954918371161194702) (lf 5682263784414951669772) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841401) (lf 8781641067768174051376) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1106053) (lf 141304359002361) (lf 1071965570347958342) (lf 1106053)) (node (lf 55528894308389) (lf 810740301231980584) (lf 55528894308389) (lf 55528894308389)) (node (lf 9371810785588751483038) (lf 7379535391378320605224) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15772475619) (lf 108861046964236) (lf 15772475619) (lf 15772475619))) (node (node (lf 9740205152083657170950) (lf 3309867) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12685025445) (lf 1135014320964337722) (lf 12685025445) (lf 12685025445)) (node (lf 13490495625) (lf 76971183071244) (lf 13490495625) (lf 13490495625)) (node (lf 1007723) (lf 792711605111881742) (lf 1007723) (lf 1007723))) (node (node (lf 14161240211) (lf 3211615) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286629) (lf 1117015865977405536) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832804051) (lf 990882084149420068) (lf 14832804051) (lf 14832804051)) (node (lf 2056419) (lf 122056126218266) (lf 2056419) (lf 2056419))) (node (node (lf 10404369013426501148690) (lf 136352529252472) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4228341787) (lf 1035953268285292644) (lf 4228341787) (lf 4228341787)) (node (lf 14967070931) (lf 6936714436824497684488) (lf 14967070931) (lf 14967070931)) (node (lf 114852675792889672658288700) (lf 129757136912476) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1089541) (lf 3162371) (lf 8781713149551467921500) (lf 1089541)) (node (lf 125905424130181) (lf 1116999921246863400) (lf 125905424130181) (lf 125905424130181)) (node (lf 1153027620231119024) (lf 9298023803242437673012) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 134706081079493) (lf 8191147079233580695564) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 7379454317793767399556) (lf 3522871) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1433647) (lf 1135012668542779456) (lf 1433647) (lf 1433647)) (node (lf 1695883) (lf 10335182874) (lf 1695883) (lf 1695883)) (node (lf 16980484301) (lf 8781650056275731136526) (lf 16980484301) (lf 16980484301))) (node (node (lf 99516339626131) (lf 3252619) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 1144040762276560998) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641372183) (lf 135805658841168) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564533) (lf 1153006175592775706) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537051025421) (lf 1026904287253135384) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860085) (lf 7379454319987958022172) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492374438441811996) (lf 7305757404690416893960) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104664527037) (lf 8117450188125295378468) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11074117765) (lf 3293449) (lf 11074117765) (lf 11074117765)) (node (lf 15503515783) (lf 878304193998700596) (lf 15503515783) (lf 15503515783)) (node (lf 8412670172896167502018) (lf 9298276011418640646208) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143297191) (lf 1071933684510752780) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 25840603750407) (lf 3260741) (lf 25840603750407) (lf 25840603750407)) (node (lf 1071961176731410598) (lf 1135017066589290568) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449747535) (lf 11812134960) (lf 7449747535) (lf 7449747535)) (node (lf 8657952877) (lf 122055723565076) (lf 8657952877) (lf 8657952877))) (node (node (lf 5838675991) (lf 3383707) (lf 5838675991) (lf 5838675991)) (node (lf 1466519) (lf 1144000076923781148) (lf 1466519) (lf 1466519)) (node (lf 16711950551) (lf 81372987424776) (lf 16711950551) (lf 16711950551)) (node (lf 2089207) (lf 120958090969136) (lf 2089207) (lf 2089207))) (node (node (lf 121508719730829) (lf 864776899690758172) (lf 121508719730829) (lf 121508719730829)) (node (lf 12685107357) (lf 9297996768450533867548) (lf 12685107357) (lf 12685107357)) (node (lf 53332690001951) (lf 9445732839631948070920) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358985919) (lf 8191237171017337569328) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 10134560903) (lf 3490073) (lf 10134560903) (lf 10134560903)) (node (lf 101716168319113) (lf 1135006071473012788) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466154191170060422) (lf 9372081032898448162936) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 991333) (lf 96766553096206) (lf 991333) (lf 991333))) (node (node (lf 79724190736521) (lf 3260753) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751783057) (lf 1144030862913814612) (lf 106114751783057) (lf 106114751783057)) (node (lf 5839167571) (lf 16577691740) (lf 5839167571) (lf 5839167571)) (node (lf 13577380159482921353264) (lf 891794095449096212) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 84122774184073) (lf 107214464483380) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825541145) (lf 1116985076229275688) (lf 3825541145) (lf 3825541145)) (node (lf 1008923978503880856) (lf 693629114774667272) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980599003) (lf 122058944790596) (lf 16980599003) (lf 16980599003))) (node (node (lf 122606218043535) (lf 1144021518205829148) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592287) (lf 9150548916650155622428) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918370892693662) (lf 7231790286609372577804) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 8658083961) (lf 8117459212916736180292) (lf 8658083961) (lf 8658083961))))) (node (node (node (node (lf 1597573) (lf 141304358969537) (lf 9445723866517553774662) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 878307491728326696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 96718788228421268288241712) (lf 8412616109902717845544) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876069) (lf 129751768203276) (lf 1876069) (lf 1876069))) (node (node (lf 110511187370119) (lf 3457327) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906349233) (lf 900827140743299136) (lf 15906349233) (lf 15906349233)) (node (lf 745539) (lf 1071955127001006092) (lf 745539) (lf 745539)) (node (lf 16040943843) (lf 8117450176030667472910) (lf 16040943843) (lf 16040943843))) (node (node (lf 46730922074131) (lf 3309923) (lf 46730922074131) (lf 46730922074131)) (node (lf 93091568025198314593337380) (lf 1144037463741677664) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 117112149942421) (lf 891820490371940420) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859763) (lf 738675006653104154) (lf 1859763) (lf 1859763))) (node (node (lf 120409073885339) (lf 878287699444989976) (lf 120409073885339) (lf 120409073885339)) (node (lf 138001394393243) (lf 9150395792063801491480) (lf 138001394393243) (lf 138001394393243)) (node (lf 16846119067) (lf 8117306057544056471560) (lf 16846119067) (lf 16846119067)) (node (lf 141304224768237) (lf 130856782774366) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 4630585349) (lf 3260675) (lf 4630585349) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 1144021519011135528) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 811075) (lf 9371846808334429126708) (lf 811075) (lf 811075)) (node (lf 1099008066820260036) (lf 9445579719443640451084) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1155085) (lf 3277117) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 954873081494143048) (lf 7449468967) (lf 7449468967)) (node (lf 1794187) (lf 792718200235491354) (lf 1794187) (lf 1794187)) (node (lf 7449927727) (lf 6493947549655459119124) (lf 7449927727) (lf 7449927727))) (node (node (lf 99516339658901) (lf 3449251) (lf 99516339658901) (lf 99516339658901)) (node (lf 516147) (lf 1144050657881211000) (lf 516147) (lf 516147)) (node (lf 14967038163) (lf 6936606350433440595976) (lf 14967038163) (lf 14967038163)) (node (lf 16712114389) (lf 107763145932836) (lf 16712114389) (lf 16712114389))) (node (node (lf 51129237020685) (lf 1116999920173121560) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311901) (lf 8412471988117571960860) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218709) (lf 8191237149027105013768) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345131196) (lf 8781541981979301953572) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221798021) (lf 3244301) (lf 13221798021) (lf 13221798021)) (node (lf 2751782921) (lf 900827139937992756) (lf 2751782921) (lf 2751782921)) (node (lf 8412670172895966150788) (lf 9371909869724328706120) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720617126) (lf 9445732841830971326476) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1216014783430770703) (lf 3211591) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1071961176664227982) (lf 1144024269602144328) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5302181903) (lf 16577429564) (lf 5302181903) (lf 5302181903)) (node (lf 909361) (lf 7231862348601457147924) (lf 909361) (lf 909361))) (node (node (lf 10268893319) (lf 83572548526104) (lf 10268893319) (lf 10268893319)) (node (lf 1368215) (lf 963857191340261406) (lf 1368215) (lf 1368215)) (node (lf 16711868569) (lf 7231790284410349322248) (lf 16711868569) (lf 16711868569)) (node (lf 13872528070710259515448) (lf 140749300564016) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 990895282651873420) (lf 954870333855924252) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557138589) (lf 9371810766343270563868) (lf 106115557138589) (lf 106115557138589)) (node (lf 105784551419033653416149022) (lf 5682236762817187397644) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 140204578824383) (lf 8707755012281399296048) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11208351879) (lf 3277083) (lf 11208351879) (lf 11208351879)) (node (lf 792726454291169416) (lf 864793392365174842) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 4899528773) (lf 666607519627640840) (lf 4899528773) (lf 4899528773)) (node (lf 8120999977) (lf 9530114062) (lf 8120999977) (lf 8120999977))) (node (node (lf 79724123619464) (lf 3424597) (lf 79724123619464) (lf 79724123619464)) (node (lf 106114751733905) (lf 1035945571368353878) (lf 106114751733905) (lf 106114751733905)) (node (lf 14698602707) (lf 15838576691) (lf 14698602707) (lf 14698602707)) (node (lf 1007699) (lf 990873288056635412) (lf 1007699) (lf 1007699))) (node (node (lf 10268876937) (lf 107215269789760) (lf 10268876937) (lf 10268876937)) (node (lf 12416622761) (lf 900818891184865332) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867118911640) (lf 90169080578056) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17114816699) (lf 13288210502) (lf 17114816699) (lf 17114816699))) (node (node (lf 999903581552459926) (lf 900806796221415454) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228243487) (lf 9298167905236374257692) (lf 4228243487) (lf 4228243487)) (node (lf 70925010329693) (lf 8781316788803793485836) (lf 70925010329693) (lf 70925010329693)) (node (lf 8658083905) (lf 999906875724660804) (lf 8658083905) (lf 8658083905)))))) (node (node (node (node (node (lf 155655) (lf 8658067553) (lf 8781641078763290329156) (lf 155655)) (node (lf 303139) (lf 1035914785042776094) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 9298275991627431346204) (lf 17114341567) (lf 17114341567)) (node (lf 17248821471) (lf 693631313797922828) (lf 17248821471) (lf 17248821471))) (node (node (lf 1122313) (lf 3227941) (lf 1122313) (lf 1122313)) (node (lf 7181033507) (lf 963872584167505978) (lf 7181033507) (lf 7181033507)) (node (lf 5436416069) (lf 1112497968739041288) (lf 5436416069) (lf 5436416069)) (node (lf 8120770601) (lf 140747018862606) (lf 8120770601) (lf 8120770601))) (node (node (lf 1204243) (lf 3490135) (lf 1204243) (lf 1204243)) (node (lf 417827) (lf 1135024766928781398) (lf 417827) (lf 417827)) (node (lf 51132995625029) (lf 15973376110) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007267) (lf 90170288537626) (lf 2007267) (lf 2007267))) (node (node (lf 32437673631771) (lf 117660831580246) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711688377) (lf 1117002668415320136) (lf 16711688377) (lf 16711688377)) (node (lf 8255168603) (lf 9127460872) (lf 8255168603) (lf 8255168603)) (node (lf 70926889607261) (lf 140750776959046) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 1204363) (lf 141303956119745) (lf 1153042459476590672) (lf 1204363)) (node (lf 125905424130211) (lf 963862688562855976) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197744817) (lf 8486529186987256873000) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315693605) (lf 7305649320498383061004) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261177481) (lf 3424565) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906349197) (lf 1008911878976176192) (lf 15906349197) (lf 15906349197)) (node (lf 1679555) (lf 1112479277443743758) (lf 1679555) (lf 1679555)) (node (lf 8389501035) (lf 8117459183229922230286) (lf 8389501035) (lf 8389501035))) (node (node (lf 46732801187861) (lf 3342701) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 1135032459752079460) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295802005) (lf 990899682174271556) (lf 14295802005) (lf 14295802005)) (node (lf 8121131109) (lf 9445579727140221845530) (lf 8121131109) (lf 8121131109))) (node (node (lf 8043618172539944263818) (lf 878307490654584856) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126003273486450842) (lf 8264852999531353325596) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332555767837) (lf 7305703361494888349704) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719085) (lf 7231916400593078714404) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 11745435815) (lf 963865987097739310) (lf 11745435815) (lf 11745435815)) (node (lf 1613893) (lf 9371846811632964010042) (lf 1613893) (lf 1613893)) (node (lf 1099008066820014244) (lf 891789697402585100) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 9731940485) (lf 3440961) (lf 9731940485) (lf 9731940485)) (node (lf 131403519221927) (lf 1008916280780783688) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758931085) (lf 999883785980239898) (lf 13758931085) (lf 13758931085)) (node (lf 1144045712696983758) (lf 90169885884436) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7822122132367603810436) (lf 3375485) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515699) (lf 837755302262030364) (lf 1515699) (lf 1515699)) (node (lf 14430036119) (lf 78074452492296) (lf 14430036119) (lf 14430036119)) (node (lf 16443547861) (lf 129753378816036) (lf 16443547861) (lf 16443547861))) (node (node (lf 121506572230805) (lf 756690508633669660) (lf 121506572230805) (lf 121506572230805)) (node (lf 11658900736126696718364) (lf 7084360458003596869660) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8265136760400524181660) (lf 8781541966586139164680) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2089087) (lf 1071946878650286116) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764803079) (lf 3211535) (lf 4764803079) (lf 4764803079)) (node (lf 3288670217) (lf 1008913530995081268) (lf 3288670217) (lf 3288670217)) (node (lf 98531217785703672605851654) (lf 9371972920119112007752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913040425) (lf 666610815545278478) (lf 6913040425) (lf 6913040425))) (node (node (lf 113810124972175) (lf 3244363) (lf 113810124972175) (lf 113810124972175)) (node (lf 4362477609) (lf 1026937276360065108) (lf 4362477609) (lf 4362477609)) (node (lf 16040714439) (lf 16577511494) (lf 16040714439) (lf 16040714439)) (node (lf 892977) (lf 792714903646765076) (lf 892977) (lf 892977))) (node (node (lf 14429708439) (lf 107212988088350) (lf 14429708439) (lf 14429708439)) (node (lf 4362543157) (lf 837761899331797032) (lf 4362543157) (lf 4362543157)) (node (lf 14295834777) (lf 8707529810309797806088) (lf 14295834777) (lf 14295834777)) (node (lf 2056315) (lf 122058407919676) (lf 2056315) (lf 2056315))) (node (node (lf 52231030431771) (lf 1026927927893983260) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685058205) (lf 9150485866255372320796) (lf 12685058205) (lf 12685058205)) (node (lf 122610245099679) (lf 639588118269378572) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881518900173848766) (lf 1071953475720052784) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 548883) (lf 8658034753) (lf 990900775847329862) (lf 548883)) (node (lf 15235080355) (lf 1135014319085289502) (lf 15235080355) (lf 15235080355)) (node (lf 12819226783) (lf 7084360464600666636328) (lf 12819226783) (lf 12819226783)) (node (lf 106993846205060452603936802) (lf 96766418878476) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 9740205143286557491204) (lf 3162411) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 163834346553390) (lf 1035935129162006586) (lf 163834346553390) (lf 163834346553390)) (node (lf 13490512069) (lf 639588120886624268) (lf 13490512069) (lf 13490512069)) (node (lf 893035) (lf 8191093037137563779086) (lf 893035) (lf 893035))) (node (node (lf 10403094675) (lf 3277149) (lf 10403094675) (lf 10403094675)) (node (lf 1466531) (lf 1026943873429831776) (lf 1466531) (lf 1466531)) (node (lf 12544308438262509879316) (lf 90165322604580) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023651) (lf 108861986488346) (lf 2023651) (lf 2023651))) (node (node (lf 10404368998033204142098) (lf 125357412974692) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9150449853405299277976) (lf 1144031962760986710) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14832853203) (lf 130851011411976) (lf 14832853203) (lf 14832853203)) (node (lf 68726792364093) (lf 15972810832) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1597587) (lf 1157564759124213952) (lf 1153052355081388112) (lf 1597587)) (node (lf 11342749829) (lf 1026927928699289640) (lf 11342749829) (lf 11342749829)) (node (lf 9445602264933595545776) (lf 9371846805035894243374) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307497681093) (lf 7231916387398939181068) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 7379454313395251101828) (lf 3408183) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129754989985932) (lf 1035935129564659776) (lf 129754989985932) (lf 129754989985932)) (node (lf 1695939) (lf 891794094777851924) (lf 1695939) (lf 1695939)) (node (lf 16980484331) (lf 999877188910710798) (lf 16980484331) (lf 16980484331))) (node (node (lf 83418980840616371656237060) (lf 3359091) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 6936804533563976614036) (lf 1117019160754192486) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 1062958375723958342) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566549) (lf 891797393983979546) (lf 8389566549) (lf 8389566549))) (node (node (lf 15944730714125) (lf 963853892469833752) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738222026781) (lf 6641584557038233780252) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839366271999406669852) (lf 8707655911099364409352) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224653501) (lf 8707655926492527198244) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11074084997) (lf 3178761) (lf 11074084997) (lf 11074084997)) (node (lf 15503515811) (lf 1116988374428614702) (lf 15503515811) (lf 15503515811)) (node (lf 11953940565910645915652) (lf 9371846814931498893376) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 990868890010124300) (lf 6912794663) (lf 6912794663))) (node (node (lf 13758603405) (lf 3178821) (lf 13758603405) (lf 13758603405)) (node (lf 131403384938639) (lf 1035937878545055816) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 16577232932) (lf 1695823) (lf 1695823)) (node (lf 1144045712428351662) (lf 108861583835156) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7822230220957885309060) (lf 3506557) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2023609) (lf 1035913685866692636) (lf 2023609) (lf 2023609)) (node (lf 16711868629) (lf 639585919246123016) (lf 16711868629) (lf 16711868629)) (node (lf 1040503) (lf 107763951239216) (lf 1040503) (lf 1040503))) (node (node (lf 103914386137229) (lf 878300893853155356) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472891) (lf 7084387479601361141788) (lf 139101174472891) (lf 139101174472891)) (node (lf 9298167940976408625308) (lf 1062924286098538504) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 115457138711701987074490430) (lf 7305793455477668479024) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 4764917767) (lf 3375385) (lf 4764917767) (lf 4764917767)) (node (lf 97318121824393) (lf 1035935128759353396) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486466157489772093634) (lf 9298276029010826690656) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8121016393) (lf 693632413309550606) (lf 8121016393) (lf 8121016393))) (node (node (lf 7600842263877932630150) (lf 3178833) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879702673) (lf 1117009268907638868) (lf 11879702673) (lf 11879702673)) (node (lf 16040714383) (lf 2023504) (lf 16040714383) (lf 16040714383)) (node (lf 1056817) (lf 8117414150532183326740) (lf 1056817) (lf 1056817))) (node (node (lf 1261038683667218452) (lf 95667176431662) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362543145) (lf 1008898685172187176) (lf 4362543145) (lf 4362543145)) (node (lf 16711950489) (lf 6936669400828223897608) (lf 16711950489) (lf 16711950489)) (node (lf 8523833403) (lf 108864805060676) (lf 8523833403) (lf 8523833403))) (node (node (lf 105014032031887) (lf 1134992877333479452) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401697948) (lf 9150539909450900865052) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8265145767599913156766) (lf 81373255860236) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8658083965) (lf 8117450201319434911804) (lf 8658083965) (lf 8658083965))))) (node (node (node (node (lf 1138821) (lf 141304359002337) (lf 1153030364848586822) (lf 1138821)) (node (lf 10773132748219717271556) (lf 878300894658461736) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1581121) (lf 8412553059507934543912) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 9395896332) (lf 15504007331) (lf 15504007331))) (node (node (lf 9740205152083657170948) (lf 3326251) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11879620749) (lf 1144016569262653498) (lf 11879620749) (lf 11879620749)) (node (lf 110514207752328) (lf 98415686582284) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040960235) (lf 8117414147233648443406) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 3277151) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 1135030260728823904) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916741) (lf 999889285216452644) (lf 14295916741) (lf 14295916741)) (node (lf 2056403) (lf 129752707727386) (lf 2056403) (lf 2056403))) (node (node (lf 87421711769747) (lf 138548129915004) (lf 87421711769747) (lf 87421711769747)) (node (lf 8254873627) (lf 1117018061578109028) (lf 8254873627) (lf 8254873627)) (node (lf 16846151899) (lf 7231862342004387381256) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672121417788) (lf 130856648556636) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 872488965) (lf 3195139) (lf 9445804952201567518828) (lf 872488965)) (node (lf 12148056197) (lf 1134999474403246120) (lf 12148056197) (lf 12148056197)) (node (lf 1153027620096901296) (lf 9371810779537410097204) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 134706081079461) (lf 8707655913298387664908) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1155211) (lf 3359035) (lf 1155211) (lf 1155211)) (node (lf 3288719375) (lf 1135014321366990912) (lf 3288719375) (lf 3288719375)) (node (lf 1794243) (lf 12013748250) (lf 1794243) (lf 1794243)) (node (lf 1135037413930598604) (lf 8781713106670514438158) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117108525670547) (lf 3375481) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 1135043454868357240) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672326) (lf 1112519964743286878) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7852433461) (lf 9445795899922336022554) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129237069837) (lf 1035911486507892760) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860061) (lf 7822176177757792567324) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766869) (lf 8781496930589865377800) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664395965) (lf 8191237164420267802660) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13221601413) (lf 3326217) (lf 13221601413) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 864790093830291508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7822338331541218279556) (lf 9372062987713613070400) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846534) (lf 1152998479011381260) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 43433863667727) (lf 3293509) (lf 43433863667727) (lf 43433863667727)) (node (lf 1071953480082833550) (lf 1135017070347386952) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436465167) (lf 16577331248) (lf 5436465167) (lf 5436465167)) (node (lf 7449976913) (lf 129752305074196) (lf 7449976913) (lf 7449976913))) (node (node (lf 5838725143) (lf 3408255) (lf 5838725143) (lf 5838725143)) (node (lf 1564839) (lf 756691608480841758) (lf 1564839) (lf 1564839)) (node (lf 15101255833) (lf 6051198663690790535176) (lf 15101255833) (lf 15101255833)) (node (lf 2023655) (lf 122057602613296) (lf 2023655) (lf 2023655))) (node (node (lf 846763051944411276) (lf 878307490923020316) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980091067) (lf 7379562406379015110684) (lf 16980091067) (lf 16980091067)) (node (lf 69825498701855) (lf 8781713103371979554824) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358887647) (lf 8707746005082144538672) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11208302727) (lf 3162395) (lf 11208302727) (lf 11208302727)) (node (lf 101716705222793) (lf 1135014320561684532) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486466157489704943750) (lf 135805658841139) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 827465) (lf 103363622961166) (lf 827465) (lf 827465))) (node (node (lf 97316511015053) (lf 3342673) (lf 97316511015053) (lf 97316511015053)) (node (lf 12953460905) (lf 1144030866671910996) (lf 12953460905) (lf 12953460905)) (node (lf 14430150867) (lf 14898937907) (lf 14430150867) (lf 14430150867)) (node (lf 1007733) (lf 8117459186528457113620) (lf 1007733) (lf 1007733))) (node (node (lf 10268893333) (lf 102264246198330) (lf 10268893333) (lf 10268893333)) (node (lf 8120639529) (lf 1134999474738790440) (lf 8120639529) (lf 8120639529)) (node (lf 1117015867253227672) (lf 8707556831907562078216) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980598971) (lf 129755526299716) (lf 16980598971) (lf 16980598971))) (node (node (lf 122608365592719) (lf 756691608145297438) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523358271) (lf 9371909845535072895004) (lf 8523358271) (lf 8523358271)) (node (lf 9371950412022486253726) (lf 666609716033650700) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023808609) (lf 8707755023276515573828) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1138823) (lf 141304358772929) (lf 8781713137456840015942) (lf 1138823)) (node (lf 10773348927598900822020) (lf 900812293779554344) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11806492703664705601592) (lf 8486403086197690269736) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6778806341) (lf 130851279847436) (lf 6778806341) (lf 6778806341))) (node (node (lf 92919001325701) (lf 3178801) (lf 92919001325701) (lf 92919001325701)) (node (lf 15906250893) (lf 954868683447631936) (lf 15906250893) (lf 15906250893)) (node (lf 876611) (lf 1112519959240359948) (lf 876611) (lf 876611)) (node (lf 16846282987) (lf 8707745986390446866446) (lf 16846282987) (lf 16846282987))) (node (node (lf 29139004465171) (lf 3309929) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025198314593337364) (lf 1035953267949748324) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832804037) (lf 107757508788275) (lf 14832804037) (lf 14832804037)) (node (lf 1728691) (lf 9445471640749164757018) (lf 1728691) (lf 1728691))) (node (node (lf 102815008776339) (lf 756688309610414104) (lf 102815008776339) (lf 102815008776339)) (node (lf 138001528610971) (lf 9298023787849274884120) (lf 138001528610971) (lf 138001528610971)) (node (lf 9224371956933029675162) (lf 8191093033839028895752) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224768221) (lf 140752387571806) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1409392645) (lf 3293443) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 878304193596047406) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 9298113875234985246772) (lf 1614019) (lf 1614019)) (node (lf 1099008066820260004) (lf 882782498147827724) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 147336437276676) (lf 3309885) (lf 147336437276676) (lf 147336437276676)) (node (lf 7449600047) (lf 954873085252239432) (lf 7449600047) (lf 7449600047)) (node (lf 1925259) (lf 846761396367941658) (lf 1925259) (lf 1925259)) (node (lf 8523735087) (lf 6936669407425293664276) (lf 8523735087) (lf 8523735087))) (node (node (lf 99516071190661) (lf 3506553) (lf 99516071190661) (lf 99516071190661)) (node (lf 417831) (lf 1144052856904466556) (lf 417831) (lf 417831)) (node (lf 14430134471) (lf 7305541231908302716936) (lf 14430134471) (lf 14430134471)) (node (lf 16712114357) (lf 108862657576996) (lf 16712114357) (lf 16712114357))) (node (node (lf 51131384569877) (lf 1134990678310223896) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810909) (lf 8486258964412544385052) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890928797) (lf 9445615746041636225032) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872513900345000124) (lf 9445624768634053771300) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1105927) (lf 3260685) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 954862086377865268) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 9371954905720602493000) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 8781713105571002810380) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9961593105864873598982) (lf 3227975) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1450033) (lf 963886877818667092) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 13154803780) (lf 7449862223) (lf 7449862223)) (node (lf 8657952849) (lf 738671708118220820) (lf 8657952849) (lf 8657952849))) (node (node (lf 14429659287) (lf 107212585435160) (lf 14429659287) (lf 14429659287)) (node (lf 2023591) (lf 1008893187614048286) (lf 2023591) (lf 2023591)) (node (lf 15101239497) (lf 7305577260705321746440) (lf 15101239497) (lf 15101239497)) (node (lf 17249018101) (lf 107764756545596) (lf 17249018101) (lf 17249018101))) (node (node (lf 8117414155484147122316) (lf 963877533110681628) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472885) (lf 7822320292945868685340) (lf 139101174472885) (lf 139101174472885)) (node (lf 105785658228184424664121374) (lf 78074720927756) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140203773386943) (lf 8781541988576371720240) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 13355835527) (lf 3293467) (lf 13355835527) (lf 13355835527)) (node (lf 828755251310133384) (lf 878307492936286266) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 40136939708425) (lf 9127223304) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778593321) (lf 120955809267726) (lf 6778593321) (lf 6778593321))) (node (node (lf 792713258540826760) (lf 3490133) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 864788446912512144) (lf 1035945575126450262) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14430134419) (lf 15839158380) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 999880487445594132) (lf 679987) (lf 679987))) (node (node (lf 12416393365) (lf 109960827592776) (lf 12416393365) (lf 12416393365)) (node (lf 12416622745) (lf 1135006071808557108) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 96766150443016) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 120959567364166) (lf 16846250171) (lf 16846250171))) (node (node (lf 999903581552459918) (lf 900827138461597726) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341871) (lf 9371954881531346681884) (lf 8523341871) (lf 8523341871)) (node (lf 70925010329681) (lf 9445399575458545303564) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023611969) (lf 1062957271447371844) (lf 70927023611969) (lf 70927023611969)))))))
set_option maxRecDepth 524288 in
private def p34429 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e40158027002e052c2ba84571342299457089b1158a04940a9808b1aba080c50149a18ea61d941c6857507020e1c1a68349017602e45408a5713421ffc0a98a7921ba27e2540c017095a00ac22b80270ea61d941c0838d02960e1c1a68349017602e44098a9f134a2a6c092815301162a5c4fd42039502080a54bc2031aba2a062a1910093532bc44058a9e85b328cc39d873f05b2298c53485590cfe296a16cc0290e7e005c39d823d0e7a1ce451984bd095a009c00f8a810ab215542ae80b10b8a052c16c89a9150f2b9433f8abc935326a410a89b5164e2b2409285a50116358a4d4ca87136a19fc4d44a87824a3b846ab85a501162b52540c73914662c14540880715f12a0639d8afb042a1cf456f80290e7e005c11e8027003e15bc2b5814b135e02c456081250116355a323c3870c8e153c2b088759546204c57c464790ea0e1c3238adf153e15544098ae090eb0e041c38a5714c615544098a648c8f009c00b8381071a052c1c38a33003e1cdc3238a87024a21d42ac8555016231f40458a079536204c562487586060d945518875140d291e18f89b7914a2114438816e8c8f0e1c1a58349146602e44db8a811546281c3238241148e0b7436287fd16112a0651983870ab22a043428a9a9503005c00f838d0ab202c42aa8a33136e2a1c09280270702052c1a6834b06921d4c25a80bb017200ac54b87150cb6247c1018813158a351450149b79502009c00b8381071a052c1a68349017602e487f8203136d2a5e1a4834701760ea42aa8a87024a1cdc1b28acd152e1ff458d4a9786061ffc54b887582de0eb443a831f108e22a2566c349068e005c00f838d0ab202c42aa83810ec21d4c51980290fca14f43908611047a204c16c4a87871a0e1c4d289af0aaa204c4d84a81848643ec3238a81140f0d241a380bb150e0ea43be877716121fcc58249b7803e005c4db8afd140e04942ac80b1159a35160458d44a1ff009c00b8381071a052c256802b003e43fc4db8afd024a15642a180b108ae2b34881c08b1aba440623e8d5ea1ff090c87d864715020d341a48347097a12d405d80b9150e0ea43be81f90bed2a061a48347017615642aa8673158a2a043ff83a90efa2b6287dc387154615643398a9a8c8f1cdc181838d0ec20e1c1b284ad0056005c1f883ad068a22b442588a3063e0c740928213042a26bc4da85590aaa115c86b86b10c8d28ce87d8a32a0d305bc1a2906910dd43f6439893d118d43ee00f801721f628ac2b7856b12d202c487850fb8ea6204c4038a1b146e0e1c496c7390ec924ae496892aa1f3101c3b8815982b21f9287bc3e503b943d638c8362a1e71dc439050f1817202dc07e4159897a12d405d80b9005600a400f80170bde05640fc50ef81fa264a4aec0fd12b9351605d80b91a8a35940f28d5285b312b400b802b08b226c45708b0d14ca2b14224821505b143b60fc85eea1d743ac4098807156943ae5538809162d43a63b887bb053a1efa873cab110262c4a872c16b06c5438e6f790e1836e3b4a77cc4611df1437e4238874a1bb17ac10150db861a1d543be8720a1b30c2c198433586160cd286bc9b1137e202c4d250d582fa02c2869c0b9016e0402868c9551201433e3b887e285b3022c6cb42d785ae0d5c16c50cd8416095a865c59303491f1618683a30e1a0d8a197c30b065d1f063e287050f8143265d98c0f0766304a863c30d0eee0e9a862c37306da303a861c7410f86430638a863ea17f0c341d050bd8e861f0a85dc3f308460d1483488c28c831d5c12786170cb110de32087070c8d10ce21b8349086542e61a4835704fd42de3a3863ca16b207c20387e4a1670e2414050b1816e014c06850af8856109c1b1491f8a8611c2420c841123d42b649188d3926a234a855c4cb00a60744068504580ae4112854c2c3068a226c49e88b088e71104239489d925a2272141c24b0cb909f613e834b050505660ad81590bde12f401950a7817203ba852c2530c221962851c0b901da03bc05780ad02ce103c1c4904aa0fb121483e50a19286223a84fc43910b2233c2258505018a06b42e6509d8872189401e844c9077030442e883b11a6113284dc5b12133217c84bc929121d425621c862d0899424e21c862d00921132848c697212200c400d82110cb618e4363845d0d6e1dec3a184f90e414246127824d0d95423e3a08720a11b00ec1328090912b210444a508b8d2e1302844c0490872113410f908791ae222648c8888a10b16543904891928a2242841c2bb01b5420682d8882a0ab4154448507f8b321302829c04120a6030283ec067012141ee34982b9051941e602482610c56086a83bc0af015a41d61c4827aa0e70e1421a50718a721c04481906f929624c246dc94311b541b6442894510a141ae1a288a320d32554456506784e602ba832c88f12862162831c06d01b5418606d905f89360a3282ec85920b7250c4325059928621da82bc87920ab251443350538436414642e8887926a221a1a1c33b0686107a827c5a50e5e1e5209dc4f50a7104c6098813b0065413627586cea0971d5c1258362a09310343be83a4a08f13bc0794235844e08d40195045898e1162821c3f508454106129865ea07f198433c8c2aa07b092c32c503b8192078281cc08108ed08be1b383ad0839088e111822f00652e761b383711739) (ReplayFast.packedGroup 6 0x5320ffc40503f107ee0fd835903fd2a5e0ac89eb1486080c5388a970dda3b4254bc4b5017602dc015801f024e048457689bb0a3e15442b3847115a22a5c0d78e1508fa384a54bcf0d08fa3c3a521c159017602dc5218a8583b227ac540ca6d1387270c0de8a7583663802536c0bb016e29b2521c1591466290c3234a478eaa43e2521c119148628cc0ac820314e20da418180bb016e009c00b85670a9a26ec0a28b0103ba05541d58a7507ca2cdc3988a4694eb157c8734a43946605641018a8114e20da45768a43016e02ec0138017029a077454283ed166d290e05d80b703b227ac0938a7514852a165388aed0e6e0c0c05d80b7004e005c54281d903ba04640a583ab0ada156c18f8b13160222a42d284f5108e23fc2874a8595da29c4013801713d6053409385ab14852a0651981590c8d26fe75f81b71ddd080e1018159150227ac05d80b707ce075a101c159150227ac4df8ad104062bb451980b9016e046409e89bb06ea2a142d081d3152e154c2e08b01166e13d40aa872f0a1e23ec551c84510e205c404390ee952f12f425680bb0b8a431c54890e7162612f425a80bb06f610c42038405167617cc50585d71ece2a1e1c98f14950b056454089eb017602dc1f381dc8837242420d88cb9092232a540c159137e2b441018aed146612f425680bb016e009c00b81ad1502051c0be856d1626171c2d38f131c3206d46c48f6504ca0cac7a14a81835a05644df8ad104062bb425e84ad016e2a042e385cd0ada26ec0918a851bde06d41f48eca950b02ec75d4a8182b226fc568820315da29d44e14a43817602dc5214a75817602dc2d38b130ada26ec0918a6da1c63aea521d0e31d89270e05d80b71c323b4c0d78f12937f1a1451949a98c2218f2456d0fd02e521ce49e88728f0f10041d04203840628cc0ac855f0c8f1a14568420382b22c4c3a5830b100e1fec8738b3716760dec1ef87710666148c3df415982b2080c5198647048629943a987870eca0e1c4098a568f0f1ce44038a748c8f090c29984b50056007c2b5847114b619cc53683950cfe29a21cac7530e7626841a5876484871d4c39f83810ec9056610185330ea628cc25a84ad0056009c00f80170626090c3b2873b0e7a11740ac856f0ad6052c0588471150e19e44da8647159105660148313002e1d4c12187650e7608f439e87390e4628cc101878702b2201c57841599466080c3a982430eca1c8c39d87390e7a00a41898017047a1e1c1ca870502b2201c5934159895a12f42e285330ea619fc456857115aa1fc456c840702b122b610a83690626009c00b814b115a201c4df48ad86061d440aa812506423b8445185fd1096290a3c3c4ad097a1714015801708ba0da418983030ea2009c5708b0d162e13d410a867f158a15c40a589b1024a0c847708edd11461e1c30f892e872b0da41818395115a2b845868b17042a0eec18e88a5108a21c433f8ac50ae2435c0aa895d824a05ba456c39506d2202c4d48b27042a22b486b85710cfe2b52456c30302aa04944db832090eb252c4384395895a12f42e2802b002e11741898027153e2a9c5558ab5042a16947da8449153615c40a590d7024a3b82121ca330626080c3a885330ea612f425a80bb0172009c00b834706920d341c38761071a25742b585650296090c4e18a9f154e269439b812502aa2a0453e8a85157222b454f8737154e12f425680bb0b8a2ad42d28ec5072a21d2542c75107f621d2540c0bb07521ddc3be8ab50fe22ae24e1c5330056009c25e8503069a0d241a38751138605544098ae10e6e0494542871515022a243bb90db162e1fcc58d4a818e6e1d445404a8581760ea45448a8187e221d2497c84b125e1c02521c9010275281e868886e938712f425a80bb0172270a121c2030a6600ac25e895d0aca15ac1c68387069a0d2451983690ea612d405d80b9003e281c23b8a430486270e86b89b10ffe270c456c77121da1f92121c34b06920d1c1b483030ea202ec0aa8a8115c2090c4d487ff02e62bd4437877110960ea44568a8507e20d12540c15506061d4405d84f50e6e04940b8886f10e2212c4228901114a23ec09d831f0a1e0eac1d685fd217e2a22521c751153e2a9c4d284f50e6e04940aa817110de21c44258845120223ec09d85fd0a1d281e4ae85650ad60e343b08387069628cc1b4830304061d4c5038a43153e26945558737024a055410a81710642298e4fc88709487204c33c8b0c940f2684308848f0c7a1ac4875495d870e28cc4ae85610d0a281a4d0c6110cb525761018533003e005c1c680b1070e28cc1898753004e052c2ba89a112b9280646289f9929622924aec0b9016e25724d0c017095a00ac22b8533096a007c238834b06920da4181875102aa268455e8a9f0116090c0b9886f109622b41a283f707e20fd457a8a85140217944d7c77d0fc9090e121824115d2290c32e86c50ffa2bd24d0c533096a007c0158471024a440c878897e90eb0da4181826504ba41ac19042d9909622b41a242038ea628cc25a84ad0056009c00f801705b21d941c68381040615842aa856b0296115c56f8a63135e11c456080b10c8f049488142038ea60b643b283870406156443a42038ea60b643b28647071a0e1c519801f002e02c4101854f10e9223649e888c84071d4c3b28381071a0d341a484ad0176)) (q (ReplayFast.packedGroup 6 0x2ac42e0834907121f943018a810d0226942af8a9a8b83285455885c10d022a6a2e0c55f0ada170430189a5150117062af856d0ee21d543f283570f7617044cf441b926e054440789ef0eaa1dc41d48a0315220fc43f0855f0ada154c57689bb16020dc40aa875109ea28ec3f289fd06ae104c2088a0b149e268417287070e8a196c538845f075a106c29d4a3b817602dc30189a5150926863aa8a0313762bb43b88027002e1f941a483570f7617044f5814715111eee3b887bf13421eea3f0c755140628ec12587e093430a8c874827a8fc328ec56887710eaa12d40158027003e005c56a8a0b1342247c23887e50fc2152c2ab853f06a2194457689bb0e421d14538814b024a2b7a4d0c9a10cee2c8a51dcad10cd62cba4fec7710eaa12fc25a89fc936f04844db8a1a93df1ff44078151142a2cea49bc151126e28544f74a37848e0bc4169492d8ea624b2515c5430bdd289e28a8720926f0f8c49b4a2386160df43a28a1f845a0cc249bc151126e28563a98a03871624b24fec7e50fc227de20886ca93df2994873493782a2295c58987fb126e2cea4e1c35706920a0249bd0e70706101c21782fd13251d963a9838b0ec924063a987648fef049c777431f8282171a0acc937120105460ac880d146e0c7c0a8815914561fdc5218a470ab61a1c56247f782b20c7c3fb48ab94f2049c57a48a5837e3822425c9c314d921161f081dc863f05440ac80bb016e27bc18f81d90b82280a1d4c40d07510c7e05d80b9109607ec2ab856d0ac6046409e817d063e1ca43958a5e863f296c00b84ad0056115c3a686831446287c5138a1513ee13d40ab831f108a240c29d848508fa360a18fc303017602dc45288fb063e143c1d585a103b9212e2ab856d0ac602ec05b860303ba07641d58119027a05dc0be90f11096288c3438abc90971ca4455884b0d0e28ea425c8ab1146212c48089fd0d0e2b02455c72914b6289c50a89fd0606242418f8849909222aa52dc37706da285251dca1f14b60ddc50dc303063d27f62e8874d017602e409d8157143627f42f281f915b210145824a1b817602e44b281f9080a1a1c50d49ef82a215b40ac89ef152e271a4f7c9ef02a215b40ac8afd02fa28ea3f0c7550ee21f8251dd0f112d21a1c4bf4a1b93ee286c2f287f914752c163fc8a9a95fb02ec05c8a6d0c0607ec56f89f70d0e27f2574c94b11f527be0a88563097a12b44f789c715d22be62e689c293df05442b6815913de2ba454b4af188f6385a574c563002e12b4015856d08ae155c25a801f08e202ec05c80b71386180c0fd8ae9035e377c70a8e131c36385c0f28af095d302ec05b8ae91c012bc623d89fc95d3270c05d81bb1e163c443dc86e91e2d27be0a8856302b212b425e85cd13de270e08c80bb016e270a508cadf14212b865198170959b054c0b94a9f8b822a7a4d8c30b07be0dec3a2833282a326c40a84a9f817602dc87b4a978d0e27620a8c15102b21fd451d49fb8eae26824d2c0bb016e009c00b814702960fac0ee499f804e005c0a380bb017207ec4ea8a9f134a2a244fd415182a2056401380170eaa28dc3b8899f0c0617042de8ad5216a051c570880f13aa2a7c4d28a8982462b7a4cfc159146e02ec05b880f1362267c50d8407159a2a2421881dd06f62a5a566c99f004e005c1f283df15992a0605d80b703b22a044ea4ae1901e27ea56fc0bb0172398c76a81e51d7524de4aa893694071a0c5014ad5817602e42f281fa875302ec186877d075127be40089ee959b051454bca15138e04845364a3782b226c4501c801146d26c6341815882a305640a88acd152e290c3b887f707c61f043df8745140626c2566c80d02b12a9e1f187be9547231c49dc93d12752a5e400880d162d2a2601380170ee21efc3a18745029529f63a087be94871fd458d415182b212f425681510b8e290c0e98a5794ae299640687f694af10cc4068a029487054425684bd0b8a171c05d80b7159928ce86f893e866f0c2c19b415182b2148c29081508f0f02ec186878694070bec4c449b1816e00a400b82a90d6208f2401c30b06f60cca0a8c4bd095a02ec05b815103ae172c501880d017602dc0eb8a651362200c4f04a038176431c05b81d701720c2c1998349069a0dec0fc880d13c22a245538a03075e061c7854803824202ec05b8def0c8f3aec0da8eca82a3191c2e18151145620441f18a1a82a30fa40a883e30fef203c553415186ee1fdc40883e3075602ec05c8a57157226944ea83030e560f5c0908a7d063e3aec4528187108a27ec438841303f205440b746478d0628ac4018a36840727e449c4159817602dc5198159040629c41b48a43152e191c5518b1315aa148c2e181d7166e202c1f08ab095ab12f425680bb016e009c00b814b0b8a2b361f681d6954726ec5388303017602e405b8027002e180c2e085bf03f62cdc576814b14161cc409281d702a60eac18f8aa31149191e0ac8a97017602e405b864703ae05f48774647952e0f840ac8647166e20245584647952e0fb43234847882607e2323c15914862a5c2e08b13040629c405d80b703ae431c0bf8a910c8e0eb45588431080e1fec59d464782b202ec54b8a33040629c452180b703ae04642e18aed0e6e16841b48303063e22a442388ff0a1e13d4580855b0c8d2a5e5218203152e009c00b8ab58a46) (ReplayFast.packedGroup 6 0x410605c904681e702e40795039888240e25cec37317390e9e18683a68fd31d543f447e38eaa1f8a0d2c0bb0349140e221850288af10fc22b47e78eaa1f9a08bc311022d0cce18583328cb71d5c32d503d8eae410232fc7570cbd195e3ab865695bf1d5c81e46598eae196232ec7570cb911d6220847488e31104238461b888a186a22ac43f08a9117621f845c88b310fc22c4211861e0842078c0b901e103b605c80ec81a302dc06845498eb21522077c4ef01dd1c4e3898ade924b10fc49241518fd60542822c0b7215524a621f9044922f24a448b5151892602b28a7c327028945364688850a297139c260512b8b2244aa877c43921dd4526220848f12492c5e2618b169457139451550cd858a43328a3c2c506c545162619143887e147c22e514189de44fe16686caa27b0144261843f0a3e125422b407580ea01dc1b148579182215a05ac85b017d02ce0598015016944ee3a087bca27310fc261851f00ba115a89bc78f0b6144d60338ad8a267181c418506f868a1c0483788ae81df02e403e82cf01dd44c63a087c2a25f0dec1c28144a25b07ac1b1512b8b1e1c82894c01d0981449e70b81b51e21233644a887e916b0d1446688b490f3251443c51259f1206e47885123870610b2889c0b90b3207c488951219c22447e7b281b71e154476428885b928a216a88dc23104f9446622184c0a22f10fc02e8458a22b00dc87f4b0181762c02824c30d2091243e487892911a9444e0d2802101d943a63bd87e490ef00dc43b488fa1d2223a888c073009a02aa887c7d905a21b32884c40522120802886d10d038206e4700510d9c3206d4789510b8e2a1a7c32d86d0874b0c341d25109869a10b2883c5230b894416189814aa20700dc061885b128a214487f510189ee1c824ddc603137543fe133907c926324c438050fd8326003414850fb80a6070c087814ca1f3056c20781f89e6b0e4c79a50ef8086189441d490d921a23c204bc4c321dd025604b8001012943de1ac842ca1df10fc87785c4a1e3104c3f250ef8a56146c86950ed825a21b649a886ca1d7042c0c950e99286233a482c93d1209439e12382d487470c341d150e380e603d48534b138fae2c4a86ec073009603d405750d78c12172a869c4c1216b1a7c34e8720a0d70dec2164fb5887e014424a84589ddf08f447dc32706c521d643a88fa9d7f00bc2604e0982da051a3efc7df0be5358e38387150f8535763eb86cc9aaf1ddc1d14d45888a1c8263ec38508592cee2fe85b0966f0c9c0a54b2fa142248245ec9291179218e4608862963706d40614b178a3e171a486c94512192c4e30385f2961302dc03980f501d92c1605d810f21952c06087859903492bf601b80c095eb1d643aa85f695db1d643aa85ec95bf0d4c38e865890ef02fc42c885b1286251443b8851031e001c0484a0b835e282a4f9c1af13e52b6601b809095ab051c1ee814a90fb24a443e47a18f421eac3904ac580f212442394ac185a61b4255ec527028d2ae6188830f0065228648c88a0934b010c4d2492580b6130c29684568beb246449245f18bea12c42f84ab1896612ec2f749af8eaa10344d747e58eaa1f921d0c3d70eee1ef2198c30d07a20ccc19883a100b208a4087803288b7014424a845a954f0e2c1404a9f8ed21d3c3f786bf0f952a6e185813d06fe0cca542c0bb13fb0c344fe4a81950202dc5428a88952f18ac8444a91840e414a432c8651286213a544ce0f036e3d52542ca85035a12f425685230b992a1605b8e0f150206bc7644a8181763c2253cc62b043d29c6431868f118223b647684a294db23444784a658086297e0608a5b89e6295e43188c111ed27f620583a0885f101c217496f818221740488853926a214a49bc4bf096a02e449b90d313fa25bc16b8403149f0b4c12986c692df02e473a84bf096a1b344b749fd87522b544fe8964926f02e405b8101017239d405d8f09126e07947ab81ff075227f605d8f0912ee0e4c0c38f4d07c2258249bc0b91cea02ec4b281fb13fa24dc0ff87d712df25bc1608f5a88371fac20d4a479402286a521c0bb017210140b381f883ff12f405d84b5017217cc2f6854503fd0e66182839894770d341a481f893fb02ec05c89fc946f230c4a9c95512a5287e2c481e5031d28461ac84349417042c0c74a0393420302468c94511a124de05d80b9126d27f62028435069a07e24f9c10b017e063c4f7d05910b126964d280be9377148c2e349a58896268643188c111b124de20782d306ba07e245bc8df126a21a2455c4dd00da030c453d05d01b1212e0be80ac8fc324f445347bb824a286a38cc955116d17060db8d688b7b092c32d441b926e0544013801708362a7c3dd85610e86158c2de855f0fc217043df87c10e2e1c6445581451095267e2018a3691570e0c50f484b8b7a1d0c256802b002e14c435884588b832a7c2e08027002e0f7c0a2884a8fc31dc455347bb82a2106c1c18937153e009c00b87bb0eaa1dc420390b50c0610c421a83df05fa053442589608f77054420d8383126e28543dd830b0e8a0f7c50f47bb953e170405d80b9004e005c0a687bb0c0607ec3f087f5115628423f0c0bb017207ec5768a711416049c56f47bb804e005c54f814d109617064f587f513e5106e20d893702a2285455887f5157217043a08675155517063b88755142a))) (q (q (ReplayFast.packedGroup 6 0x131486584570c5e46f493a91baa50f06040bc8362a50b1d0431f528389be22ba8a3c0ed228e429a940c37f066549fe2248aaca4fb05f48acc07301f2456293dc6030b8d49e60fa81f706c5451e2079146a4ef013c03980f920cd49d62ce84c0a4e7071c938c10f035149be0f7926d898206a4935c77f074549a6428885b22a9499e0f180f2a4cb21744699046a4c7099404a5261869207f292fc6090b892cde0bf8b36a4bb1a4c146525b89de03b2896c07b00fa0d8a574c1ef2259240e27a85390a1e2ba44815259898a46b292bc05b24ab1314929c52708ad4946011823ca49f42d483f524d82fe05dc1b15233888248ca4aac17d12a9435602690d4a497071c4aa5249809e02b405882730201491e0ba8362a48b020c1b15243821e0134291817d028d490629e8502a0bb036482e80bea47f1a5c83fc0bb20fd48f62058906a477099483e523980c2023a91bd227017d418615b820720c148d644a883e8237081c10b811b107148ce34b914aa46326848b040dd89c2079406e522f828a1d2c0a34a9184c22a42916c043245718ac914c0c1244f268422652258d361a64390522380860adc901d20320c548860a281470e96436290fc57f0b6548763a48336a437042c0d78a1ea433119c15a86490d9545be349820722dd485e89587210d36130290ac67b1781484e30e844ca42322cc48a520f887e1314260520d8d2622ca905c4db2361482629f8502a3f713846ab51ed891647ea55ec05b157922de26288b6a22f13848f648b78c72445a0a7c467116e418a0a4c14f00320522903cafd240b447456c520390ce480642d80c0a3ff186c8fb51fd8012414a8fdc03704ca46cc8a68ad88d5b1314317863508a644ac2e686ad098147e62cd8720a3ef132435b91198f661e8c89591190e4147d62048906a22b47cc88a51efa3de02fa8f9d11d15f947c60de850b134947be42e8853011d47b60f280d8a28b017431c9144a3d713bc58451e9922a17728f3c45908ae1304317863509f2165c39051e588fa476a8d2c0512349478e24a80aca3c313248efc7ad0d6d24d64308859112a416c49a51dd898a124431c90caa3b718ac22651d985961b328ebc50b0895475649991d390ce216c06151d1906a47328e7d0a1239b216406251cb80ba18e422e51c9a37611528e3c83310621dc43f451c58c22196282fd05f1aad470e40a87bea123138c848515b89b6456a8e0c52708b946fe43e84a2a37b1a6c34c91bb8a2e149439051b98b06064a8dbc863017d46d623291b5089546c6315847d236146d646d88cea36718ac245844ca363113432688cf11b6119a8d7c493015d46b60288527231146ae3a187bea353014c0a651a789f6045a8d2c49100f202b28d1c895051946862478928a33f1f5c2f6519d821606cc0c7519b82c205940195199a0b603628cbc7850d55450e02b84cb22854656103828ca327233c2c188aea0ff13ac83f51918c3a11628c7c2b501b5463622b918b8e8e18fa8c4c49508ad461e03c8032a30b150c2375183856e460c43380daa307224434782b71166004414648438d1e081c42188eca3031a3c459517f828e45f63a4823906fe43628bdc4a501a145de8bb828ca2f301d40555177912e23b28bac4c700ae03428b9c4bb0d8d45c633b8679012145be160828ca2db2164061516b841600ca8b4c5830321147628e8720a2cf06f401f80c4a2cb016c22e5163894216c2319c6330c761c828b0c50b089d457e39d86110c7d453e8a78362a2bb14142d7515b8c9a119a8acc04f04e602aa8abc10f0349455601b80bea2a7130c02d852d08b9444e34788aea21f162448c510b80c20362870c2cd01e1428e2738470a123018416080da9aaf018406d49f389d201fc0794955821e051a4a5c77d081a0e8a4a4c1e5143e001c06c494584de09dc1b1494389d201fc076493d80c2216482d80da926b036c004828c92670adc8314931856e036a48fc4b12121247603990a292371c34885483b808620ea48cc03f13e5244e277910e8fbf13ac3ef47cd835e43823aec4e5123d112e21c844a889f10e4227444d8872113229bc7510a6d14e63a8853882771d4409d474d8e9a1d7229dc7510a751d3e3a787cc8f9f1d3c3e747cb8e9e1f2a231c43b08c511a621d846888cf10ec233432386060c8a18ec30306390c86181832088cb10ec232422f87e208ba483c30d1aad23f62769112909b24f44264071927a01c2460c93d11f9210e4608842912f230444b488b9182222a440c8c1110121ae460886a916725144594837928a20da442c945110923fe48d890691d7246c47f48e9929624c2473c94b129122e64a588b89133255444c460f9232183a45fc919117d20e649a883891bf24d446f48af928622ba41ac943106923964a189128e0324cc380460f923a183a251c8e90945238e47384a29167239425148b191d6128a457c8e309450d164598344909b22c41a2483d915e0d12038c84d00e1004e41e8012906f20dc00948439086004a41fc83f002520e641c8012906b20d400950cf817602e40fd506389ba418a865c05108b1116e21f845a953f0ffc54f45bd8eae16f2862c755219d42ae05d90caa14b0ddc862509d8eae4292141c7570505069e05d81a6834702ec0d141a9817606a20d5c0bb0355411e245909c88ef110423b446f888211ba075c0b901d5) (ReplayFast.packedGroup 6 0x6ec7b453d58b1a13942f6539b8912018426b885910ba416c42980db01b202449cd815307fa0904834c37520d14f4e0da8948a7a3015c22e53cf82fa15f29e6c2f9055d4f2e0528104a793032415753c789ea143a9e2c40507094f0e47a84f294b7296c05f514b8882452a9e0c07f09d211c2481c15712050e161c28430a77f2d445a6867d16853afe75f81a8a77b012c06853bb891e11529dcc48909e5494600a9250a76f080c19053b5a1420a2a9d9c4c308b94ec617d8432a36701248d953af89ba11929d6c4d709e54eae0f2910aa75306ec05f53a7898611529d2c1d302911f9e20987e6a74718cc9d0c05d08b94e7e030919901212ad6185831115694e762ea8902913b2274464539b891200f40475399808603029cbc4d701b546a63418b7097fb0c2c18891a897a72f4c5fe8dbaa72b1ec42e44949a0b2416c2708948a727098418c8220a7231894243844ca71f26840625237808648da9c6c16300654e2e3288476a7131b9c3788ffea70f058401953858ba604ea85dc2e1048242ea9b5c06d09ba037a81cc65120712ff624584851fe52f4e2438481091a36e25e5cbcb17a60ed45fe4c21a6d630829c1c4bb270312a435b537f909225429bec719128d4dee0218a0308954de625d84b126ef1d5c3aa86c6a6eb01840485373810211ca9b8c059028920ee21c883aa6df1b943738e94a6db415c50f52e380b205240a3830b25c54dae34086850cee30a29b4c0750161308661086790d06318a610cc210cea3072235c54908d615f2453c061114d4d9e0f185eea6cb06dc2c1818ea6c706f48b390990b5d4d8647888d123ad4d7e2a3904a9167160426988b2a6bb153c238535b90ba216c46988f1089613cc28285f90b91173e03684668b93172425485cea6b302b4057824720e916d684b85b4a4d707c4935802501d94d5e1c4827e88cb01b4232519d8b064672487c90f0b654d56225890f0b5d4d4e0f781eb25114d4626690b0864b05ec1928144a69f1a3c148534d80ce11929a5c1b72693010c05f53478042164c0e581a92156172c20583d7120d4d1605680af02b625128bdc04b22f6438a9a1c4ef214d21be27790e28df3124c058855d08e114e60aa836b02de21bc43890d113f214e437c8a1aa68316640d3477580662ae412683628ee71dcc3ba84c0a4ab016c2479254a67f0394100533d87fe1f2a99dc47b09e54ce621f84c309814cde3b78398a66b1cbc2d58794a6670f74218533180fe13a4853532f8e5e0dc41dd87baa65b01e42388557015928ce394816f14661d32995c7f307ee107a989c3f5083d0fae1f58a9a8ff31ca43fc93130e994ca63a28a9aa64f054c4ae4aa39546308460f866318392a8e551867d0ce23182551cc690cce318a402c80506e61d34551841e9677160459d532583ca162497380d8a647163427584c0a64344ac3d185c4a63f0104060504d8fae413298ec4b10da14bf630492fca6370b044339062956312cc55885ed08261f8a98cc8531c114aae9559156a62f164c2e3531580f642ba989caa308394c4628a852124491476297851ca61f1664986c1c322ad4c2e1c885930351467e275919ea333466442751d1840e4742984c83910b949ae276926aa60f0ad4078451b8d361a64295851b0e4123de43588f6a60b0a5c79d49278216160c421488b9116249a981c85711ed4c063eb85f0a5db4bb423352f589a24bd297fc26520a54bf63d685c4a5f7218442c888911b6119c336866104354bce26880372403480497952f991be23ca979c06710a2237497952f789da17ba97ac067017e216442e88db10a64bce233866d22694bc63728f62a5df00fc06052ed8cce41f244fd05b113d434e22090d2a12b01244479094a0f3081c024862b20f2421c22652eb8b320802974c6970d994b9e43588ec960307c458040e78962039c8ab517f80ae45fa963c749258d4b96103821aa5bf099496f52e3821a0d8a970c44d11ae236444488570436002404851bfa37e064a933c2b524cd0e963bb83a4a5bf00ec313923b25bb41b410d52db8c3a24a2958c20725614b660be9110a563012495852d7a10e086a906c4db24194b5642b8090a5a7451c968c1f501d94b3e3088720a59b165c2ca92a0a5970124316844ea59301b426e80d89c1300f4225808f0a0a38224ddc58d03a226ea8bfc10f22fe43ea963c23921b14a662939298a58b2c2420790e2a58713b40fb8b08a1a7139c86952c1856e0a2a95fc2b7051b1a3c14652bd835248f40d252bb89262476274807908e6247423852b980f21104249875ca107138c84152b78996072c068527b8896141493d52b58582418a959c35d05a94ac68f2908720f14ab62c68543255a1304957c61508ed4ab62a1865908ed49be93790aa8efb172c2e387430ee61c82361c58d0a86180c23b86c30bd910363be840d0fc54aae20581a8a3af011c8eb52a989da07c458452a78b3a166c95052a58d3a46ea951c4c7087e02dc07b926b83e2166407680f109820084164926b03554a8631786350e41438607b90e0a53f213c46d915aa3d321e48f4529d872206a294dc51f2533123c22b5297849e185c108529589222492949c85d0a0a234c225528980e603e48a3894525114a46026852d22a6051c0a6874902f64362947c6030b894a3630e9052a517078c8ab528982f6444293ac051087e)) (q (ReplayFast.packedGroup 6 0x9a6201826905ea2632134c4bf096a02e452782d682a32cac3b4878500d21fac25f84ad016e0ffc35b8a9f12ae27e445c88e702a20bdc4c69449287a0abc1f082ad151629a41d589e504261cc43ca839903660c8a0a8ca2d05c609a449b4069897e005c00f84b5004e02e4034815108362c9c29b8b2b0fe61fb43f88aab16462c344cf8383048615bc2b585610aaa29245348901136a2b24572814b15f611c438381250b7a2c7c36886c11df114de03481510a6e0e0c203843500d2054429b82fd131914de034841b164e202455543e7a85e2a2a034c06907a302dc05c839782022632144c15306e222b4989406980d20a644c682f928da4f32034c06904d22aaca2e8a69075650c4a36406980d22aac134c2fb131901a603483f107ee5192034c0b700d229a413489e507ce38f41448fb084d314dc0348a690b16231c462887311ce3db41f483d1164e2a2c1cb933515ca1d2c4028b23070215a42a78335136a2bec08c837104d1162ea34898c8a6f01a405d80b71e3e382c144c041040e511a08fc88901af21840604069882e0b7c4ad80bb016e02e41818367083a231c46187e10e32035c6658f271e3e382c738829d0082081c0348f370d1e0a244f28537164e1aaca268921151620d41cc811f0dee286a29bc3130f0a1cc41f78a1b0722047ca05428987aa0fb45459453164d035e16f8367083a231447388c712761f8405d80b701ae38f4716828913ca0f541f68a8b164e0e5c39887951436168408c81d8851306b41448a1b27c6049c0908b2315ca15a44da4289862602dc00b80270e561cdc18d8b2315ca37fc2b4814481af0b7c1b3841d118e21cc3f080d7035e286c395873716462b942b4854f136a2bec134c15502dd035e16f8367083a231447388c91256230c44c89530e32231c482888d0fc202e44c682f905de28b452482410d062c8c13480d71d320b0c14e86d31d7109a601b804104d1035e160895b018a216446d89490f9e2cac1d48a8b01ae0a2437a84d70cda1a1445785cf1592162c2ac853715f551b6516868304862c8aa2ec3ad28b951261d48b2b289a2c9c05b82af055a0eac1e583d104262aac53483f706ce1cc4a24831ca87b02dc17d943ca8c7222441f4a81816e0ab41098a8107d220545348b2306ce518a540c213164e2a041f38a6906ce1cc418e4a81882e279454083ef05ce08b4516546b8e62286aa34c2df05f210741b78a2ca67b1dbc1f880b9267a1f2c52486b905de0b5aa33c0bb016e07744f283af2241519654583a91655518e395831ca8c30deca2fc74521b151761dd8a8b289a2c9aa2dc13d03ad2be625e84ad017602dc08c81d7066627943a2874b15f1516605d80b928af39dc1c98e6aa1f302ec05c90f8a8ab1cac9f1533d8d7e1ff43b7933ca85f02eca1754538eda0e623a7c7f30ed21d3aa28c8090849513e20486cc81af1a3c060886110b217d482c86ab0eda1cc41cc87951436160c8ce810b01ad4f3614a80b70052005c9e6823ca323464497248a7914e4552a26c0bb07ae431aa25c9530f95249e0228926946f28dc989544993f2231420f428fa1424164147828b094200340c9544781825116828821e900b1c944024287a612030206bc0d501ae20d414388aea7ef160c9fb89ef0185290e05d80b903f612f425a8a43104a20642f65443897a12b405d80b703ae07740a185c4a8831dbc3a75269806e01849348090a87f1214232543d87b60abaa1dc61d246d50e63b785d70e9d01ae33c923680d301a4035884ca86f1014218505f90b2416c430889520bd50d61c08332a8670e0439f90d89163137445848bd836a0e4c06283c5117a217aa18c4bf095a02dc1be822d056243643a487450d6d264e4b48683132550be20490bea85b02ec05b81d6a857081c844498993162624019442f870e2074217484b809a212aa14c73b0ec9509e0f28a1f20ae4daaa12c3e10865506e3d4941aa84701fc01954218a8e19541b1541f838642c29d5c4e127554ff639090b5088a4c8a983c58307264ff40069306a83b0e2413c541b8f3e1c82a0cc35d04f1505e0829330a82b0dfc197518589ca4612a09c54327a9504616680f72661503e2c193fc921b24342d850698b9a157c2e5408f9aae090403080d9006e023c0a983fd20d150361669330a81720e44498290a33346640475343859a4d0aa04c0230c8211ca91dc03b2475501e26d93f0a80b01e4239540385822de294fc6110cad2dfe8b7906522cd127e18c8b7e893b019c242929f20f9003e24e800f093e4ff41c9940190fe4ffe44a8290a7fb0e4c0dc8192a7f7132c0e593bca7f30df419753f7836e063a84cd09901854fd631b86310e414bb618283f911694866277807f0ca211ca75fc03d11e223bc47988d111b6214c976844c873b02ec2ce839d1d7d119626e8464916301b482d88db2432036a251c68f0726128c458887d112a064c006934ea313012c2639188a60f416485081910516078c98353f3807a122422553678086112a232c8db20b601b423280d90a664d9a9f8c06708cd24462d891b712214fbe08a8502a7db1104247875ca7d701fc9f4c4410eb94f9e2c692fd89924bf24aec36b12b94f960ab813a8a2716943978512a7c70db43a65245810249129f0c4c708ad4c5e0e59316a7bf4f6c9eec35d05014f6e051838903054f664a48858a7af) (q (ReplayFast.packedGroup 6 0x1b45958b27009a2552657c309060e233c41a806d195d0a1e021843906120c1c6658286963f10e458f8b0d1997018463f4b1f963e32be2498ce29657124c6574b2789263302591c309060a46e258fc43900da2c36184830700864c249a449f793ee1b1a56fc61115bd2c1624990d495f3010c184830322ce142c57c4afb808648c48b34a85912a2a1257cc1bd21da21724d2c43913492b9602d92529593071c5824aab8922432a54fc89501ad2a2e0368286950f16449504a85860a0c1c9604a8189a2120c9f84a698b1a4a3a527c593039a1732524c58126c5290e315847d246d28b60279066940b4a1c05849e580f245424dac4e50981267e23d9092931b221c449495b8c562dc24acc1330065255e26985fb09e523ee1bb88fa92a7081c31592fe928f110c6a24937807a499406045ef8916099c2f790469257006400e926e920b03dc9a148c98012086a45cc07f27d922b624192f2913310ec2c084d9115d223636583e708261a7c439c5e50fc9211630e8454900b016c8e047f98b5e134c84b93c28fe713148e547f180a2124422b47cf89864a6a3a7c4cb262d1bd696b844c8da3097c030803b0d9f1b0404846c989c20362360c84f20b6214444890608bdf4b5446c458b8b024a0a29bc48122b5108e242915a883701cc07c934287ff042ca1343fb87ae47d21f3c6cf09661b221e8c3930d2646fa1cbc10f03450dde220808322d50d9605d8a8686773c2c0f28f6686471db43ca42e18e5a1db4354879285bb1cd450d42d9817602dc134d10d224108fe2ea93e483ff049c2d393c682831d2c0a0928082a304f4a16406983fe0eac0a88b2700d21fac1348aab10462c8c11f895912761a0c516943128aa29a211fc0bb02a22c9c0ff83ab218e08fc545426982a22c9c0ff83ab0176431c54583ad14d20ebc4f29329136a0dc4a188a2d04d22cac1fd80690fd60b9c21188c312a64cf44c642698176054459381ff0756431c54580690fd6206440a8aab16460fc41d6833b06e629a44a09431119628b4173842283ff054459380690fd607fc555826905ba2cac1d4881515162c8c1708373118e24ec3a6872b05b10b760a88b2705ba513454542dd864629243b780690fd607fc55583f704d20b8446189530f961ae438c933702a22c9c05c83ed13ca1aec0c38b1f140a094c20782dc86471dbc03487eb03fe2aac1fb826905c2230c4a986bf0f9509a61e881ff15560b7c19182688677054459380690fd6205459183730e9a1cac3418a69286228b2191c8c312a6231c49d80bb02a22c9c8638a8b07e201a43f594670f52182458683231656205459183730e9a1cac394868314d22b94516837d0a460cca191c0690fd651042e885d7219e28120ffc151164e01a44128819161a2cac1918a4303fe28142eb8f66864701a405b80b908520e5a170c3f102a22c9c03487eb083e0d9c16cc3e914d109a605d8151164e431c54580690fd60fc420e82e106e60dc45918323136908fe0a88b2700d21fac412881914862c345958a0507f650e20a8c0690fd6054411f8aab103a207c5918b0d0e4a0b64134894d127623043a693e306ca0de41bb86690d0229a44da8a2d163e2b2412580a90ace156c8598ae515f610a457c85a5278d0b663c2815100d208fc555881f07522a2c1d583b5076e29a4a2189e484d30544034823f155620745918725103e2c341d48a8b0eda1fac05d80b70f2a16842d4884513c908fe0a883a915161db4182878500d21fac25f84ad07620fc419d8b0d07fe29241f389b506e2107c40288c71186231459187e110e6239c3b18269209e1adc5728a810a9e0a5457d875102aa42ec16c8173145a08fc043827e87cf0cec0a883a915160fc41d883e7161a1e1425e84ad002e007c25a85690aba15c422e8ae50b8a11c456485a509e23fec23e900e87ff0cec586815100d20ffc1d48a8b07e20ec43b687eb003e12d420d89b506e2107c46388c510e6239c8278ae50a9e159457d8471159205542788173090a3df220dcb0d0f0a12f425684b50ad2157487c8ae50b8a2bec50285ef0b4a17547c943ff82a20ea454583f107620f9e4028b22867705441d48a8b07e20ec403487eb10360cec1708b23118e1c9449d874c84d32c340a883a915160fc41d8876d00d21fac20f88c511ce413c572856504d10c8e586857104d32b242788f6282a30544555826914920c8c1d583b107cd0c8e0a8878500d220bc1348a491656054455583f70ed201a43f580b90c0e0cec8678a0505c2230c4a987cb0e9e1ae42ed82d715f60b7c2a5855515ca1fe459142e180d20cec3f580b70172106a134cb2b02a22aac1fb80690fd602dc05c826907fe0b8419d83230837107416f839686770dcc1b88b230ade26d2170c06902a21e144168b0d15562cac3b487eb05c20cec1b889b50ad215745728afb209e4e14868894685c30b840a88aab26562caa170c06902a21e144168b0d16562aac1fb88c305c2254c572874f0a9e174c57d43ff87560eeca188a6885c32cac0a88aab07ee1da403487eb118623144a988e70e9e413c2eb83ab076228145428a8a84d328b420d89e502a22aac170836f16560fdc3c280690fd609a41d583fe8837054455582e106de2cac1fb80690fd60ef41ffc41d0647230c4a98a9e84d312f425680bb016e07740eb8609220d054613481511491) (ReplayFast.packedGroup 6 0x4e9290bc1f724170b444f948fb8172071c564810f029a07ac0f788fa99b313a466c51f98d1e47e287cc4ed03e243e40d55151890e45428fcc89511124b941719194a3eb11f469651f18d1e4b94445c88b0d5504b6006812ca3cb008426581cb2156038406851d1839a18249ca51cb8c06132c2c681d50b8d470626591bf839646e62c985cca36317d4355517f821e070c0a3517b821e07149b8516b8b26069a88fc609223d45860fe81970065456e205819f03f9370623e848b1b81454623e8e46a243070c1cb4cc18996330288fc5cb0b921484895510d8b2649ca883c1bb1da1438605c8073009e2ae2834c4b1094a41a23e6c7cd21c206f478950e18f9a3aea827c62b1e8140ce039904e9ecb02f4886911e9da707047c44cc983c233240ee4ebf80f64b426a9cdc90bfe370a687c441092e260a67bc07d228d33c616480f099b31d5c3ac807f08ed334666881c1037a3b2a668cf6503763b4a663cf6b03823e5a65fc1b50376354a4d0c0c51342112a65dc0a1016532d626a84d32065328626884d31b8531fe6c786df1b212cae76791d71efd2a7e26a84d11f0907d603d81f50a8a04340bb816a94db17ec3008f9e923b18ac460c2070de922f605080f926620b24162894309d2110403980b9009a29b48888ab902f64a2457c889b8eae11da050c0f926620b244a184e9083601cc13b889b014211cc238871302ce412a44dc27701f24cc416482c5128613a4220841b00e602e455c891d15f211dc3ab8641153d20d67a18f970dff081c92e46fb8992485a1e0c4c90d6e12ec2e2434180ce3afa19fc4ed059a1a5c6ae433d8b1222ba184c5810d264a0a183c4ed00e603e4969429386220c340d440d582c2056c9b8407181aa01c46504193920e06a2038c0710de233a208fc5ff09e501c602180c110b623c421c83070612216441a8861117e225408f8293099203541a0833f067a0c1418182910516331c24d82c3113633a40c98071078214142fc878519b20f1445e81ad0b8e164c65a43c19182010c060885b11e210e4183830910b220d42d086ff06820cfc37d80bd0326141403885f90b8a17242c981d70232143a038c4f3277211ec0384193890e4dea08fc29305460c2418280430182216482c8cbf09421a2c59581930782047c65d4b2b8086030414987b9197e126c0d68b2b19d10f0602180c110ba234c3dc84c9149e1414227861d0d6d0a4e1498c7f19e2438402183070182218445f8895060a0c0c1458cd905ca0f0263fc29305461bc408f8d0e8527334488380430182218467890e110b623c442e88d3117e2254182830319b20f14674829318fd32a627681f101da0bbc0794c7f98fe12249f985a509e6126c6544293852613b4243895719ed441e14e8cd0a1f3008407650ed84ea02aa870c1c119b142ee08781c500b20cac0a650678b3a47e265fc305060e010c65f80c0a0cb11e49f44cc9821e06aa659c74921b131de38287150c852be63ac816706c52a7e03980b9128a02849c34a6d82ea44424aac44d060329b44ab429395f225541828307008601cc07c8301214e1a4c15a8a9f05250c0607c807301da106c1808c7719664d4c664504f81f2429a37ac0490de940e602293929f630dbc85d4f3780824742793c4e126493c7e02491b083ff1cdc0ff4ef9836e4fda75cc4cb268d1be603c86f89d3300dc97a4a3386f228ca738c36b264d38f6249932c9c5b45fc5424dff8092482a361c4e50d85004627692a2801f00440074d45808e4ea2192c04d064934661bd93329a2b103c99f4d0d80924792307c43923e110f621e860e9a17011c8b045cf89ba173a682c4e72715338e2739038999703d48bd4cbd8b2a4902657c4ef21c126ee26589ba9957016c94c4b1f89da07dc20880f287bf0f7ca304a8b80ae4f82542c4c727a10fae3a283ea81ab035454582a3150a047c6854a8b853a0352143c6930521035e82b819481ab2a1406b8caf15160a1c26480d5008632f405d8593246632aa143ca851a31035e0218299050e2a2c06b80d51112225458f8d05198f1a4c6544b1f89921a5c58f8cbb1a1a02ec660c59322950a1e143811f1a2932fe8328290995f0a1c6784cab818234144308693112a32a618283070521311654f916e95170c1c021843906122a2a586c1c724850356654843906120c141838b0d2692218442c889520b206340c980d5188932a60da8cd8988b12841494b2b890e4d6a593c87d10be4d22542c043150a035a53cc895269d047e0218307060629e4021811e9243248435545dd8b021772143cce9050e1b6c6824b23907221a258fc043060e0c0c53c475d8e9218f2143c043050e2be44aa8ce9163e2c8c5938cc11952110403c875d02fa331c243895711e2216c4689349089611340d681c10a0a18ac0a48cbf065632ea593caf9195633a45918b1f050e2c9c2438b2b2692216c478895719c64fa467b4b2b821e01341808305035a070466c8ce3064a05f486a844109ce11c43ae814708e6151c67b854b209617ec1cd8c44964f01e46714b2389ae010c21c8309060e01b423d8835161a233c477844b0b4e13ca58fcce909ae010c21c8309060e332c41a8b0d119e23bc63f93f30b4e4ee24f7c17d249125560db934b13de2c8a143cb1f050e06dc0de81ad08f2010c21c8309060e33a465793670a0a169c9d688f1106e))))) (q (q (q (ReplayFast.packedGroup 6 0x191e3239483835e06ec785521390ba484c35b5443a1de3e3494ec6db1f4135be3ab8d6ea2f71bfc76c50a19f1e3d0484fd44325050af615e90f501f20bac02180c116d621744698679089930b66818cff250d0af607c841b057a09bc13b825900e6212c075927721ea23a6310883d11d2247476348e9808606bc460c535018920f648e8ccf199a2ba478346219e82413c46043178f7245ea15ec07301f2212c20d82bd1da21b6c76c42bd857a03e403980af003202cc85384ed0962129493b90f50086106c30783170a6a03140d781bb0db63dac7cb8f190f72293c2b1917a8a6b2174469844d0c560f5e36d8f48862f183c02184391f1e3d047c48f8b209e1a4c103928321124f4446b83191e2222547b181cd253a0a1a15ec0f9266249dc87a90ef08360af412c8f471f423e0c18b80091bfd0c5e37a8f46857b49dc03980f9109643d4877841b016602bc0b681810032006c85384ed0962129426780eb26623b5c22384371a063d1c15e862b18590af63078043087233fc7c18f471f42340467e8f9b1f2a1a4c10382bf057a4f4478b8ae904ae192418b81ad27ae06a41c8829121420f5c84f4317808610e4062885910ba236c2c388af10da234c23184670b0a11342258535000e1ccc310812911d20c5c41e50f5a9060b24162847d090e11e403980f9083643d47be548388fa121c07c93311ef943d666c84e9197611cc6b7c713250d356e38690f4997f32fc6b781af1ab54d1e433886911a2214c99dd171089906360c68191001a12841484b2ba91a4ceca4290ef008602f4060885910ba236c469844d29264d1c33085cf28f60784a45849316554d1e99d90ef0086030442e88d3089a216446d949121de521499d948d0086030442e88d3089a524ca41827327ae02f403c8493291649247c68493009e010c060885d11a6113430e885b11e24eb433c86610bf2308460f86f909ce4d1c320823ca927010c060885d11a6113442c88db21de520c1398b0529233e0ca47c6610b9d4f0e9e18f16a91b4cec02190ef01822174469844d0182217442994871b19522e5a582f9291319e45da5485852a5212a43c06122e14bae97581a8a90b43bca41c0430182217446992831e8d4f5e9eb8ed68a2b145428154818b1a28aa135c27104d60d8aa3fcb430cce2d3aa3ed0ef1ed151ee7b481c11f294cee8778e8297930c645e4477589a24cea128c77504a20d8a044c217000e0224094547987762f2224cc499093643f2a3bc4c9221a2b24205829d0746241c34d86b6a8eb12ec2e64eb589aa3ad2a13c693284d4e6e57e8043273551ce7ca81b71e2d0f4e1e9814ca8e305f40a245c18b823622582c07916094cb6324932ca8df0d8c16382ff28cf101c3665107a20e3d8a163c2c728cd4c061889300a8db07148ab54278086509aa34c0f925b1519e1658362a8cb418c35e85cea8c33344062538f99a24e3a777c0592536008c03d8eeea8bb42547a454538c1e3d0a91ecac9221a48f48dc537186164dc2866c07f04d61954866544d8c0e467a909c8d324252cde0878b36a893056c0c151f5890e47d2a23c48b08fa37229dcc59f09814e4646788d927224ee2a21c88f0dfd128e2c481b50945510631690ac8b17162c467543d89c222baa1cc07908e9464e8c991d6a33301848cc54318eaa0f9a91cc02d0036053288ecafd223a48e2914c61d245150b63a98755106150862738833105e1d8c3ec924508e250842395391837646da501c0431406010c9c8542789c6502e1608935926a03029fed06703554fde483894b105d4fce12c92e4a7c70b2c3ec83e6851f0e4c0da828f239943c6220914b0d9a4c8c2c890f0944f148451349a1808617142e58505035a26828bdc593039a172a21ec32b22f50826104843ca373071c8dc53e1835e02fa9e8c1af067a47329e6c247154d2c060e38b00a78706d47b453b99dfe0cf47615309821a4c229d4c5230b910f3e20083cf120d2cde02c8b36a74b099c24e539595d227ca9c9c62b15214e2e312847d10754e1e222820d00654c06185814aa02b181c980469188fa40522c3c6910b0e22ba9c2c5490ae54dc61bd8362a6cf156c23b46f58c561bd29b1c50525950cf626f833c8a5314a4196814a8bbb14cc0f185dca6a70c9c0a4534b85721a4c1039176a5ab4b544ab50c5903243129a3c4b1094a05041f585c4a67f050419987450b914cf63d88832a66f160c2515335a8be0522999c26525c942b622690ad0d5541c620c8f908a131a3426d88ae8a0f14242839070a5ff146497f48fb80b223ea996c2b507cd4cae3cf87a927f94c1e0dc9306a6531bc46bf45b58b6a2352993c5c5264b153c41453178caa11da984c10f03f94bfe0888cbca5db4bb448452f590a223448d946c388821b0a979c53d233d4b5e2fd8d8aa5ab23c44689282a5a71f6c3c152d1899607442e646c38d864c8a938c1c324e14b069598f530dce4b028b0c35d06ae082c8b05253a3f2235a84ad095248505ee0bd9252a5833e34959c6e525110d661ac92b2a5472244146529b86160c3c11e529980924a3e31592e4a2671f5c89952898de23d621e8c58902160f42941c04923b549ce0268175021a051a937c6e51c39499613a826d06c549760e281a8a4a70c9c9b8515b82c2456a921c68f2329080e1019454a483160c0dc84a2905b17ac41652318656) (ReplayFast.packedGroup 6 0x1cc07c831b106b12544254621808203122c3c5870c421a4607c829b22ea01cc24a913d21ba076c13b826f05d62ba407546218b0e0a7c05086d31eed161e36d8e1700e603e418d858701d6078c85384ed00a23b447c58495268a07bc8878f108b0f03e403982c505920afe0288495057d0c6e36d80a11ee10c2633c8216860f19dc34292e4857f4a1c0564287840e0a1a141c58903620e4c1038693280243aa131c319043d064e0c98df5008a38920c9c041007e3b72074c1bb0632511406240a1814249f420d90f501d23d2487a8835032503a636980e8832751a405040e983263d1c05088bd0836111ca34828304ee064c21b831b01f24114026843900e602e407482631a6640941839283061240a2131c19308364a72074cd2f157218ac3268b208143028414b82bf01d2098a050c0a1057e106c7e3841b01420afc0c986e51f990f46243847d1f710c2618488ce857f028415f83d1052e3d021e8c6e5057e028414b81931e8d028618d804b00e603e420d83d10b0e11e405780a10b17121c348458787a20c6c20d85870c5a162c781820721120c6414d8f628b171b942c3c3d10326106c7d043d183260f4418d804b01f201cc23c80af01421b4c29ac48708fa404a1e8c6d30636012c0c980f908360f4416282c90a6a197436d8213088e10dc809864d0c562e522c2c4ed1d7d14d603980b9088233644478ab9250d0f4618d819300e603e466590a7035a133c276829b07a24fec7c68ed70092113e7cd8f950bf6142c2c0935487a33b5c21c8f9b1ed20f4478b431b883603a470f82bf81d2385c0c980e90dae3872131c41b1c3d064e074829f0326098c93e946904b224747064263917a098a12dc8d3089d064e0c9847900e6106c12d9033058a0b2415f888f1ade11ca15fc29f04c703a48a8425b83260a7c07484e922a1064e14c8192841317ec70d419381d20a7c706829f01d2106c0c99033056a427c70f419381d20a7c6f7841b01d20a7c0c984ed1c3e386c07484390d26082414f8e188413162c8eb419385320a7c0748e0d0a6a03a407c841b041240cc15a82c505920a7c1038621213e327c64e9287016637f40c989be84130a7c074841b099e13a4276820901d2106c54b4209840e10e464a8df71caa32647238e510d263c7c941862b123a193412d806f11ae233c8448263041222542c388af06361bfc2c282bf20dd2a5e14f88e8937f38ec18c8a9691d31b6c70f462184b21bd229ac29f01d21884706841b01d20a7c29a9032911f03e42498cba8d5f1bb47304621853e03a470686af00924a0c31588d711124fcc31046af883603a414f86af0a6b0ad414e862b0a691abe276807301f203ac0fe834d02b60a7414f81d70d5e20d612c891c8d5f02cc83487ad286e0bfa323d415016514d6024844d111e14d2310c07301f20b24075840505fd14d610386ff211237f418c8e3a896706bc792431782b6488215ec7590aed06064df81b503823b12074c2bd22b203a40c082c9058a43d48778c2c857b03a40c082b521ea43bc20d8f47057a3d1c37f8fa083271ee42648a4f0abe0c5a074c18105d60a640c082b521ea010c03980f9083603a427680ed03e2064c2599469106a1f348e744b3a1ea13242c687b90c0626820c9c0e900e603e427680ed03e2060415a90f5008602f420d94690966075c0c984c90b1a49ea074c29d01d10af6447928281d3106c87a8181056a4284a3482c9058a0af403980f9017203a407684930cba0ad425980430a6a12ec2c981fd069a0d541b0817922f2006c0c9844d0c3a47fa29ac4c9008614d406281ad0c8e18842e3801d0ace02aa323c4c90abe15b42e680ab0d5e44a2074c2b52142010c25880e90a6a03140d69461120e069c32348c1896203a40d54835a36e20d4307917a8c43132426086af134112ce0218cd1236e0314430885d112a234c41a91d722f5064e46b88d9112a218c062948322f63b1a0c0c0f900e6429c27684b1095e129407582bd21ea43bc02184390836064c8ac804f04e6438425994690302159c2b68ed70c1e02e46818fa11f363e5434993d10b8e3c5c8b08ae889670a640c9d0f521de106c25982590326188241ec6db1f99188694e8620832703e415e84b3015209bc13b8259032601cc07590a721ea106c310883d053a010c46085230a6a03140d6933520d123060c280431eca2302259d469032703e403980eb21ea106c0c9825904ee09bc474419381f20af420d90f500e6429c276944301d612cc1a68349030207f40558019053a010c0c980c510ba234c2268535209d064e25881ad032651828dbd4531d8d12ce07c82bd083643d403990a728860a742598357236e3b447a0904f1ec64a4e18c942aa36f0a7402191b70a6a0314a3087ad08620bfa8dbc043271d12ce20d80f921ea0af403990a709da510c14e80eb008610e42598ceb19de3e3c7a08f6315d21a4c9c8928289670a7407c8073214e13b407590f5083646dc0f79293096551860d6906919a112ce25984a500860bfc35b84310f5a4e3e66888c0a5270a74021861d271e113417f88d90862218c3049460a36f0a7425984a5017a075c8db82ff252610140ad81fca527010c17f86b7080a10c43d68823104a07f47b28167018a4a4c2bb51b780861874358844d20d223647b291b6a71f12c425280430c3a1ac422689a1271d)) (q (ReplayFast.packedGroup 6 0x130c99150fda14e103c0764b13836e02fa27fc4eb1625058e27f8163022d1b2603086c8912f220444b90fca32f0d546905191880e10043c1518780fe13a4239418f90f2063a37fd0550dfd1b3e12f86cea0f7001483d517b856a355e26b8d56a2f30a64321517791b6173a6aec4eb1ab91b3e03086ce861f0c3c18580590479458605c830f06221104a1151598d2e1324991514784f602aa894c0a1258143e61a9834721f20a6414050f9861e0c2c31c823ca143428442e50f590d24286429906e81130024044509f80c241be246908ca0d321844448207209f0c2407450338f5e0aa2524c5fb1491395605c8e549f9b01fc8324fb1808648dc06081ad26b5227e44f82e89ecb12345b54ab98912097c48e4293861a0c440d1829301c212dc55c4b8385ca25c25c0d05524852dee5bd8b81076a2e0a1aac6f106a92ff62968bfc9c1312842d94dfda46a4d3a683c4871655320605b8c8099e702dc21f8057157133962938a8a99bf11ec5954cdb88521f0a666c20704c701141314c918536076a640c04b1d7d25be160869312691d6e02b87ce86ab334c6798354893f1e3c24f435586aa334c6488ce519be25bc3ad8495098a22dc92b90cb199a32b430e8041040e03a414e8cda92df32042468c91190200dc1aa8ca300c2334c6838ccd04ca25ba683c2990eb533966728ccd192233fe0218cf9818221744698487250533962438c9105322caa1aaccd319ca0d5464880f726861b6c6834355814232041aa8cdf091243bc67f80a11902254c14c8ccc99cb334c0508c8106aa337c2448311002a017c03f8ce5016a341c16684ef19f232448778cff0d2e1b2c3248a8111ba238442d88d110ae45540d68dfd1c1232b267cccf319a50d561aa8cf3853e1d6e3728cfe86ab0284640830b0622324401b8355002a017c03f8ce509061d6c65685271eca4c023adc4831bfa3a621aacc91087e028464080b9061e0c44019805b00ba32b46668dfd22aa21744298355247633921aacc910142320421f80b9061e0c4401984e9091e4fb4239848d19f2134c324848f1902016c6568dfd22aa2184420805d199a0d541a3818314b617e42fd8cf30a3e4e9c2be861d0eb609943444dfd835a06f40d78cf31bfa32da7b2c14d02da06b48f74f25899248ca78fc78f17213b762468a5a9d8b0b3427786970d95296e01f8a5a9d7f0c3c1888441230d2ff60e88bfc9cc3166487c4e5580e622f25e7cbdb076a2f3a71dc04d02fa4c02712c73106451c66398876d118e230c3f0871914360e6408c818503b137f62c982929beb4d9c2394d6f8c3a465c2e24d2f85de27ca676c05d0f9d33a630a865892571d2439048af8a7e1452211cae906c60b24079441ba15e471a05ac423016a03dc14f829b208a136c21d841b052e45d434881ad115e1b5c49548af9ed23e547a388af1e2d24ae7c4892b1ec5106e36d8423052e106a495d3371e21108e211892a999718e440248bb94ca4dec2d39236884722ec66586db084623744428037016a1b4c7c684c5100a187431c93331e81332e36d8e1691771b6c70b8f7108fe43bc7c682990837106c7a048af8d2622ba36fc10f03b91b563bb87be889f11e492b4287898a10fc0e987b9124a14b48a986ad09621732084c639019f131440240b5814202d436a80cf053e3632067c6d5016a033c14f8ed6819f02d40848ccb0daa22ec01d848300ce03dc26d843b053e0a6c7b48693040e0a1c78b80cf1f36113c7bb917503963e542c088b322ee237435e8a80889f3da436f8f95037e113a067c29b01ee02e427688fd019e49aa36fc4cb03964adc2c98019034a06a420589070dbe172c3048fa291770a7c7a346d58dae0422284c62b25250f1e21588328213332c05a80f709b610ec0508ed11b0e33a46768f4100ce00e420d8693040e45d402b81ad053e0a6c7c68f6306320a1c7888011256e3e2c7c485810f1e14248bb8843110622ec08486d5042e3ec41e34287840e0a1a665c297016b1b6c05a8e168a2b045428a4cbb86fe4cfa05ac6db014202d46c34c9fa376115a4dfc1f101e502d636d89bf08be028405a8dc121de0a647c640b58db626fc05a8f71228a1b4c7c640b58db63b4436d80371f12108c0de80b511b9096e12d885c993b16640f892f69933045465e4c958dae36321e0c7ad078130b630487ad09920f0498886b6972b10a499e49bf937e1b6c7a04a878a3e18243d692fd0782163c543442380ce108a5c2c0f305e603b24dfc49d12571b6c495428782160e4c41c8893050d22be2c1839311da225c143441b915e106c495c0a11b0d22be050849d1b75161e087925c893b00ec132849c8837019c6ff431b899602e495b8593039624aa0bcc0c110ba214c91d40f98e8a0cda050c0a124ee125445780a124ee125418d40a1883605e4684817919b2339c2c380a101f205e43ab864d090212545c2458799de05e2050c179014233820bcc0a100e6106c05c858702f222f4695417980e603e44df883502f11a460e1917482f305e44df858708361a4470f4a0b8b1247a450541798b0e106c7a4858708363b6420d8587137e0104028807301f2125489e80af015a3e5c12c827702f2459c8a38861094a22248c84a978c3a4b924dfc587115f106c0508f788b0f161c05c8073115e22f621f8051157122be0508cde911f06d431045878b0e) (q (ReplayFast.packedGroup 6 0xdfca0a8cb328660f7c09e8bad095a12f403485cd185205041ef8bad095a505409e84bd0b9a0bf416c896098530b6460fc9eb0cfa271a5d6cbad183d309e61386650cfe19ec6154c27984e19bc3398c28984f309c3438c7098c33184335868118e13186631866918c1307e17b941506fe436438394331966256432d8441184211b494b8248975b0dfca0a813d026604fc1ef943319662eb4122878712b1307697581a28f0f093c3c34bad8972129c35b82fb17592ffe51a867916492eb685882b0833f0dfc200819f28c643624acd48d207e524463847c58b5616a4571478784aa0922176c0372239067e200878706fe0c2c1c2842d17fe2eb4483894b07461c346ad826b033e009412a89590c0e20a42b8823905da1f14336868518c11f161768c1d0cd6309a176c6610cf219dc60f419f85da1e1c1bf84010746356c2168bff175a42fc0cf8705066604fc1bb830b0e1a09ac3bf871512961f141248257095e1b3432b4cdd8c0e20a2176c37f08020bb42164bffa8c62a6a5fbc78f1c712fc66498cf5038233725d6d49908022eb48ab90be975b12c425b93e8974f10041d14ba5974a2e9c5f885db17fd2e9e2eb85d517ed2e965d38ba50ba62eb2075c07d058a03aaa4cc37f08020ccca31c7050745456e03e80ea92b310043e2820122b610b403e80a1006601640c147c584161f12124c13f12b10916124824485b7091c07282daa8330e249ed80a32831023e42e885310b2416c0474b3b837a3a6246ad36b1a191a9e103946325c916b62c085fb0a16475c46788d51132425c35385ac8f131e2459d52d180760994a3246058b1a10fc26580b703a2454c296927d0b8e4b44302877322754fa62549482a7ab0994245891ca79f13749d7814f0a6612ec8cf507d8cda41f2913c03d244e2bf29b5c4d7119e234c82d88db11e64b249d785d509e5479e5a891e7169a1c9c3a64245848a00ca8f3cb5123ce1a0c5a151e796a2479ca2a8b44a3cf0df43a482330d0219a45a58b4f049627ec308827f0922190a845c4e527da123c8f3808319d246127d5c527279d28ae05c84ef2115211e3d685c88103180c2c6854327d228ac9ea8081108d088679c8f59054a383a10cc221000a08626ced36b1f56099c6ce536b84c209946d55333a6d6415414550c18e0a430238dc71b0e2a167a597c03b26650a4634782070d562cbc14854979ed20e4c78b5441888e522a9dcc0492881186601882110e361c5430c93b8a92b17940fe5493a1720bfaa48c66d1851523634186690cea309aa45d4851e8e18ac7bb433b867639daa42c6250c4e3cf2a41d0bf0746043c2ce926c84f30d5c1a48278a8d30eb4145546583ca4e7a2f7c061007a17ba367c03b0d9d518696488f70ee9514e34b84eb241d511636686c704a6196a98cc8d12631486e3c78be88d5b12c43565057a436415c9d554438b3228aaa1bc1bd14b53b760de85fb09a63b728dbd0b5236d50ae25d88b0a6fb4d6c05f45218a4229a2493c06d124d4bd605980af00ee4a1a168c2d1208123368b488cd05151e6e97a937487331db43c9937d07311e5e3cb86f70f351b16362909c884b10141004421845a50ca19cc4250672108256fc079092201448d280af0aa22b7ca1c5423887e18bc37d540181ea4ef29f9c051092201e405843d389860f4a149c0bb052543e602e90f89c4b0ed4712531386e24c4a9f0c03f27c14aee8b092ba8a5301642944dc1890e3702660c0bb198138b60e18e2ca41b10ec90652db8c624b6a955c10f2555380e39b8e028a2b163c28a48af8b3622ba8f2c01523c934560ad8d1499d70d54675491f898a247a936c0bb24d91ab621f86aca55b1394956477d89761df29e8c26512394cee42988d326751de63bc84c0a103122c30746cf926642043675391891a255a29ec53d26554e3e2cc81f109fd3a662418e98a6cf01841609396a6bb124c425414f80da1f5c27586cd0d8e0ad4324814ea2e71f5c8cf84eb22e54d6e42c885d11b6234c2e7866108994d162438f62a6830a94894533f899a46b2048c03b04be0242665c4cd19954b6e10691e98ca247a2367c6cf04be11e496d92e4a67b03dc96052dd80764b749ba5315a68603bc98a463f8e3618fa836c9f705a5382686580510c3a115c35585051c11024e049906d26654cde33685ce868311fc1a051e380a2478a84dc1bd2136459a99ac019004202ba63ac80f18e94c9e3fa87fd0fde315216dc40f05b531d64048c7484b7010c12d80c49c5718943158e2a913f0adc44f8930a62307948ce905725914bde2c981c70b8d4a4607a93fa87a7014408781c70a5a4a441e98a4ea547072c07b9174a1af1eb486b52938a7e167a93eca850d62173293dd2a1125149de02890cb08ae1d1c309863ea4eb18448dd51e7887e005400f91e6a06740cc35b526b89d61b2a92eccc9268126d62cc80bb088226d228dc51b2671490e05d927491bb219c46e946491fb072447e41cf839e42c291ac89711d94886302858d233e1f5c29e932b264d47fe9f680150f9d47be0f885f2a3172aac8c587f0a2c72f0c0648b768c2f093c30b865a9c73030c430885f0bea425c8b186aa87a7074c08783d32219380e1b58125064105760ad815d01d937ce71c8df30366380a8f4c6990c35469e2b2935c82c305840cb8137234d473e95188669edb1ba47b651b7887e) (ReplayFast.packedGroup 6 0x4b1c140865d020a027633c8b42813704fc0cf81330132516c042809d06fe09ec859809f013602a411982250196050433d89ed13d600ca0a0c9e700d200ca065c9d913b600ca04ec19f0132516c09f808522fa032c55193cb277d02660cf8133010a050405b8099099605441f58a9b027a30a421987090e7e50543048a6924be12dc04e822918e1027603c809d2709054604c8085028210cc0a88823138d054604c813f010a10cc1ef81410c121724511815087bf026405b808502820dfc2fc8cbb0b922294822945f04520a946244397977a19d45e042798cf230020a8cbfb0d062eea04cc0990e8a0fac1bf945f054a1f044118d63027e021413c8397033e04cc09f8ded06b6356c0a881410616301432d8c1f0cb10e5e1bf80a3050109e61bf83eb258e2d4433a8b4c813302641bf8141033e37b413c813f080a054404284bf21660e5ca1985710ade15742f88ba507be4b1c32ecbbd0d0a2f8a1efc2a51bf219dc1ef43978232050432e861d01962a8c2b6855b072e2e9433e8bef1756301c5fa87330e0d19f6393867d176e2e8c5e187071771197608c837f028237cc350832d054a1f7c32e89a90ce3032c551465d8ce219723efc37f028215b42ad8ba5258e30045d48bed18060e5c5f987250e0f169448146a182820dfc65980cb17da300c5de8aa31b3a15b441244bf82fa0262065c0cb0cfe4852065cc010d0e2ef204cc37f033e09e409994150666060c383873f0e92026425386a100aa08b406580af00f212fa350c055016e0274114803281330dfc0c183330e921cfc383941500aa02dc11680d10452029404c8c71088212fa13cc13d03b5067e09f8ded080a0544042819f028209e425584bb034e06ac1f58a9b027a30a421987050e0e1cfc3a4941524be309c116903b054a4cd4350856d0ab61f7c5ae8f6717362fe46fc427982a2021413c83eb153610cc39f8b9310512fe63c78f9a97372e645cd867d22c52eb62fd8f52972709e409e941515361d2439f8fe8897f196c25f4aa395462f8a5afd47f169920962d2839797f62fe433e8bba84f3356c0cf8ded080a069c25881a300420dfc1cb83330e921cfc38389b102a202143668433105215b42ab8824827f37b42028d5b02a202140cf837f035a04fc219882704f20e5c0d181a70666155c01084b109761c1c3a4856d0d9a2096238865f175a318213cc141027e02142198825035a2e4c25584b906fe2d7c05b8ded258e40c4a0a90b118e610cc413856d013209e46104b9386fe0504042813f086620945af8b93258e40fc3048f6ca07f133435b4b93810a2e4c818c37f258e021409f8433104e3fa6116856d18412e4e35182aa96bf06b41348b93055e4b1c8f0413f835a37b42028085033e05042198b5f072e04fc13485c90f5a0aba7b6cf951ed206e478b4df3a58e2a1209fc13f02a202146f94e39899a4b026fccfe920461bac8184df388664b04152943310512e3e7af8b8f1ee504fe05b81ad16be02140a0837f28be0a9409f9045114a08a4624c24901324cf4081413f86fe517c116837f28be0a946b180b7027d2e3e0dc8f0c827f0214219882306fe517c5af837f258e3084114813f12b2196c2368c4896bf0214219815113622d7a5b1cf631e9a1bac7b44b5f86fe0ccc39f882896bb2d7c5c78b630ba62d725c7c5d50bae2e3a6f6c37f010a10b26adc08506fe100c2164cf585a6496c16a4c7386fe505486c82490e0e0842638c37f049200cca0a804f030512d620281fc82670dfc09984b498d3020c273931698530dfc61448a5894e12dc2e344b3a78638720c0c8a518d206040de84b298d322946f94c1d816a36125f2c4e30d1a502a5c9c4ab28e92e368938f628bb7176c9f24b5f97262e342ed8b5e97bf3da47b68f62977f50e423884e70c81271e41385c88f0f1d4c3aa882887bf2f7c5f485a517c102160cf814106fe0c2c1ef80850ea61cfc12185710ade0ccc54d8427215e208c2e4813304d60bec14b89c70f0e09a40d48c1d096233da3c3cbbf176a276c336878717c92efe342866b13921e1c5df49c785b2276434289c698c710fc31e408585f60212602cc050d0619a45df4c05978219b460246718ce219bc3438bbe8ce32ed43388be482a31d542039370810b0f7c17b8151047246a40424c4982664e1c1248c2b8882196a042cc2b010919765f38bc10ce63012042c2f702a20f7c1bf830b045208e414c8069164a300461089590eae31243c38249013a11b432d865d010a1a74277946e989305440cf8c49136231cc1db92f11ed130ae0a88a9b0e922e5a614c13d0305054617b8150983f139c36684bb241242d25d6c6610cee19d463441518c3a0f7c0a0837f061605445d682fb183e10fc9d084a50956123c614875718561e1ca37865c9857116c0c14c298c3a2562613c13d03c1307e5d681510c3a0f7c114895917fe307c124809d08da125a5ffc61d0cea2ffa60fc37f175a060c1ef8299052e028423c8c1f16563ddc3728f70983f38743128e12975b187461048a5975a22946f681b91bf122960d888a4975b06ec0c04aa3976a19f45f344bf984e2a8a25ac3330e12045a0a8c61d07be050425684bd02a2307c17d829912b212d44d885cd05b112d63ab8151097e12f425684b507be05041bf830b065a0b642e385cd104a0e143de83570e2a51bc32c43df8282)))) (q (q (ReplayFast.packedGroup 6 0x3240554c91981e324473a8c7198e20a6c6ef4c91887e39e46078e830f6a30a4739909311ae012461391f898531ed421f8e79181e3a0c61482a121de377a614ccb7003a00c41618c29151a10b2614c37b070608f2546cc27058612dc0178401080a2a340d59456984f3244607c43f1cf2110473d847d181e1874161843f1cf212e42538ca519461adc1f18c4908660a6465c4c0f887e39e4613889d9076377a161ce7d19761ed421f8e79185239cc0248c0f089a235c44486f119ee3a0c972868f212a0dbc9dc86d714f20fcc12082c3113a514267bc6f11cea33dc14f8dde99ef30a473982070de239d465d87b5087e39e4024844d11b2218c60780c521120ee414e8e76997710fc73c8c29197318ac7394c29981e10fc73c84411cf630a465c8ddf08fa10fc73c8043245132e665b8e7504620a8473b82e7197132de14c829718e2377a614cc0f196e377c1528c0f196e377c14b8c291ce932e625b802f12da03244e483bd075e28e450c92bd218d32de65b82a31cee0a6473a8cb908323a1a65cc4b9094e32946518c490d6d31c621f8e790f6a2caa607cc71181e3a0c21f8e790c4a2ab421b8cb90542377a65ccc0f196f10fc73c8e83088239ec23e8b2b26dd31c66078e831cee301c6388e7499233a0c21f86251cf131c66078c298dce3a0a603c43f1cf21ed46034c0f887e39e46148e750f6a0a7414c8e771ce6303c3158ab70d622ab2614cc71184e30a2639c47d245931c621f8e79088239ec15192b11ce531862b780b09853377c16f8ca519460aa46148c490dde3a1a624c79d0f4e251a614ce77087e39e425c84a7156e1adc30e82310472287452c8685077e48da613c43f1cf2110473d82a51ce60a7c9588e74983f15ac54e4c0f853e0a646ef8e732506081c31588d92112218c1df86208f6b10fc73c844108fa39ea3d2c7a50f6a251a603d0ef1bbe0a5c53c8e72938f122401e92e086671d1419947f9891a498a3b5c4cd283e0a7c081470180861ee491486b68c1b1cb43b5860d0e01062602281888d1b17ec2c087f888cb13ac467942b08c90a3634684d7058224d40028001138e0a32602c20725bd300e13582fe908b14144224c01a12221a401b806109164cea5fcc1c70b262b2495582008dff0b0437f939697eb0f8421840d783ca4eac2c480d697e74db49d5418fa75607942c4810b031e219a232c47b119e234c23288f30bf21dd25f7ccd919cd2fb64a4890a8b8317047884be7a1fa07f25f1c0830caa11ca2e0c5c10de23c225f0ca2b0b22163c95091428b7313bc2dc48938c3a4782425c0fb17a517065f18f071e22212c70086e51e2e170475d804525de21844448207053a3c2c18c904e90973c4414f88928b8317046b48f1110963c3424a8be69097212c7878bed0b8235a40508e6b1e222f8c7839283119e236c2e7864920b62f846ff8f190dca4dac8318f171e2a0ad434b926a90972fb45f18f070b8235a478880790926212c07d8e0100821b9478b925724563c325f6cf1108f2121c7868be7a4ae224a5f1c2991e2e1b947884a2d80f2124c51645b98b7e16e42e180968b833c4444985c1053e38025e0c48927a12ef62a281f88b833c442e088938dca3c5a2e0cbe31e1e3c4401b80c10db63c64273885d10a6216482d88611112110405e8cb9196e1a5c5de865117823c3426282991e0e41bc132800900c2086c735861d01720b3451586b723ee27cc36687851e2617042f488931e292f06788848d006e030442e88d317812f8e4568f1082f301040bc4be180da019c73580a11ad12f4e64891748c2b185432d4bc1a5060a6478345c197823c347008f130142170401b80c110b623c45e98f0f11724e4478a4bd39c02028445685c09783380413486f11e12121c877829d28e52ef689f86cb22f639aa5ddd07b01812ee61328f468e532d0c1738b488bb70efc093879482b31ca42ed81590e992ede1c38900975b1cc41dd831c94c7380c531895c8dfb165c2f646f78dee1bf42874bab8b7e182a0b9c15502e52e9639f9434974703940fd4b9b833227f219ac73f07020cd20b4c169271904f609e83dd0e7e4a02503c2f7284905c60aa817087b3055427a81250a76281c0b843a587b20e923cac72f143622a442488eb12a2143c37e8794972745e435b4b818956034253cc2070c5a1a3c84993b92112235c1da8a7896bb0b0402089349547325c6408d2c912716042fd8910908747cc846418b8aca157c41941898216081c421818b1072219c44980d903124d3a54dd3d9018129d69938c7518b127ae8b79055212124f649e8afc8a6f01b429b49db861a0c2c60783b51825271e82a939693530d5464b466f8cde2c92493c43b09ba249a481c2b5272d229615b8b81126520962f5841302ce1f9438b8548811f018426b80c1011e481a0c5c891040e460441b818b269d1f7e3008f70810b0f6c04247cd8bfa3e2a03bc077015d1c9e3938bc10d0a2f9a393c6830d022ed2383cf57175a3d52350c443087e129c2e585308cfb2fec5dd868717c112fe3c18946897b100c17a843487bf101c40e8434833f1f340cf8e18844b37045e9419f94ea37ba0a8c1052252040209fc4bd096e00ca099c35f19ed027e69d82651c450266262845c810b0dfc042809906ae10b204dc3b706450266042837f027e067c04c945b01361cfc199857102fa) (ReplayFast.packedGroup 6 0x17c60dd86208bb7130c28f93ba8b9302ec2c98f248b6b1f443c1411f89a6047a29dc5ff1f2514e63768f5c8a2707840b787268a2332444fd86c68a1f142c2da8d0a8a0713ac363440b921e342a1fec015003214fc28184b108e10f765138cbc879b3f6415b8ea086eb1d4c2b9434589d2125a1a1c7b5098a116218ec643053218f2165c3570fb2196215fc0690cee19d4568427785963572137c4e10b02460a03ac0fb063a09dc1378075057d0c76028849525e90c0e01c850b09164d52170c43911d90b763b88739102a1ef212ec5c32355055e40381568483100c17a8c7c84070de4090872b040508fe76681bb1c2505be668816f1bde06fc70c41ff8eee1f0a0b8c73b0c7905be6688e1082bf166427691ee82a704841dc8a1b115227e486f88c5068605ba09dca470671026e27a817110ea1442042c13b176e057c61e808502a6026c5c5882318d61fac1c382fb05ba10b461283570802311c13d8731042608c418e8c6710922544170415f82a6026c5c5943305f608b416e8c24810b026c0428ba106d60dd461e84211849026e04d83db1879026e0428ba106d6026a0a9c3ab070e0d144118c6b02a630f41da8c470802356c2164153875650cc11c822d18ce19e4612413d87ba200a042c56f18be054c61e813d010a2fac0ad815f181a17c462e85d50ad205dc62d89b10b4e17247c941538ade317c12e8303184a0da40a98823013631ac39887eb06d215742b48c5d18b613d42d2850f0f2a176c47c83b517d64344623823f1735054e0a98303184a0da412e856f18be0e1c2b484310aba316c1d58c5d0e6e286c45488eb03fe4f1c5f585a507ca31aa0a9c303184a0da42b78c5f080610142008c2f181a311c12085690aba054c62d8c5d047e1d44976430386060d1609d8bb6860709741c383031716028c17e89c308590c0e4118c6b0e621fac2b78c5f0aba15a462e8c5b09ea169428788eb129e38941e58c4684bb15a409d825d05c7208c5db425d82320e1c635825d06d230945c580a305fa4f7a12ecc5b024e2fac08c825d06322e2c10982fb283230941f082dd85c63d3212ec56f18be201c62d85a50e6e0b7418e884912a238946238401079a097216ec3ab076a311c200825d9ab631f20abc5a50f2d04ee39f8c3d0e7a316c39c8c6b0ebe1d8416e813b189e09741d583b5188e1004218413b8e7e30f416e8ba106d61cf462d81250ebe0c0c39d8c670e7231ac0ab83bb265e228c454884921a223ac09d855518be1694405879485bb1d7c39f8c3d0e7a316c39c8c6b0ade157462f8c5d05ba303411f890911960d14627836707ea0eec6ce841e868b1cf462d873f187a0b74606873918d61d7c2b78c5f0b4a157462e872302a64e740938beb047e23fc3a883031bda30bc1fe8513068a0904205451386d2102e5038c2485bb1d7c3b0873f187a1cf462d872308160b746278405278a10d41d5851306d233da289c89d17ea2faa16ec73d18b6102c0ad873918d61cfc61e873b18ce0d9c1dd8bad05ba085408c8c2527b62e2a205c55d18ba13d439c8c6b0ade317c2d2873f187a1c8c454884911d625440ff850d17d6144c3af873f187a1ce463584050816313c6238d9d1c49144e3b0875f0e76319c39f8c3d0e7231ac5fa8c4f07763674312879684bb1cfc61e83030e76319c635872f174204941b58a1b114622a442490d121be23ac4a8825d0276155462f85a50a261bdc312879882772e84397850515b631742ba875109ea055409d853b278e17e4306828989b2160490885de84bb1cfc7388c3c82af090c61e836b0606054c0f183f502ae316c39e85610a9e1d9462f8c5d0be230943a885d50a7231ac1dd880b26260a24463825d109914e636a85391ece04841f68bea8dab0eac1dc83ad17d6311c2e186d482af090c61e836b0e6e298c4ae887113f21eec99783ad18d6311c39c8a1507423094358821518cd054e0a981571742157462e4ded88060e1c5db873b1bda309417884349bdb19e46334d9d871a15bc4968c5f101631aa49dc93b1c4935a62d585da9ac71ac48984b9b97363032511c5c321790e960cc840b07490fa61f48a2285c70e1c216840305c630ba6adc2fb171525361c182f70859026e3f588271046317c635873107560f841e58beb188e16a404d894d0fc251ac44e8121174215a462d43f387e61072696c37b07b610b267bcc2505fa2e2a65dc51f0b91080e1018a1a9973491423b4cb78e7a2eda4dbc36b136d268e89680f28247049c09189a2830f061c2e04ca38e0a2eda49dc94d127651524dbc72b136d094e3ab825306c5324636382530d9931c626284569853185c32d84450065309e34b84c909de4ddc4a3912b145502069f58080981f297c603c86111120c1a546c4930ca25012237c7590eae11ba0d7c1af0b8128fe1a68349040122760938a1a8f6b4b34a2942c3887e39e43da8a8d0c3a227451f8e7505862a3430e87b5087e39e46078e83054239cc0249253212528fe1618c0f18e10b0e6078e831cee301c73a82c3097212dc22284af005e1104614842d06ae100420284030356309ca2b8e85057228fa614cc0f1d06110425c8445095e0d2c1a482d3184e1b4c7424c278cb61b2a546cc0f1d060b0c00e8025005e309c6148e73192239dc5468c071cea10b463e82b306f60e0c5358a2f0632097c7318d47028a)) (q (ReplayFast.packedGroup 6 0x221c08d414f89ba053a044c001011121ce82c93068d871b0c956484980fa3bba3f7c49524851df6255877c88c3130c93e4395810a2cb455b839505ea26621cac80b010a2c645ea84b9095e1104365839516520f6433c8a3887b3111422085bc848706a40cf4085901620041ec880b06d60214121840708c210d41a58383097b11142208a630cb62cc2230c085132a0bec1ec424390022cf2042c2430ac20f641c3875306d60bac0428c0d08620d4420389470e7615ac5874085848615ac121856107b20dac1758441097a34640428b0f15ee29eca1483950aaa15bc51e8b35161627141b48460897b0f641c383df097a317c0648848897b0f64121838707be0bac14e89b314ce158425e8d5b0fdd12f61ec83870486009425784bd01fa03cc651887294cf00740128c6093671584175942905fa1fbe4c7898308922612121c3d9196e202c1218bcf07b20e1c1b587ef07be101c218829d13660a5432249b385d6202c40389ad935a2b8a121c5710aca202c4d98243100e299a4d9c31307b20e1c405836b0fde0f7c2038431053a12dc253801d005e17140a5880715c626cc0928b070f8a2fd44f14b078dc63c121eccb2d10160f644038aa887b336745968b0714b2307c5968555154a158455082eb08922ab4a148c5d143a15bc1b489a701160f6267bc1e50b812c1e1218d9c94ef10fc221873d0a611fbe4038b1c86d7202c1b587ee897f12e425b835b080212fa4e0c2a308651fbe3fa87ef16710dae3e3880b19ee38042b08e251a3239ac53b82eb088215542b5856f160e2b5c4e0844906d62ca4a148395147211845994d198ac20c2c68c4e6b8fde202a230c08b08c20f62712c7ef15e538063f787fb163134663a984b9096e0074017856f0e7e251c3c18401079234640a38ba499ef2cb440587ef156d2e86579844916512cb65d08cf708822cb4a148395147219b45994b2d99ee0bac4058b291c0215ac56b84490ac22bca587cadd165a112457b4a61887e11041124a45949611245224873882621ca452c4411dee129c00e80d1054e0a8414d8f05267a3b8477488a51cd126b62248b0e8247048c530812113592aee68787fb1575388e39c8a47948e1992701c4b7094e172c2b085cc9c0320244098b18866b0cd41508ba49bf31a3c0368f2697ff12dc01781a917fe06926f9c7550ee237b667589469b3b2eb4405475d888a10fc3ae4d5b888a10fc0b84d0f90261ff458e4b9b90262e6a67bc80910152e865d0880a8c8b111421f873b0c89318e2228c62997b1ff44fa4c6b897212bc633c40328cd317e253801d05f603425ffc5e5135d0bae175880b087e1b8c3768ffe91d72ffc4754c5d956e202c2208bad072a201c5578aa908c215545524c5b92962a4a1e6c4b9094e111421f86b705462e2a15cc3cd05820ae474946878cfe1a1c5924c4f888a110459085bd145d28465988675164119be5088b3085d7202c175843f0dde1bb47e846658eaa1dc44a342f785ee19bc56542f78cca0bda04dc1250135311e2d289e2987b10fc22080a7092d30be21f84411edd309621f84411fb219347e74b8b8e76190a331c57101550bde3318ad285d70bac22084450cae12e425382f70d6e2e2c3308a070cd228545924b8b8972129c17582f70d6e111422086571642281c33a8a1516610bde40582eb0882111432b843f063a1ac439d8bad05ee281a175cb8b05d52e4e25c84a7088a10fc5c98946971712bc25c9377094e111421f8441148e2e2c1a587610cb6251c3638b938ee22e4a5c5c4b9094e24b4480873b0d6d291e1a3870b12010bae25784b9148e1924365866d0cd20bac51a4a479016111421f84410dda291c74d80a11d8a125c11285bd15c32b4c53ec6831441291e21f844110160a748cb86ed1fe612bc25c937709ba01b45c58a4714fa1442523c4af094e10fc8cb844509724ddc015911908823fcc14c829f148e3ecc71f85bd040e01045708c210c4211e497d4b8b90162eb417d8b8a94fb12e42538445005612bc88c877114f919ce599867314711f7e3ef8f72981b12e425b8387232210c25f5cbd5162a200458c4bd5900e203459c4bcf958e201c56b4bad97422adc4008ab29743203c4048b389737203c58a4b8b932a20044cc4ae1896e10fc01781ad15c24af47f781b71e452b8625b843f005e06b40e081b5257a3caa56dc39303192b463ed8510958316f44c84a07888a10fc5608a310cf21a0c5908a0716612b06222843f0cd219b43308a35140e28ba531c6690cda28d2523c4b9095e1b2c59882eb14231a0c5184a078e760c724d8c661155d01ae342806a90eb092c32f480b9f2226c443a843f088238847c38f7b10160b0c021935b273126c67c8843f13623dec9cc885911b6281c3788f5c940f11047c384b9095e028405a8d911f4a2a04324913e9363388443ac8751f212576433931910d1253e3a58336921329641da8a7e91ff49fc55048eb945e1a0c59248758de23d7414f88749153154c2fb48a38d06265243ac6e51f4521c63ab835b06be1d545604849894e00741f080d0901710fc2208f8708f63dea401c47b00864df23ddc43f08820894687479b90a643fa3ccc7410c791e5602181ad0972129c1f6921301891cae132848b0f3508de114823700651c9e0aa837915c21d3237bc34d14211b565e783ad07762f52306c4ab24ed) (q (ReplayFast.packedGroup 6 0x112459240af888a110438587410d521cf2055c159101602ac16180af003a00bc15e897d12ea08bc40789950ac21ce42b789850cca257c0a5812519590af6057830b0e8a1994117c15910160b0c4be87fd13350566117866902b108be05580af104226520acc0ab015e205c2e8899081570b0c4be8031003a00940178989015602bc3ff8811086902ae05580af05ba170c4c284450886202c3d4879f045e25d41b382bd075a25e418683a521b61c844b3899b0eb21d4c4c3815913290af605780ab0f3e1ea43d882bc85bb02ac05784b7094e258c2e387431316202c3d8879f045e25d41dc82bd99d630aa117c0af01561e7c3d487b1088a110c1858721069e0ccc1178523055f1d4c15e422f896e129c1f5831e83ff1dc439c91c281570abc0ff8031005e00740128989058625f425380d1015e204c405942d045e25d41f583e9015508be161897d1026202c057801d094e03441f682f1045e1ce416e42f1815e007425380d107da2aec1d68b831ec50b76161897d015e11142218ceb1e9a1c841d6877712f107fe161897d015e007425382af01a20fb416f8297053e0bc4a1987c105ba1ce44ba87eb133607fc3e183f712f21d9c5cd42af858602bc2228443055e0b7c4be82f10ea61ce44c5880b102a266c67583f70e4231243d087670eee25e45cd8975070243643dd83390eba263a3ddc2730f750ce633c896c85e300c4017801d004a2624161897d05be02bc4ca8811101608bc4ba830b0e8a0bc2117c2c312fa26541b98811015e51544a088cb208608bc4b38979074a258c1dc833891873d8c461833897370eb41178f6311873da446186d728952e0e3758f6906aa312255dc0af12f20fec5c14a9987ee0fc454c42b397362aa44068ab2855f0acc157898b8ffe262a1b6cabb1a1e2aa2157c2c3015e1114221880b055e50b467587a0855f33ac161880b285a02bc62482ae85e3199441842b3815e1ce415989951316202c161881112f90ace17882b3015e1d144ba42b3815e1eac0f08739132a046405787a70f561fac391836d04260aca3fac44508861e843fa872085e3307c6758031005e0074012898918ba1ffc40580af096e111422184af0f421994576899b05e233ea3ffc2c312fa02bc3ff8df313353176161897d015e1eac39c880b1022265260fc0af096e00bc95e8c1e985700c4017801d004a262405784b7088a110c25786650e42266c57682f11ecd307e134896297c7007401789dd028e060258ec01d005e44ba533c1450a6129661a7835b08591fd625b802f0eee1e7c0d48268880b1fec3fa8b1488030f9425c84b7094e111401584af06b610042029119199102ae05587ba942b1d0c33248a388fe373239ec445088619bc47587570ba21d0487946bd8fea203458e45d1888a11045198656886b1ce44ca42c3815e10d43b8875505860964222844319d61c843a0873911d510d621a880b015e266c3fa82e3132910d616180af1046228a178c5d114b10b0e057896d05e2299c39e899b132210d441182c2886b02bc40587f5142a2652178c96d146631ac1788383015e206421a42f189721114257844105e21af2331c6bf18b90d7e1af8353189117462e885d31a32261a0f4c4b9094e4b1c35b40af83d202bc4ca41e983d2198a560cbe31391287650e8a388cdf298c33744bd897a298c5184a598bae259a519c4b9003a00ac01284af005e11046488a1198521b1a057c1e9015d1aa62de8982828300c400e8025005e1aa40a0492b888a110c185892a934f0fc41cc4727934e29645598aa50e4e2a824ccc94b1213307c48441e9888a11040f48ca3132a19a456048758ea61d5441541e983d2091c4c788750cc226424c1ca1112e319843348b2490eb111461541e9895e12e40f486cd0e7a2644330898f19460b0e334899483d3266404281e9103a265416184b9088a12bc22086bc85870b0c39ec445088221d235ec5bd0d950b0e334899083d325c46758999010a1d54222844303d21f5c3e987210c0e25f4172808518c212dc2538031003a0094017883313120f6439e89910b8a261435e85a51fd907a64b8897d05ca02142578025214e0b0c6308f57087e3d3c2208f51096e129c018801d004a00bc7a9847b130607a441989890aca171438341e988823d4421f8f4f08f6260c9b587eb0bf2206c304855f0ada51844ca8f55130a257c0f491d7146536761a693dc8e4f0494393436d86da4edca2a4d19888611040b3854886f30de43a64cb79ff212048004b3f85ee313c567867b166120b659684430882059c2a4860710592cb65968085156d0dae042836b167d328e1188b8a98eb1c143f14c618f7611042228c610b7a264413986690cc226545c5898e98c3198c4ca80af8f76007401280ae8cc71a0c4b640af8cc602ba62ec6bd1669293635d8a4c983f0eec1d88a54981b0fc41d8841c943b285c1dd8a1c97eb19b45904b8b888a10fc5c544bd8d0612f25f1c68313d903a602280e8956312ec55844bf880e12fa55dc5f91575227639b889c977f01e45df4bd5892a3eaa5e7c0a11b012c2e3fe8c7480230a6c0084b0780861132546c4e715190f7e1c383de95ef180ca404ae380a645fa16dc2f305b50b8e39c82e294f7139c5f14a67880e4312042c7850109247e9bc891e8e330ed438c4a3d891a4d1a4e2c4e721e126cea1694208237) (ReplayFast.packedGroup 6 0x80c36b83f6864733ac1c0813b05ee1ce433283231ab6202c09d83e306da15841ce432382760bdc171802f096e0bdc09d87530e72111422187210eee06a4332838110160504057801d004a0db4191856f0ac20514091839d0c8a0feca1480b087f711049608297171a11ec2448d5e873b02bc47f87fd161d0e06675880b02760bdc39c81410ea602bc25c84b7094e111400e8443005612bc01784410e4219943d291190eee06a4171836d0ade15840a2832307ee048c23d8ec11dee06e47764323997a275a17bc13b05ee0c8c1b58b2d080e0e1c1ef829d08610c8e0a0813b0ea602bc2538445003a110c01784410ebe47d4390911f066a053419191510702080c30e847d090e3bd457d900e864700740a0802f02761d7c3a984a7088a110405791f5223e0cd40a682f7054a0a9c5c583d11742080c1ce862b15cd0bde0a0813b0ea602bc2538445087e0074221802f08820c8c29a91f50ebe447c390863d066a05345d0820307020bdc1ce862515cd0e7622485ab14d60efc3fb42f7803a00bc0a6862515ce0bdc53543818972129c257819f073a05ba19ac43f003a110c017856914cd0c8e09d814781560dac59682fb07bd0506057843f0882089409d875306161114221838107f605043d0892c828304ec3a9830b088a110c39f8721097212bc25383fb073a051c19a8141064605f4701819e864702ac0a8801d004a0c8a0a0c13b0e7e02bc222843f088227c431e81410a690fee0a38335225204ec39f8381004a43644f78ba4866b04ec3a9830b066a1e941e64335804a2e9421090d4828f04ec0a382a5054e50ca0a3c01d02760cd418980af004a00bc22083fb0162051c12c822d0a0a14d41e886250432421c96543fb827605f419a43f7a24a3d8a1faca7315de2ce46b489ec87d728d451c8a17144a27248528d68874b272417389d686a30d6c1a88c4886df0d4425f413b827602bc2e886810cd62cc217bc1270b562292172c2bb0086480a159c4050d7a2cf2117c2b31062202a0acc44508821a1c17b8b3f189e16f433d8a34827702bc09d822f0d020562117c2e5027612e4253822f0d6e4b041178beb10160af441942e585ca02ac00e80250ac60c7c191c2f901610c7e53080ae85cb04ec11784b9094e0c7a117c3eb027605646758a14827704ec6758142827702bc05584b7088a10fc22183a506260fdc1fd8b2d175a10d41d5813b07d62acc59c8aef06ce1d1c86d8a9307de0fc406485630b7e26f430387190a624c4c1f98587141a2e8c528413b815e0fdc1fd813b0d022aca09dc3a5015e0fdc1fd843506de2eb4172868106ce1cdc1d5813b137a0fd446388c50fc2239c50d889d0a1627b4191822e87eb02ac1f9841d14a20fd450685e51a2904ee1b38737024a04ea172c0af074a0fdc1fd843506de2eb405582df05ca0b9c3408a51146a091c11885c3137a15e4500932e8b87028ca0e45798a0a0eac4de9313141a20b42bc43f385ca0fca21ac0af074a0fdc1fd8435156e4d141d6894b152910d61fd831313324d121fdc81f010a0dba0c3c81f010a02ac20382fb284a0f2c37b89f117fe2a540c39495141d0fde057836f015e0fdc3408b1487ef0e9405784f107d60fdc7b183b518b50fde2788beb101620cc25b84a707c2172c4f685a91f110ce625b833887d71a0405743a5815e0e943408a72874b111421f87490472190a1b7c68116710ce63a386a08667168481d42dd81920542117c3d51525080e4ee844913cd05c6058815784ae4a1a0a1c7410cc9032e4ff8d19158502be1018a9d045e2b1c05584b9095e204c40580af105e2b741fb80cb05ce0b945108a4107b20ccc1fd83e90d8e2a0c52e82db0ede0b741b389ff146e1f2a065c22f158e080c54e8813101602bc41788310e722b741fb942d088a110c6758c490f421c843b387771506032c56588c305ba0faa065c73918c502be101822f158e2a74409880b285a12e42538445006200742218025005e02bc56b883319d60ce40b886a30d6e328c39d8a2121b61c841b78a830ece0ec460688c511ce1e4c0ab87970e622afc2d085a914ba29dc0a180ca82e3080c1178ac7153a204c40580af1066111421f817115960e941f5c67914410e961ec8661159d0ce60578203045e2b1c54e8813101620cc25384b905be0b9c5108ca3063f1adc96040af99d6080c54e822f158e204c4058815015e1992101c22f04060af418f8407103241cc67586650e861ce42be42f185e2288218fc20315ba08bc56387fb1016208c18f8ae08667111422086b90d7640f4567431f8ff6202c411831e857b0bec055420381562b5c04282bd103a2b4c10182fd14f9080e19c8ad7010a0af440e8407040610b41a58383097a11142218441069a0d2c2a487d70cbd080e56b8085057a207456984070fd60ccc10189aa86672b5c04282bd103a101c199433995ae021415e881d045e101c19c833386662b8219ccad7010a20742bd4203875600c400e8025005e34b41f08a5d0406032a199c0ab05fa028c63e810505870a9c96042bd85860af451042c395ae021411782c310510b761d683e914b908be11782dd063f2b4c178c445088219a42de8ace85bb08bc161c3d9159e328c3308aca845f288453e8ad3045e2b5c042881b057b17443368ace845f29f456988211016388c56e87fd05c62a720accaef15a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6147078143010a2cb43f582f705ce269c50c41518286021459687eb01560324153833507d60b9c7a64125863a050423c8143010a2cb40c384b7094e497c30e80ab088a10fc00e8443005e110443a8833105615b42a98c3d092e33ac04382390296054431e90db17260a8c152903b02490546017801d0472052c0a18085165a1fac05587230c6e1c9c5ce8351019240ec14a815086a3050c0428b2d0fd60fac34183f486732bbc2d28b38863b02ac0a08c3d0ad615c40a18085165a1d8c3af8c6308f2061c25b84a724be1874222843f003a110c017882f079a436c963831d054a052c0f08125805e00740a58085096e06a45f18181024a0e9491b8df0830f050c0428b2d03160502042c141073a095c1a881410156061c0a1838d010a0e74414840708820bec1f0894d085a0d2c4fd84bc830f061c1a881410ace050c222843f003a00bc1e48339028a2c741ed81e9216d0f260a08257073b15940c3438d830e050c1c68b390aca05021c6c143073a050c1ec838c86a3061c2b0855f02750c7e4ee81258246267409289ce84870f8481d418781560bec0c38351080e00740158025005e1104217842d06960e0c18f4187830e007401783db07c205320c3c3510286061c121439d8d0628e2121c3e104850e5612386ca8487050c121836b872a2bcc4f885a71631090e1a8824306d6207409d84790852050c25b84a70b8a0e7412b843f0c3a10dc91b82a11cb21b9c719439d8486050c25b84a70b8a10fc017839d086e0a840cf83cb03510e761a8836b103a095a1cac7c5188e27721c6c66916650dae203814310162fac1ef8bb7072a31d2121c2bd06a20f7c09d853504860f7c203801d005600940178441054e10b41a5831e84870d441ef8407028612dc253836b0b8a34b425b8445003a00bc220866f0cb60d2c21683e1079605341218ac086d7207c0c3843286a3050c055836b06a2209c09d8c3d0ba219ba171c01d005e052c171906a86df029424b435182860dac1a8882886db0d3487b43598be60d642a4435182860dac3af8143057a0e1c3a984b9096e0dbc21683cb0f0637b216ec753097212dc185873f128e1e0c1e482dd17490c365fa8a2e85c700740178ad485bb0e1c055801d005e4c040a5873f097e0bec2164257888a11044c185bd11d508be222843f0f31050e0a1844904ae08bc1b6880a845f095c1ce84490286050423c80ab045e50b421a82dd0f5a31241aa8d310aca38ec0648cb10c1e325a16ec143028210d41ce85d10156029c06480ab140e0542159c30d0eee0fea12bc257073a0f9405582fd07064b0421983510859095e1ce83e5015633ac12b843314b2312416e42578892050c12b880b05c60aca12bc0ab19d6050421f8441084210ac21384af028602ac17a8449096e00c4012838d0be617b457c85d104ad0e362208141087e0e3441184b901560bd41e784af02861b341ce8141096e1114017844101fa15e40d5842506ba170a2bcc82307ca07743cf87a90af2251a1cec449028602ac1ce822f05f616aa2e1c65f0cdd16ae2d592c0873b33ac1ce87530b5612dc2228443005e0fec3d087770f3e06a42e18f6d0dca0fda2e1c5c3073a0fec3bb876708861d4c22287a110461fac2d5814313ea275c4e98a9925820b7c14b8b9b2866273a2e1c3fb0eee1d9c2218753073a11143d088230e721fac2d58143015605443fa82df05f227d44eb89d313922a645cd89cf0eba19e44f3439d8892050c055880b073a0db22d5c449028616ac2e1880b05c60db22e1c7530b7f33ac62445ab8892050c05584b9096e12bc11782b310161eb43d78ceb18921d64576937714b2317c17a8bf1139627d44f189df0d7e174c69b458780da09ba2bcc0ab014e1d5c3374535987a02aa224c141087e110424b81410156029c2b58ceb0e7910d621f8441092d108607d8496883b3af47a681b91dd1101605580a711d510063a08445087e1ac431e43fb8ea61ce44a3439d87c64ec21c6c0a1092d0cd619a89cf075e295219ac3b9075a274a0b8c3551a21050e0a080ab187a05c4675814311d50c7e61484bc82e31ce440a8a46828f12dc25787d30bd9050609d8171028e04ec39c814102e20074012876501620c7a0a0c1711016050409d80af071a15a419a856f028e1ac41ce89ad102623fa1cecceb07ca10c4219829f08010e061c0847b0912370a1c0c8a320210cd60b88335027615a40428753015e11142218ceb0e42356c39c8ba0866b1c1409d838d02e2240217bcab705ce28e20b8c441015e04ec8fa81410ea602ac25b84a7003a00946e0817118920bdc5c58335016243542b4925f054640ea19acca302750c8e9bf879285ef1104057813b23ea1d4c0b88c490972129c35b417182761d4c22080af23ea1114221875f0e4237040a080ab0062007401282f70fa21f5432b80c902a20be4177817085ef0bdc222813b015e11043af843f0c7a37040a080ab003a009451985d10b160324331815105f60be4177882f0162158c52242f7888202bc6e080ab2252111409d875f087e18f429a875323ea110c3908141004a20543d0879f146617442c5866305ee07840a890d505e6189452542f7815603ec16b82038cee292a0a0c13b0ea602bc25b8445087e110c017844102820bdc39c8323102a47d43908c490f421ddc3cf81a9066a14d4519863d0b16) (ReplayFast.packedGroup 6 0x48c35b808505d6032c415844100624a7c3e8892b02a615b43f5843f0abe125c04385530282251c3918727173a1b141ec874d1282232c3418a13143a0fca0abc03102a6154c09e83d914521a0c58141538246032c042883305d504f609180cb048200c404282eb0fd602ac21f844116622ccc557872506e6125c3a68087014a24fc4dc90df159a05cc504882d15fd048e0ac808505d610fc8cb81531891032e0ac808505d61104065835f02460f644fd88ea824702ac09182fd0cdd048e04282eb019605643d78a590b7d032e0ac8031015612e425382bd0d6e032c101866e8197095c2538159010a0bac15c8407103e1d5415e8031015612dc222843f003a00ac012802f0882195c61487d106ba0d4c1a58947027a1714065836b02ae3bcc09180a50305032e1f08c7d0195095e01880ab087e11041b785d105b6095c08c81590d46090404282eb0fd602ac5988b33166a26e453787250ed20de4090893913d2239c3c9879107560cca16dc2b902b1095e0ac825705730dec1ed81e884af095c018808505d6157c4144257803a00bc0a58085087e3b32123c12306d63bca117c3e30859056621f84410062125c11780ab02b206b406486e50062090423c8085087e11047fb8e430186216446d85cf1d3e02849c48fd682b302ac123802f003a00c40528145010a10fc12b815902463b32117c03101560904042843f05b638fc15c80a5048e0bac25b84a7088a00bc12b822f0c7a10dc85b852924be3bc4091903b052a4e247e842db848e00c404280ab087e007401780c905b602940a28ef104ae056409142db887e110424b80308573021421f8dbb0882021421f8ff3006211e417584b700ce2bf442c88db27e2501c23484d9200214cca268ffc84af101401842478eba095a120c971006202ac53182f90407029c88d41598062021417584b7088a10fc22190b70e8e14c43d6855f0d41055e018801d005e05560a68567028904f625c84a70e861d1c35b412382460c7a065c0ab096e129c2e282e3048502be3af8946806302bc06582f1006202bc04282eb015612e425b843f003a009401784410ea61d7c3b1856f0aaa206c4108947044a17445198783016205540a3824705b6102487240cb888a1104340866b0d0a2cc42de8a348063032c04282eb05ce0bc40ac82f70ebe251c01887d5097e20ba018c4450882032c17384af05e2021417582f70ebe251c0c38657015e055421f8225003a009409e81470fa600c42ba80b11a32328c07981570572080a0abc2f9015500c60558031004a028c0ab413d888a110406582e705e2056404282eb05ee1d7c4a381870cae10fc057822501560bcc41782f5027a090217ac0ab05ea007401290e701610bce06582e705e2021417582f70ebe251c0c38441087e02bc11280ab003a0094182928701620bcc8734305894e0bc406582e7010a0bac17b875f128e1f4c222844321b620742208159030e195c21f80af044a12dc92f80ab003a00940178247016243543398d1503560c145d2813d879a18f409e4305810a02ac21f8909060a0fbc1b58fee860b03240ec42f7894e02bc04282eb019612dc17382f102b2497c3408085087e0c3458a83391ff50bc60578085087e110468e84811a410b9e3ac837482b302bc173894707f61d040ac42e7888602141758445189212bc05780cb015612dc21f801d004a11043828771044a18f451985d1027a15d40588155028e0b6c179835882ab021421f8441196d051e3318a4d14a504f6220843f044a02ac05181508197021417582f701961d7c3a38ad30cea2b2a065c2f70196158417840cb82a60bdc0a08947010a10fc5638155142a2b7409e81471ffa174c2eb80ca828f02140a382ea827b0bdc0a98141128e055404282eb18922b1c09e85fb05ce051e0a3854f05e32b4c34182f085cf021421f86e52011055617b8ac702a605044a3813d010a10fc0c3815505ce17ec36d900a82ab021417581470fa64c9209ec08505d610fc09e86091ee504f6042843f027a3fec042843f030e1b6c803413d85ee2b1c18e808505d61fac22284430882148c3cf8ad7030e04f42b4854f0cae26ac5618147159e1d440aa835115ba207486d8a9d15060dc418283f10762107c463864f10990d46042843f0ba61aec805413d85ee2b5c25b86a1010a0bac3f5844508862b4c4198829027a436c52e893b15050c760428c2e85ef0214220843f05ee3dba186c4f116290bde24082e6830f02140c382ea85cf021421f8f70830f1f445194153887e02146704141810a10fc8cb4085815602140a980a70281054e21a814082870bcc9e6413b8bf65182092c4d10eea4be42334085824a04ec05780850ad623aa042c143010a2cb443a8125088a1104419882f0ebe054432d865706a61f444a34151861a198433c8a30827711e40a041258286021459687eb015612dc2538445087e00740178441024a2e2c321843702761c8c3a38749106615b42a98c3d092e052c92f80870e4e2e740a98187053a05420c3c0ab20760d420a9c143010a2cb4415894b0276050c0428b2d106615b43f58553087e11040558497010e1c9c5ce8c3d07aa0fac3418ac114e6054c4de4151810a050c59687eb027620cc2a9856d087e11040558497010e1c9c25b84a724be00bc00e814b187a11e4351815105520eac1f781d90f2a)) (q (ReplayFast.packedGroup 6 0x149419b42b985723d62101c6e504050bae9b58f66857b39dc53c8e7884af1d5ca1842038406095c175831704ae0bf410182bd115a00ec268848306aa324c6ef923b04ca12744278853273e387c46d88f30d2e4d3445884eb1c3617543ba8e130dda2a1c71042bd84ae0af2198c46526d6386a18bc25704060bac17e820306be0af4456803b090638646ef923b06621bb44ab884f1c42386c3eb8316857b0d7c17e82bd0406019c76286491502238442b906e86bf0bf4101849d115a387a179c2091c31095e17e820305e6095c8a1861d24760d664288885165d0d460d8818e85e70bf415e820309a2120c14f8f952476127442788531f42236c47986ed15024d3427989571f46192429985f922e63e6a12bc2fd0076084c101848305e63ddca20825708990d0601d872a86733e8405a92b51d050cd69c785c086671ec465d433191de23cc46d885320fa2a0218fc5fb286d0c5e033905b11b64e5c9968a8085fb0bf41018317115a49ba18bc2bd05320c5a18ec5f902b10c5e10182fd115a3832186c6e91e961b5c7a48ccf099602dc21d8355244218247a2936b089a112c35285051e4e1d3c2e042fd857a0bcc17e4305897613fa17ec29705eb1b947a342f3853e0af695986f1057a0bcc66b835505ea3d3c3768a871eb90bd63768f5d05ea187417bc265138d0bd666b835518590bce10186f1057222b470742f1924a14b40e891530d5a1182175c8ad1c390af615e92b285c71b947ac42dd8dd61b847d042bd803a080c24182bd05ba131416d82e30de2383c74c923b093a00bc4298f5b247e23cc4ab8f5685c7080c15e82dd05b61bc47078f390fe6149c59d8ec885bb080c15e82db010e041426884830de2383c7a784971d320d0437681c109e63d747a685a90f5e2e2215ec2030906094434b82bd05b61bc491d884f10a6236c47986ed1502255c7ae86491eae1f5c28142db8de23d5215ec6f105730a9479c42b38de23d6a12bd14d2475095636d8f7884a31bc4120c6db1eb5080e0f482551efe095c7b784c304063cfc132848d046600ec14e8f6104a2385498f920710c2002444482170482414a12ac01d04063cfc132848d048e08cc12a8e150dca3e0c12b8f6f098a0acc73d82cd09de28ac9748afd240e216c02f88f101e6255c2f48f80856712341018f3f04aa38543728f8304ca08cc93481c1053a3d8212bc20317823cfa12ac1e904a30a7c119424fa606255a125c1c1226d091e36d8f8484871c242cf42418c3a0c644028ece8407080c119c6f11ea1080e14c81e98dca3e0a0c3c6e5053e3e0a0b9c0a1183a363a0b2c94b1061056e12589fa825b21b409641598f5a13244d08fb10976224a0abd18d2195054e0f284e1036e41720a8c0bb0b3a434a0a3c7472201050e0e880b70b2604be00e810f00a649c40d292ab040228fc0ad8165245e0cc40a2412b825e000c09540e7803a071c2c9810f257a4aac56490450996014c93685cb01ce178c51f831704010506264923d0f7246e209ec3b507662d4a091c01d081a45644d740cb86fa08cc65940af803a093c12a803281570074208825081370d5c53d87e8810b007487487790fc900c60fe89a2805f2a242e0402b89024cda012c4912781007600e8723010a02ac01286a318c600ac2e88a33005e2c840a886e705f23092017c0250c460072015c01d0e4600c404d80250d46318c04282eb103a20540c5801d00562ca43998af280570074397872d15cd009604d808505d600940158815146500ae012801d0e46026c3a980850972129c21f802b0d6e34a40c389468057026c04282eb097212bc2208511103600aa012c09b0ea600c404282eb0972129c21f8025201a34ac62486b70ad600ae04d8401003a1c8c0188c63079a032c04282eb0aca1d8c0f480ae804b00c4055809b086a029425c84a7005600941e686b7171608e42b2856b015d0096042843f004900ae21f8085232e026c3a982eb1892009636d8ffe803b026c04282eb004a007440a882308022ab42e889b0803b026c018808505d602ac25b84a7003a00bc0658123104e20742b285c505ba052c121802a8247009455b809b0ea600c404282eb096e129c222843f088611042b2856b0ebe15642e28aa1155220bc55284f50b4a436c3a8850d1fea349c6928a7f11f2251c3b6892f030e192c32b8aae8197026c2b88030804b026c018808505d602ac21f8025102a10042e88a330246032c6954123804a0214175809b05661d4c0558445088631243d0812307d20be45b193c90669048e04d808505d620542e8840102a1032e0a88147014e050a012c0250616026c3a9873f128e105c018808505d61114221856b105e061c86d8085087e3de4018809b0aca15ac22284410cae032c326831c819712dc25385c50136021421f8b3316222bac54786d30b4a0ec480283cd1fdd009604d8031004a1cec63183cd0aca15ac2b880ae804b00c40558c3d004a0542057c02b005e00740a584b7094e171481d80aa805700bc00e814b096e129c2e28085087e091a012c09b0ea602141758445003a00ac012802f08821744614865706a61f44057409b8062021417587eb0972129c21f844102b2032c0918141027a1d5c0a9856d0d6e20ac94f85530fa2125c4a3892b010e157c3918727173a055c0b989bd14e6026c5774173827a1d5c25384b902b2) (q (ReplayFast.packedGroup 6 0x34e417e8e0c85bb088409d84d1002611ec15e81891e8e3b1c3078a6505ba0c747a14309a7f2191a15ec6f11c1d04ee0098203057a0d7c1848e131b063cf47bb80a1008239e403680c110b2416c96481e31592170488b8f7502763de434b84eb090222c209dc2031b06028409d8e7886130d7c15e8203061206241d243c19b1a028466f43a59afa3cec0508e7306e7200c0da8b0d0b810c36103830c86bf0af4009820306be384c6c18f3d1eee3d7c7b980a10082070473c862110b612044788f7309a2297c46e89570fbe3de47ba83d91ef50d7e15e8203061206246be8f3b1e8602840e08331900639ca184c013057a0c24706430da5061bd4467866d22ed0c2600982031a720bf60508ddf00da11ec37f8e1f06624a0a16ecf390de63d2a161cd8d0782364215ec013055108863788f4e831311ec9164187931a4d3a0b9c309199904de347835e824b225c1704013844204dc1018125002605cc0c3913d1b09061e02b92b70b820a7c14b9045227a134421d8d471aaa35f46c6806d031105ce0928221002604dc101818705360a5c822843b09a205cc9fd829f0b820b0c15e806d05ba11ec17e8a791d8e011c18642fd9d96062479d42dd9d9a062479e42bd9cf239cc23d82bc85873ddc7b48ed71e8e11ec28441739a8e360c6be806d05861bfc6c74013824a004c89e8372802708cc3728125099608841b993bd03aa06b49fd85c1026e05cc200801325110ae69b6911680270074036843b208a02dc152915905720b7410382fd008a042c009883910fa21a450f89331ead0bf676482db1da90b7679c8f4505b70adc06e42b99e9a3b2c7b382b707fd05ce092813702e639d415c8f5b027701b437f4125824a0a7c0f4822107f604ec09286e505360a7c14b8f691e8e06e43488ed70632120424a918905fa2df20dcc4c7235a212a092c233044204ec8ba84c70796049415381cf054207242e086f11eaa3d6479c89271d910496372928905b60fec0dc86f102490b6e12082db0d460b7216dc2db05ba3d6216dc3fb026e1bc409283a50b8104ee16d829f03d20b6c14d82db02760ce614f82eb8dca3dda09dc22107f60f2c16d8339026e04ec1e683cf08f602dc175829707ca070ca0f84a909561ba4097814f1e950bae23d899f079229e417543e588f63b1c2d691d708ca3d1209dc3fb07960b6c19c83cd079e170409d843b09ae49047b383c926090f3e23d829f079e0a5c7a3804907d60f921e7c29f1ed211ec21d84d70b823db42c1813b079e3e6c7d1814f0d16525c91a43cd853e0e3219cc2db07960ce47c2829f0dae3e0a19cc29f0dca3e8419c86930582219c4489195052e3d1a16dd2b304660fec15383cb080a0b6c3788f4f024a0f342e04405879601b435186f105721bfc7ad43cb844204dc73d8e7f087613441e58405052e0a7c14d8e731d0639dc10392410d1e189c3c785c10d561a444918e63110e098a202c13708031bc473a43cb826e0f2c14f83df8dca3a0a1e5c1371cea0f7c09b8e75079639ea1fdc20326520a7c1fa42c3853e0b0c6c643f384060fba110c22101f6080c1f983f58dca3632161c2c3052e35f2161c47b133e0f2416143f3853e08821f7c6db1b1d0b0e9b58d8a84431bc409b82c3020608841f0d13d1e9d088637881371cea3d4416182e30d4602f4110801d08f601b405b86ff1eb6456446a8f56873b14dc7a440dd872616240f280dd10ce21e4448839d032905ce16e83e107de0a940b943ef9266219c4688891056e01b437f91951ef21a2c23d8049089a1bcc30e91e11f490b0e16186f1054e0b8a1e4c47b08ca267a161c13702060f2437882e3024b00747aa8f511e9a133409284810db63d6c91f8f57235a46241618ec8824b00742668f55026e39d47a8806d1e9e11ec1208697247e1c1c7ab94610eea04949b581e311de19248eb905b1d92418c890930d056a252c98e43eb88f611949b58f9a87cb475c22583e51dad0fa647b895687cb14140be8ae287c304dc3708e84879317041e481b90de23d4421d8f591eaa3d34268924087bf1bac74141b98b8204dc3788f511cea3d547a68583037212041e78f5d07b21c1c7ab93ad07b7252447743d98d2e053a1e7c78d0c0224349d643cd8d2e04ec7ab847b0dda053c7ae413b83ca04ea1e5ce7908f641e41528e728793170409b86f1074b2a7c7a88f5b1cea3d5421d8693256a160c973439d801a0a2a0b9c6e11e9104de1018137014205cc07b8d85120a10ec00a805f053e36341ce8d89208a0a6c95b82971aaa36042e08d7d0726042c10380451bf90e761018137014203dc0b98905002a0a7c6c68caf059a36141ce829b1b010e7634781e309a210ec27792410f1e17040f88d8b0b0217ec4598899122a242c2ef85b10f8e06b45c086cc871b1b947ca43798726081c46643758a0a1a321b8c01d098e2f82161c505037e1a3209bc25106e20dcc09b92c102bb00749fd84ef258a01cc02591eb01de02dc152915903fa0d340ae9146826f0b0c128837306e204dc96082ab803a47ac2668a2b03364ef209bce39003a09441b883732682012c03984ef258a47ac07780b7277a0aac0ed8697145605f4888827b069a0e2c0fe85e90bce17842bb813714210dce101932886e3080c07a932886df1e041d3400f801e49021b5cf510dba3e121afc88b19990c5e324914085fb) (ReplayFast.packedGroup 6 0x3f040df8ede8adf2dc433a8b748ad73d8c6b08dcb1b360c640df8b6520762eba1dbc45f09de1a5c9bb842b1ec6015c26683cb0c6a1ac4288833712960dec8ba829307ee15ba149c293254d0dee0d680c906f6458a1d7c4cd150a40fc3a183350f7d0dee5b283b516cd08be26683cb0d2e13bc215845f054e3d8c15285a5092e089413e85750b5215ac4898b6b20762ed41fb859d074630541d783b3076e30646088c2306f608ba2d4c27d099a02e42ba856b0b521ac419a87bf0e7230822d4c27d184609f47b184330b5240ec5da83bd183115d62ba8da88b5309f45b585a78ad6361a2d2c4ef161250040cd81da8b4718640198501022d15e63e68f888aeb36ec83c8d9a8adf2f0c5d883b5175d15b62158e168ad7099c1328fa8813f099c04f4569885639f22b3c42b1f1a1556215829f1c2d14de2158f408a6b0d5c4fd89f68a631bb481b43338c120cca290c51708ad14360d78a5a8a130f7439045078f3e497a281c6970d8d13d63ed891a89a3181c15785770ec649e21f2c4c907c9118601c8460883f1a6c20f40af815e30a2260d2a108a912fe2628fb4897b182442344b98bf6297a25bd13d18f62a1c6a8401980324af2095c319037604aa257c7c725d1129e3d386b68907295c4ab44818d2e357223dd0b5047d1196036844308c720fc25093fe88c31e6c434444b81ee2f4a1edc3db12ad112602580f5099a0a9c222c1db01a1110e0d8810b040e0e4c41c887b21d5110624b8b6a857301b415c443fa6c2255a21ac933040e2c8a217d06f1f9510ae22f8012884b4d4c9714421853e040c9a843eb89d60faa20fc597047d10466d18a791b6d101e27689be880b1d5408793fd1296436c85d84f928d90ffe3d3938287f71664a2643eb8b2e1a7c11f435b86c20d6c0fc8af485e302dc17843e58d2e477a1cec0fb27790dfe8f28904865f132c2c68603239629a48cf913a82bb03d40ae431d8f5a1e1c61642f58f661482131c17d021e071455e425786f60cba006c00d04c5072614d81c9020645d2123c2cd04ad08ce0e1810f25560c72101c007281d07a602580f500e64d64437414f89d64ddc842823e80572b8c87d837f28bd004e01581e900de0a6411980130056385479f804104063614060885d11a6053c11bc48723b508ce01581e900563cfc7bf82371ede13141018d8500a208cc0098e1500de339c1aa8495235a11646388ecf0c6a14140de8a49053a3e047b081e1066e0d0c18c89cc846f004c0158cff1c2908ce0158246831312541f2414fa27a3dba037c2330057004c0378189046e00ac17a83eb0dca0e742408495116e44f402883551a063e541fd89570dda3e6c7d1814f09561a7434f8c9e87f7125445b913d1f2a23c4477885b20b6236c8b390630b9e3b5c15a8649235a129425586ca873b1b6c24a88b707390c161828d5c87d7125445b80a107bd0bd614c926e8057004c0378189046e0fec050802b07be01b41f582f4805708dc0378495227a004c0c483fb0056028402884c50d2e495c63890cb0a0a1d1c28b862f07fe01b41f584811e863b1c3768a491e96053c7a243ff86aa329473f8e630e42292474084eb15a10fee240926f092a44f402884c524ae31c48658747053a37bc7068e11066e07840b78bc8805700ac36d839d8dca3e82015c49511d202841eb8041098a432c1f9861d0182218442c888911b60e7401592e487e71b6c74242378312080c11b829907e908de10180131a7235f411b8d4700da0fae020848109a2081c97d80c0846f080c24080131a721b946c6818907e61a5c0208c8300de13441aa82cd14be1bb46c88a871aba4b5c6c4418980de004c101818904a208dc08086f11afe0b8c24084c500a2335c1aa913d092a46b47aa8c7112fe3b24282834314923d5a1f2c52702fa116c11880b2879f0cd42cf42378dca094405c818900de080c1aa86f11afe335c7ac8051227a12541a18c7124ae3d547ab850514923b2200ec01d046d0f3600e919a82d300740b44245803a0912124c01d04910f2e00e8a2a87930074a4143c1803a48fa1d2c01d22b10dce00e90e086bf007437d4335803a1dca198c01d26450c7600e926c85fb007436142dd803a493a161c01d20fd08d600e8234847f00742604131803a04c2111c01d044500ce00e80328277125445b406f8dca080c09d823f00de0f047bb406f847e0a7403742bd94da3e6211fd2c100de04ec24082210de20a8c9168f38827701bc0098e1d053a0622037c13b00de3ddc14c82208327216c4488bba80df04ec0098203032601bc14c83c080df4a2411f825100de0b0c3788f4d1d920af40dd88031ce90b0e03786f11e9a0af41b98e74857b00743788cd709920d54515858f0b224fd43768c2d1eb901be038847b09a210ec3788cd51e9a3d540e09349246e269442c885b10c6236c478877512ae168c330861f11da119c231869500de141a11fc04308f613446bf8d81020a1b849bd8a65273220ec3798d8f0a0a17e49ad88590c3a36446a382c309de36242fd8873066a362a0c9c13b0026387414c818980260af209dc013040604ec16e81891c26360c79e8f771ebe08fc0c98ecd0142188473c885910b6416c46d9063056a1204268806d20ba237452d85cf275e3de42ea86490d2e49ac7ba418985ba04ec009820305fa06246be8f3b1d8e02840dd833085fb)))) (q (q (ReplayFast.packedGroup 6 0x15a4220c4c9079616441f286310c6e309a20cd2231cf90f6621584191ea50f261128440855710cc5b441ff91ca05e208dc25f12621b0408d8868829f0fac0a7411b823602320bcc4ef03c6039425785de80d703d4155402b87920f64035802b03fe04242158f41085605e46c3435996261702015c06b07b233ac015845f03fe04241ac8425089e10ac25f8f4109ba10ac6c392d10b8112fe2158f8a884b1314402869709d64ddc28887db25fe4a821acc42b01a61dac70b41ff80d649641ec406b884a01ac1ac80dd053210ac768916710ba214c0ff4171885605c2212c3d900d60d6406e842b1da2459c4308889053213147a084952196187414e8ccd1ec50f661ac83d908563dc4215847d053a3d8c0e092370c560a647a043598aaa0f620ffcd8702e348ec7a0402b82e233ac26286a30056117c1ec8299084a0d64230880503fd0d662158e8d02f2353a0ffc42502e20f6414c86a3005610ac1ac8f63038233ac26280bd0d2e117c27782cd07964ba42bf80c310c2217442f888910a6425c23086b70f0a07fc2d98505013200549a181e105f20e5c7a0923b1ac219e4666446189de0b3434b9377098a3b1405c87b5019e00c629a89fb06ba0d2c018442582e20f6414c86a300560d6426291ad08563d8c0508e8d263e21844448e67199a187425f41718d4600ac215845f06b23d8c0e083d905320f8c050822502e2030c42e88d310a610ac02192372506366c033917087c710ac74d8a431d190f66215806b1ea50d66035829d01b905c67d981791b7503762158f5280d70f2421280b707c60d64262806b00da10ac23082a7235a339429388051ec611e47168171126621a442986ef211a37446ba83d9056e03746e6417182e2344c78e87b5056e03747e1446186b210941f1806b0856147423086cf045e01146b0446180da13742158d9b1dbe1184498451d80da137421584bf0c3a3d0413082a71ec624cc43388851122086415b820728d2227a212c06b0ada0f8c1ac84c5222a01b426e842b1262475443381bd10b64c7c76f91ad1b350f8e15283e300d50d6603583590ada10ac21292231ff5109603583590ada1094911842b1f660104117442580d60d641f1c56d08560a8c7b181c123a90d662b382a508563dc42158358879310ac7c4406b80d611e421288b70d4600ac21584850792353c1f18dca884b159c03540f388fa3dc2035c6a3005610ac03580f30792147403580f307921a8c015842b07c644546e543e3898a0f2c2bf869708560b7c88a8d9b263e21844448d9b0082169c13e84c5017a4b9430e88050d6e3584154878507da0f8c3d781bd21362ecc4098dd087931a8c015842b08be014424a84bf18e2187428b83c9098a1a5c27783cb1caa4ddc288877b259a4a9c2cf43bd8dde400a079c42b0d4600ac1de806b8d4600ac34b842b00d61314084813b0c720a8c35b8f630f0a03cc77e8dcb0376440a079c42b1ec61fcc28284c5038244540618d4f10be0f2c84b921e80d710ac7c4842b1cfa03cc22f84970d4600ac05e82df0856041415180ef1ec644540e08dbb246e01ac33a8b6b154e2e1a079c57508563dc434b84ef26ee0dcc039804f122602e4351802b017a10ac22f80430c1e4dec28282a31ec63b440be80f3056a0b3c1478425076e17041968327026a2ba40579387080a1b1a079c91309de02e43658d5d01e64c240574575885615a63778f908acf11f42158f708a3b44546a74419885644546c343c995223a321decf41245a3dc2106c42b1f921064106424998ee09221d7c59f0c321404019429381c22dea124c71b0b3e1c2432141118222043c2cf42438176043c019422f84c201b426e893110ce21a444288df25ca19dca47420d80da1374498889f10d2237c99b41e9a0da1b2a0a4d03f01c70cd412187be805700ac2b440cf81764a9c11f402b805610ac7c6402b845e15540154091885635047148265247600ec428888525324b9471f861d019d00ae04882a7099a0f2c02982490d2e13bc215845f1ec607a413e85a700562014317820d12264ddc288877b0fae252c358814901c6070c149941e81c71ac4153845f09de1a5c288894b099a0f2c3bd862f08563d8c02983f70b3e458c38f8111123e04fc03e89fb0d96038c5b483b116cd05266968c7d085a0dec0a483470a3908367b1869709de10cc07086b10a6a306c4ed83ae81c308347b1402b8856092404881e90b4e09f41538f63099a0f2c029869709de02e422f8497044a2dac0648bb507ee043c2ce802b12260f2489080e101ca02bc365402b88660ef48d5802a877b306461183bd176907a626683cb00a613bc43781e916124b1407a9401059e507c99f8566875f13341e5869709de02e49bb83af0a221ed4874456788f201cc21580b902fa4b6412c827b069a0e2c0fe85e10bce15dc0b08033040a159c2b5cfd10dea3ea22b3cf7106b341e47a04091849210ac7188e290856117c2b28e3f098a49646a0880500ce1214048861d06b115968a8907884930a942b6420da0e23d4a09cc20d00b202e44249387047a092409a813908490ede02c814b0dbe1092117c5670ada08bc15382a5099a0f2c2d2827d08563d8c34b85a7076e2a14494903f0e8611e419b856512b219242b580670ade40ec1cb85752476213c46d846709b216a41e083f68b53408c0df8efe8aeb) (ReplayFast.packedGroup 6 0x29ec212419fa572067a29bc4e7092211bc1a1419f833e0a7c11084f18d2e133405b914b0096139c03c8491214629ec67284258a8e168a0cfc697099a02dc8a5829f06aa139c110818d9556124423792a6808706340cf8425008633e47394425831a377a0cfc18d033e0bcc73c419f884a06341e9819f0b92132473c8e730b8239dc3f88aab252a01040da85050c3a0374731418d87a64ae40c6423788f229ec83b418d831a13c41e9819f0b9208dc2e0451d8202144211bc4c90d2e121c3808cff1e8a3cec0da821fa7b24d220c6c3d325720f4c0cf85c909e207ec22385c11c1a386c024862b090e1bc467b82371c1e235c46788d3053a222444a905911e6384408f8e2107ca1eb463b83a7040e0e4c604821f077e0632279c00720b913c627883d3033e172421284f30b821bc489e8f751e9e0a747af81b527b2223a279c5c11e8a3cf467b8589252a24647634425833e44f4709419f87a64ae4212819f09e5144603c935c89e739cc73f8e8100920c02278d2b907a510961e992b9033e39e41798424899f0134121448389ae297a230d29708ed10d60268482884b0f4c24984e708de29ec1aa84c519561fbc0b78425005218620cfc3d32572135c1aa83d3086a067c2308f430092121c37882371eaa234c37688f31f3213cc21487af0bf2124c4d94461833e0f4c273807908c238347a284870086183c4ab8ec711e2013442d849306b25014241d297048511860cf846104bf135c12f419f886a0bcc79e819f1ee50bce17983d2833f0f4c21a819f00820f4c26b82f31eea17ec232c20714be19dc342905285e7124c03c90a3098a1fc414e8551020246920cfc35509ce1a5c7098e1b05e6324c26287f108161194293819e886b0d541e984e70d2e10d46678f431c1a3d1479d85fb0382119479e848709064d22232c581098a1fc420585050b822fb42d74435886a118e024846319f23862231c04919f211860248e1b0603121c1808236886b135c1aa83d309ce1a5c21a826917e2102c7b98f5f0382384a21ac3d309ce124ca029297084a10d47b9442580f2124c851853f0a8e139c2378355098a01443f88cab0fde152c08b8425006510d67ba8e130bf6010460780be884b12441aa84e70d2e4ddc20581dd13b213c44f0440b898a033c55543e38aa2428a1e9c02b0793004c7be43af8082096c10f850522090dc634b914b09ce092435b879d05df0ebc2cf84fd18d10ae6285840a84f71bb4748425f890e18ac45d420d8de214e20b9c1df030225820a0c4d309ae3aa2096d43b07c903ce1038319008a05ca06ec3190be203a4096885c8133091413d40918992164c1e54031808a081c1c984430216118a015c091053e024414c8091053a00ac2158e17006202ec34b84c90b2608fc26783cb08563d8c04880dd01323a3402083e3018a2174429923b227a353a06ec593035a441ca3b910d255605041d1852d18ed026621580dd01e621640629155008202641e98d9a81e701b4215905b11b64b240f18ac901323b44062886111123d0418c8207199a085c333867f08cd037621581d710ba234c7b88d0d1e8100c62e0802b085600c406e8e170d2e132419880b909d610ac7b18ceb08be06d4212842b03ae21641f1842b01e622c20ebd399018a01047d940dd8d2e1324018833101721634275842b1ec6024406e81b503ae258411789cd05de0bec97489d507520eb44e840dd887638a46fb8de7008a042c1c9820708c90266020803f1dbd00c62158f63224e385c22f809119d61324215869701ba39f416684ef1d8a02841e5809926ee4ba4824820d0b7600c435b40dd885603747c54099859a13bc97484c9079602e434b846107ca1adc04285b70826026400a9040841b3d8c24b822507262f4206ec2b91292000c8e6409181220a9406e856c812300ac21584c9041a02442c983cb1cf908be26483370e961ecc2e6409188563d4c2158f4101ba08bc04882a7099210ac106822f01ba024434b80b706620f241e5859108be3d8c1d385110076097c28e81d100a62ad413e8435198a0dc487f8f2910a22214947443588be0e4c6778371090a10d228ec5c108be10ac11780dd041a024434b84c9016e0cc41e48f630a22019c01d83cb0afe10ec2218ed08a2313241e58591074e3d8c6458c891aea0dc41c9827d0b4e089421ac49718290f2621d8d4f1cde3abc08180670076162415390451ec6110c7334091885610ec7148d411c0e019c01d90ff10a2081c41b8091021637da117c20d01ba10ac117815d1cf908be215845f1c52159489e8e3e841b10ac7a980d301ba10ac22f822f041a09f42d3856d0396040c8ba83c8841b164c264842b227a2c342b681cb054e435c7b184350856117c7d983d1041912fe8439038886b10ac21a8049008a3bc221ac06d087610d49648867040e0adc41b9333020e4c2a21ac06d0876078c8558107086908be06984c908561a5c117827d0b4e12fc19880b701fe25a225fc42b045e169c13e80d303f6040c5ab8cf7097d08be26480dd08561a5c89e8511066202dc117451188563e2c06e913d0a220a9c215822f9c5208bc71f4511885644f47b18f71085608bc16dc2db1e3908be024822e895f17040d88ed0883306bc0da8ec287b318741f240dd87b200ac06e842b227a3dc206ec0dd085610641ec802b01ba31cc215853706e6)) (q (ReplayFast.packedGroup 6 0x234c2a192ff0c0e11348cf86fd0e4218741ff406b867e1bb47a54043804a01ac0218d8881e7139c0e240438086123413280dd17821bc4132848d00d6004c01280f304fa08dc7e940f380862f04132848d00d6004c12f8e9d24aa39a414e8e9701e64c7a12fc07f26863dcc14e9255091e33440f082f9176908762468842838b0b341e589f30bd24ba2035c025043a4ca410e804300260094035825f038a0bce0208c07018107162fd81c484bf0bcc273869726ee0d54102825f1b050bce12f80411b7a495414e8d651ece459c18c906885b70a3c6d9406b843a01ac16d40f3a0a203ca16dc0251a8d0876246804300820874127c4d309710876132848d008603740358013043a139c34b937706aa39e41028e80843b254c02140e98c3a03a20e2c041090501ae0218013004a01ac0e2821d0bf6093a10ec5810bf6134c020815d122a245c180885b11ea459c4ab8d83089e35520e2c06b0bf6134c0e2804280d7010c009802500d60874994424fa82e0ad402080c110c2222444a919509360c1c52f421d9b160b344f984e725d202e40208697067e17a40f885eb241e0d649e0885d08f2234c94186ed1b7d01ae0098cd90172010c27383550d2e1234132806b0c0208743788f5d049e254c3eb86c70ca2088426287b5094e053a127c24f040e1314829861d2065087e0db858310ed087605c84e706aa1a5c1668ec525d227cc3248651043a087c19f85e9241e3dea10fccd90172139c34b8f9f1eea123c3e8920f278205e4949406b8086004c012821f091a0104a0b82b5040e2bf452f806b10c1093e48e8fd4843f099424680b90082139c34b82cd25d227cc10f84c5241e15fc2f4829d1ece070448892070f0a002494686b6843f0b344f981e31d8a1924132848d008208747ba833f03e20d6442c885d20b2214c56c86ed000e4d94796421d84ca123402091b30c5647b446b88d9246e002403188891082215c0e0821d0d1226dc3fc4043808638620bcc4c5019e16748e4415d80fe0b349a1817913e502ae082860b16dd010e0218013004a07fc246826502ba09f4055821f046f04142478b6a843f1bc471740ab82ba1234055415d89ce1a5c166815d0d9a1bb470d87d71c4101ae24d91a2808701ac10f80430de23782021c265091a00ec26b806126ea00bc378820d109e010c71a421f804a01ac3788d3a80d707fc10f8bc11bca01ac7208061091a4234376884f1c8a416c4818480843f07fc00984e70d2e4ddc1aa821f091a08dc1028de8846f099401d84e70d2e4ddc1aa84d700c24dd43768851109e221482d80db056a08dc1028e5c846f1314240829d1ece32ac0798dfa843f07fc24681ff12ae23cc429803b04ca4dd46ef4205a7da123c00a801f068507fe0128d38838b01040c6c48d14bd05762c085fb09a60b34017848d00be255c9a1904103fe23ba06ec061240d01ae030802e8087416c8c78480805f41bc246824e804b00ac02180a1005e0094266806b00960574a0080f5054e3d8c06e92bb1f71037643782b523d6078c0d680f500964aec7978379201d00960178043014200947a080dd1ea50096012913d005e3dc2012c02f1e8200bc02181c5004a03769c98e16804b010c01780dd19b201cc27780b90d2e33ac7b884c500a21fc4248840b241e00940c68527084907160508f5281bb00bc0158f7c805f00bc02186f101423ce2017c043005e03d402592bb002500be0178cff01b902465f380ec80df11e44ab402f80de4ae4378802f008602841f08f54805f0374037809100861bc42d08041014217041ac8221005e1c1c2c1885f098a1fc484b915c831b014429b40dd80861bc40508e0e80df010c050806e8123010c04884ef0d2e004c06e92b90142118c11040aba0f2383a024ce8d1f860b6c7d4404387a602ac2e480431cfa3d042e0818d053e0a9c7a98f63227a09847b880490c56081c97282b70726067e9da8882831b010c1e980ab0b92385c0c68b8d035e0a7428e8ed0831b0f4c95c80431c2e06347b883d3015617242e08e7d043e3e2a0c6d13d0155037605d8079098a22f40c6920e8157010c1e98f8901ba3dc4055819f038a4ae434b80b7099a452c7a08f710c5639f47c581fb054e092467b83f701922ea20e2c043053e3d4c1e98f410c56139c03c82a71ec641e423c9405086a3b4425f8d0a833f010c14f8f5300963d041e98079046e41e2055c3d300863d0406e8f7100923e2473e8e17015617041ac81b710b2252495c8f8a81570f4c03c804301ba3dc47a0862b1c2e3e2457d8ed1099e0814087804d0d2e4c7c05588611ec622240e0817d075d02ae7a08f710c563e246758cef09ce01e405d8afb1da201340e2810f099e0c9494b84770d8e1b2c2a380aa81bb010c7a08ceb19de0f4c2738697098a1fc455584f10816141430e8e1705e60fdc0208f6301ba149c76840438086067c14f8400833f0f4c1e085c9008602dc1d2819f053e170415386f1090e3ce47ab8f4d2506233c469820d129223cc3d681ad03624eb476485f92751155624990a28783067c1e986970086133405b914b07824ae42438447053e07ec12486f11e723d5c3158cf70926302a1e0c19f0086133414f83c10de2121c7aa8f3925aa3d5a0cfc043053e067c89e8220833f0f4c0cf804289e31a5c26680b72296012c273818d0a6e13c229cd0a3084b) (q (ReplayFast.packedGroup 6 0x2dda055c025002e361c00b8f8900c60094004827d002e169c15484c511723e2c0fa80ab0bfa3e420fac0410182218444486970f5e079e35b861d165d077e54b86b6832b08147f1412d80c633ac06e4063804a002413e80170b4e027c7e88dbb15fa218442c889520b6018c74d806580c24182031c017004a36ec7e88afd10ba214c43088951112228468f8d2300821a8ca0b82b5077a0ba4377820725ca465410b828b0c5245c434a8367075a0fc40318065116a3d8c4a887af0f2604145bb4009802e002470b411fa7560794433887901e7467492a8df68013005c01280091b0d037624780f28013005c04f80091ee20994675802501fa037423c8a7b01e6495414e81df02de2d0c13f838b0d022d42079c4c509ce1a5c9bb80bb019e483c35b845908aa00543a1847301d3194483340dd8082030442e885304ca4dd473e400989ce1a5c9bb8ceb002e02e476282cd0ca227cc9748413001211e49e085eb02ce07f47b88179241d002600b80dd09ce0b3497489f30826078c762865100fe4d0c05c8265043e00247fd84c501e5037627382cd25d227cc2098ec50ca201fc9a180b901d20026132804101822174429908d0012414c30e80dc81d30b344f980f303e2131479440dd853a1a5c9bb8ceb1ec63b4c7b884c5241e021435b87a705f2205483381dd072d027e00b8e1712a600946c380178026027c00b8e0c80870f2c2c8858f038900a601e8a3c802f010c04f8025002e00a43788d92805317240128d6b190a0d5414e806b1b2a35240da80291b2e067c6cf93d9018500a6012835500d635242e48d6b053a36540da8487269248dc42c861d129200a46cf4017813e010c00b80dd09ce1a5c9bb86f11f4e0d5412740df8de23e9a06ec043013e005c24681e6802f139c34b937706aa01ac57e885910b6416c47880dd033e037c6ab82b50d9619440fa80170f9d037e24683551d1e047c5438e9081bb03741aa806b0b923a2c78d8d5727560ad40388fb681bb0d54035829d091a172457e823710ba216c7368e8911a623c40da8b07025a18747488029023e3a3a04fc0250056027c06e80df0de2369a06fc025013e00ac06e8d3f00860a746da820701be11e4112844f0a3e357c07493a681bf0a746da83550082321c06f8ca114be33fc6a98a871b71037e2648697058635cc14782b50dda12046e44007832a001c06f41f589ce132434b923323ee18d4895419f853a1a5c1d2858d005201c401386350c5e50bc12940dd813e07fc17980430b92139c04f8355004a07d410d80ff245a067c06e83a50b1a25fc13d82a906b61ee41d280270b1a132434b802908a618d431785cd0a120f54969419f8b92139c0cf825f0f72134c02084c906aa1a5c9bb86b70182297c42c85f90bfe09ec31a862f096e44ac4a481ad0b9509ee3788da484bf01042e484e706aa1a5c060885904be4ddc127ca870419086e0fa80410086139c04f8355004a0a7467f824f0436134c273869726ee0a742e483550182297c42c85ff04be09ec25b894924aa32fa13dca871af5097e6a68d7127a636ca127c4e70d2e4ddc2e483a50b1a00a40388027056a50bc12786350c5e094e28487a325a5093e16d8d7084371a5c9bb83551b7a1bb45438dd483eb010c2e4809f09920d5401280b919b20f2c03583a50b22163c06e81f509a60d543788da525420f948a98f5d1ab217fc28641f580860d5403581e789921a5c38082a8833f1bc46b640dd8de236b204fc013091a067c26980430b92037401d802527aa07d40f3827d01fe027c5b5848f0435079e0fa93d5033e010c06e84e70d2e4ddc14e82df09a6172401d83550d72099410d8a87049e047c47888f310f22214448885326ea41bc6478c8d1bc63774004800700c601942c48393032a079c10b828b062a42a2127cdeb28ca382a10dcde528ca38120fac04319b20d5426483cb0b22163c0e280dd27aa384a0cfc48d03ea0374021802527aa067c13e80ff013e25a41d28e350da237a20cfc03b06aa0a741278265033e135c030803b26ea2144427888520b6036c15a80711ece081c10b92dd063218748a98dfa833f17246f48de31bba00a403882070726187415a819f0435093e1aa8de51c82099401482070c3a4b720fac0dd008613241aa80b919b20f2c03583a50b22163c71a8ab9038a390206ec01300860374246826502fe0f6410641c5a542176a06ec35500d6123467f826501ba09940bf86ed0c3a0f942ed8ea282ff47f49034071874a009c273869726ee132497486cb0fb6194417a850880530e94014802709ce1a5c9bb84c90d6e1ecc3d191e90a1101ae273869726ee132405c807f1d8a0b341e593430ca227cc2c7835f223247dc4e2873b05f618244194043804a010c6be806b00863d0a035c0431c1a004c01b806b09a617ec0c6406b808601ac03884e70d2e4ddc1aa82051e7901c60218f4480d7010c0358489006e093c0bf8071046e329c0e2827a80e3122430780711a2e4e6c747417f86aa00940ae9417059e485c03f84890c1e139c378937b1db614142a181f50dda11dc12981051eba05fc2688cf482bb1bc47d6406b891200dc021806b1e8a134c2fd858112ae23c447788f311a22394429844d02ba521c739406b808601ac739823780c212249138679240d071627387d70a061944244860f1cca00dc1aa8afd10ba) (ReplayFast.packedGroup 6 0x9414f85a704fa148c25e80e10866304c3778f34805f009400b8d8701ae005c7a08009099a01ac012802f00ae020c03180c724aa00ba042c10301c20aaa041c06b00c600bc92a807f001233cc00b80250b4e09f4041808503b60fdc04f408380fe002402b80b7099a020a04fc0e108662eca035c06300d600bc675869709ce002443880b7099a0374919402f80c600ba038c06109c24dd443280da805f005c012802e80d7002405b84cd2466166c2ce8017004a018c03f8cd9005e33cc247927a805f169c017848b1ee100be103856b20f23dc200bc013002e002414f86f11e71005e0048025002e0a7c99440178012005c3ad8009053e08340048017053e0f9430e802e802f002415380170025006e3c083a2802f00241aa8017053e027a00bc017004a006c6be401780363d0c00d800900d60a7c24680710de2005a06ed2a72341005e7a68fad1db606fc3468505002d01c692a806b80363d0c004801b053e02dc26692330afe01ac06f815d0bf61bc47a680711db501ae0358009004a006c24684210ed639cc7a281ad07b61702035c009003602dc26692330afe01ac79e8f3b1e8a3b1c2fd8071837e0c0a035c009016e1334919835500a601ac03840d7854e002200dc009054e004c031801b0de200946bf40ab9296513c1d1406b838601aa00dc00900c602ac00d8355041a139c34b9377016e1334919859507d612043eb86c719221944169872108061e9c415873b207d0226444886d0111020e919848f09ce14e200dc02500121334031801b0156020c02b9255018f040c2224083810602ac00d8063001202dc266923309ce009434b810303b609f4124903f01c61e9c19b80d704ca256c5c740838156006c0318009004a014c08180b7099a48cc273869704fa092481f8335018e020c0f4846d04ca3d92055c0ab117202ac06e8009016e1334919801b00fe015c06384e70ef61a5c64886190b4605a4072c48f2781037692a80aa818f139c17740ab804a018c004801b04fa0d54055809f016e133491984e70d2e0924038903f019a0cd486380c70b3e1c2427e84f9066e4f0423c80d704ca2d9c5b68b65024e0ecc20e90791dd5035e5a28b4d042a2d0a055c00900a6006c031835500e2027e1068085801202dc26684e70d2e1f5c2818651029e1e9c81f873b19b901c603f80b7099a48cc273869704920dc40a4406b99b201fc273806b20ce4864682855b0a9a2b8a035c59d0b320444029922f027e4a5c6fa401b80c60d5400d861d01ba00be17b8220803700241aa806301ba00bc273869726ee02dc2669233207e01ac34b8009207e06b405b84cd2466018c1aa801a805f139c34b9377001202dc26692330b32061403186a306aa009401780710c3a446c35880850ca2419c391873b0e921d1c87d82f704ca458c04f80c9033606745ba8b5716ce0dec40083f90731027e1328baf0de23d3418c8ee4810b139c05b89f70d8e07a4042834b18d229ec2a98559085a20ca038c02f0012139c34b9377016e1334919806306aa40fc035c06b00e2419a035c4e70ca2186c10781e8805f002405b84cd2466018c1aa869700d600bc358801b803601c63d3820c8037139c9bb859d0f7e419c48986510c36241c365802d0036068c07280d0805f002405b84cd24661a5c031903f0c3a0bdc01786f11fa500be246802e80d703240cd8942805f166430e82f7007601ac4ab88f1110a0994464802e80d71bc47ea4063853e002200bc48f1515002600b8f41002e00ac0048f7c8087419c9194009802e009404f800900c6325c6a08c9b1c7e00ec132806b053a09f471880431bce03fc030896912d60e941438e511bee138408d4043802e010a035c017004a018c6a0807104ca00ec004809f1c7e005c6f38f63004a0aa42e48e071936350464b819f1ca20e4c0f284e101ae4e7c0858479124a37da021cc9b192e132402140638012005c0128063053a169c13e806b00e203fc14e84e70d2e21c467589691e4a163c2c887b909921a5c95086b680e300240358ceb09920f2c2c7859119b20712035c09f002e3dc2031c063055101962e48cc3198a0712031c063002e3d8c00485c909ce009434b8ceb26ee01940cf806b008209946a78d751b9a06d454d406b804a005c00485c91ec6018c032807100d635d2038cf63008206d4062886111124b9430e85da80d70104737806b111221544309375018a11e4492841880d7081c97282170c3a0c648a98ec280cb33ac0048063002e3d8c2e4809f004a36ec7948e9b036a081c0eb885920be252415a80711ff9018e00482a919d601aa004c09f002e009400485a704fa018c64b8d411c9e326c71f80651bce03fc0558e07023e081472840ab8d2e139c4b4920f098a326c64b80e880cb0094004801700c6027c71f82a9020a38c44a181e300ca381c2628e4f1a821a5c3778e570f5e1adc30e8b2f110641640794065992e0372031c025001209f400b85a70d2e010403184c5015603fc09681f500ca372c6ba81b716262d0c43083ed1112077a032c04100ca3ab47f08207056e417c0604065898a01040a98afd10c2216444a905b00ca03fc0db8b430d2e2bf44308889032901960328e6e832b0fb40f3415399a6346c74a8f2100c2054c0ca40e9819e2dc434b856f0d6e198439c80e916e507d600482a881f30eb41d88b6501f2))))) (q (q (q (ReplayFast.packedGroup 6 0x28c02180cd015602940c08085246601640548377006601fc0f48b45168e11b409e80e3169502a6280836d022d02960358017001208c411c86b125b618dc273869726ee1acc30e86390146010c06680ab014a10cc1348058814b0464055869709ce002496d80170c6e4ddc35986a30c3a18e40518043019a1ac411c823104261fac1348b4516a62d0c5a383690e620c841da876d0645010e05d804281470d548cb8c971912122c9134085817605ca00bc085014a005c05180c9015205bc0f08b4b0cee2d32064c08500f2002402780a3235d016639480591e9902960518009014a0216051801700d6139c004869702de07840648b4d010a270c041838b014f19d45a840a5809e2792051c0a7002e02ac03c80a52146157405181e102de19c2064d0f906aa465c64b8c891962420469840a7819201ac055810100f2029c85184e7280a002413a869706e6031c9af40e380c63d8a06fcba5009103760b1803281af2f745ed87ed17b10356406881318a9032600480ab009e01e406440c789ce031c90540cd9296513c85f40c9892602c2055c06b0209027e04f8c6f101e314a04fc809100e2004628407197d251e45eb40598daa2f145e683b1178d00be2cb92d2805b07bc168401d8eb2226a00bc0170a22005c03c806b0d2e139c00e80c705a2040200ec0170a22002402c84e70d2e4ddc00b8079003a09b413a80a72146151c1b18ebf1c76153c15f401d960a005e01784e70d2e01ac00492db00e2005c00e832d026a0774063937727fa0e7c055401d801201640358017138608f4016925100e200bc96d84e7013e052c00e85710aba428a04fc1dd0d2e031c9bb809f0d9a10249fe8cc90e864e0204fc6970fb2252c3ee8cc904ba4e0200ec06b002e1a5c27380c7241603fc4e1856f0d0619e45cb401780d600bc00b81dd001201c4273869726ee0c9c922813501760072038c35300e101962358576802f002402c802f09ce1a5c9bb806b020a077405d810f06ee01c400b894300ca0276926814a80cb0774087805901760ddc96d84e705a64ba44a5840519921d0c9c14017801201ac01781dd021e016405d837700e2139c34b9377249a139c34b802f03ba02ec004806b021e01641bb807126ee0edc032801680e30d1c140830e80cb2a9c92891a6802f139c004802f03ba01ac087805901760ddc03282d325d21a5c0f49377076e005c6ce82010bca17ac111846d0af5005e0ee819900d60b4c05d819b2466139c34b93770d6a005ca1284812211005e082838f002e062c10682931ec50196273869726ee002401781dd021e016405d8377076e066c919819900d64b6c03f9161234e2ba400483b703ba043c05d85290a321c841118697071e1ad42da9424805f139c34b806b00e2031c905851d00d601c44e1869709ce031c004802f065a4ddc96d810500ca043c04e4065820a0c2c032809d84d2021604e8b4c80e300240178071045a2c12038c69709ce01ac017830b00120c9c041810500e1020e6ce8085050101c6004802f064e0c2c273869726ee01c4086810f06c609a432a8b5e80e30c9c185924500b208a4121803304d22582017c02f0d2e139c04f402f8012139c34b9377005e0164038826d04ea020c1b1831128e1020e03c808280e3016494d823d005a082c0a2817b248d00be273869726ee0024017806b224601c2017c059253600ba04fc0c706920d5c004806b013e01e4168851c818f104c20786cc813f01641409251047a00b491c814502aa0f8a042d04b0729020e086854702ea03540b540718012016408c806b04260414038826905b2043c0a28377216501c65a28b4d16921cd41b3832113f224e43308b4f0caa2a9c5a8880f23cd00be11e802d041600ba035c2990011019683381a480c712342438db280930e5c3418278805f49340a2402b89a60c7a012d32714ea2c2c4008c56802f2be492290a28013005c0158f7d00120a9c00b80251b0e005c7b18009005e0a7c34b8cc1016e0e94031806b009200bc34b84e700120a7c031806b016e13349198cc110e201c400b8f630b1e1644042808308f249ec03281b119610216017869709ce002414f806300d6009405b84cd24663304438807106de005c042407197fa0bc2035c00900ae005c7b18025005e0a7c2d3827d016e1334919858f0b221a5c6608cd922c20bc4950836f07ca2a1407084330b7214ac19b90c880c7005c0128009005e0a7c34b8cc1016e0e94266923300c60dbc03585a71f523ecc7468fc3007a122c15b807080d73d8c03580c70106027c0d8848b1de1027e2458f288107020c04f81b10da2399a063c1ad084101ae0358084813f3c843688e6e810b3d8c2d3827d020602145a18b670f5a03e41bd825716d101ae0e8842080c7005c7a08009016e13349198697005e33041b780171ec6009414f85a704fa3dc4031870b0e3a330c321862b0726305a031c063091601aa041cee703623c82035c0171ec6002434b802f198212bc00480b7005e0e9434b8cc1013e005c012829f0b4e09f4041806a813f01fc27380b70192033407780ed01220f340b38ce30421020e00b8025001200bc14f85a704fa133404f8cd900fe1eb488f84bd0a9a3412035c07f016e29ec90c93c1176a08440b180cd0065018e0048017053e3d4c017800903a202dc26692330d2e33041b780171ec6) (ReplayFast.packedGroup 6 0x45243e7848f0bb600d402e83fd031a3da411d81bb10ba214c126909f107908ee36d8e5e831b062c11d85f90c12063412441bba2aa4c7c0dd8ee2849b1b6c75b42498db61aba118c18b0492123c45b8231049a018457e885d10a61b6c217424d8db63aca125c6db1f2d092681a8e591d6200dc4b7423b8c5e18d428f84c505ce4c849504239a2be12c4239423599ee1b22119c52d25ed08c636d8e5a845b0024960422b8e824592114c1411251067e247819e844f131434d91bd098100ae015821284470fa49d5421384820024171402b8056084a110c6e50012363210fc6330c760542109c6db0425086e26b804108c9084e10983f4842b1b946a142138012363a107cda1041b1a4c5ae420588de05020b0c48f02c100ae36d802a8283131431a8140803f123c8c384e900fe27cc5c282c503c205bc8e2801e83ff07f41ab865880370e8c3bf801a83b3123c2904085898a123c04241c78ec609fa0a0d225019d00ae0e3802b0282004c37281d903fd05868c3807f0172131c02b829701ee2a2c068929702c2250a0ffce1f03eb0a7c7d041d99f4222e492a8f9d1dba3b620a0c1c700561b94004801300fe241470e801300120b3457e806f11723e6a037c5fb09a6216442d88e511e201bc0a04119898e0cd451180ffa1862a12015c02b038d0216272846f0109023e10e8fbc805703fc07e86e503d201840158fa11c3e004c2479255116e3b647a490a122cd00ae0048e1d19fa3404009848f091a023c70e80370026018426b85a1023206f4a1b802b20ba2d2c2fc8f9b03c6510c0ec40ff99d607d43728205002607fc07f8fa083ff07fc0094205898e06cc085801303d22fcc1028fa11a1202147ce42058012340c7cd8201891e2a2c49484c7016e46141f5927483eb33ac37285c103ea004c0ff8fa10ed63b620ffc4c7001232ac76b41f580260a6c26381f51f423dac68481bf010a123c7ce8a8b091a0dd20fac29b098e00247b48d03037e123c4948a8b0a0a1d1c28b848d0d1a0b747cd41e99d06002474241e78b3208ca0f2c4e900fe151c2a1809083bf12a4945418f8366063a0ebc0f7281a004a0e8c0411889071e36d8f7902a700241754131805a054a07ac78f0c5a4b2c07a88d7094246c207ac90f259501ce27680730172133407a92a92586438ca00844905aa439c888824d026107162cc925c8363444c8e641a5885639220b0c1610065001e2c481e5000d062e269818a82530c640dd8128834710ac80e8efb1f7e127c8104003836e3be400184f2833f11c4a0480dc833b10ec26e924083331e3c18c8c3e832b130c6b793b2832712ec07190b48317135c75a41558576138c3498193126a219c0aa41858f9e3f720aec1c702b9060603c855482f745c435541758bb2444a0b9d113119d05ae3ab847482d312149a64165a7a6216458d415da2ae4aac939820082b72e9c0b241558002420a0a9d24d0879005e2be80170af5053e0df82b8802f13dc00b4149885640620a3c5fb1f2905069e085dd13e5048e07a8122827f01e427d84f7177e00ca09ec5810d1e09bc005943c826b1e844d941339f820c6477e412d8382426412541278e1218fa091c495125246248ba8057016e01cc86e91e3046241d49ac824502c2456a03bc9fb02b601da08fc0790aa2058c11a93f28237176c84e9186822f070c087931882231f0c85e863b08b9043602b87cf002503fe92a8ed880b3148c02c40f99a5e250a079c6ed00121b647c740e989122992044c3190b12110c1c981b121d621fc044887a8037006c85f80bb047d038e30392f281ab33649ca40cd89d613d2064c6090639020e38f8082818f164428340b18eb2051a055c4c921ad00be1a9802e81530ea4091408f806e023a042c2052115020e38883dc80d710e48c9405999b223ea017c35d0265009e0a0901109c23a9200fc65d0cee5222004c00907a5005e0b485488013002495c801e801333ac02c806b003e01e400b84e700121a5c013844118ce0a9415181010109009e4e08008803f005c04184c905ea02a400b8083074a002467580ab09ce007c00e80270b924b6c34b8509005e27f457b40ab89ce005c04183a5003e0074013800925b61ecc3d18508810733ac004801701560a6496d84e70d2e02c422083e526ee319c0418103054618dc895842d1e4a0e1c4c940b1801202ac14c89c0815733ac02cc06b002e1724264800925b6139c34b80a900b202ac88c80b9016e433c08090c712ca25dca2c85c1067607941b240ab802e02a403586970156132435b40ab8012172402c84c925b618dc8958f25079602dc867810112ca265c4bd833b077608e44b940a98546002202cc4e70d2e4dda021c04300b215e2052c4e700f200742498a7b1409005e00482a3002d028e40380d480b329b429d401780120a9400b4043857a3e4200bc4e70012010c027801700b201e44f2855d092611c202cc01700b2010c0b781e109262d443408b4a802f139c0218079003a002400b806b0d2e040405c8373018e029453d92870145029624980428147139c03c801d009e02c4851822702d24992042c04f085a31f48764059802e010c00482311609010e02c84e70d2e4ddc00480170c6e18e430e92db0d66028c02181dc8107270c1c1808280b3139c34b93770012005c31b86390c3a01ac96d8231045608e411d86b30d62)) (q (ReplayFast.packedGroup 6 0x248204ac58907261a4c0924089805235fa015c0b70386507c254812e8053084c00f80290236022401540198996164c0e592b70032172a044c013053e03dc99882b5053613a418d9411208a0a5c01e8489087201642e080890dae5172044cf471ed23b5c0448f9a80b303dc99882c500fe132c05c82fc8057046c014801f19d6016404a8009005603a436d86ed1f4903a60048153091205642fc80e8812b004c004806599b205e202cc11b0052007c67581e50026336403f84e90dca061402c8f9b1c3a3b5c36d8fa1059a43344f981e3221e17040f588af084609c414a8f9b1dae134c2448f6927ae35144d2923714b62174282861d0bf217fc42986791f4602543b1816d00ca256202cc6e5030a3e6c02c85c10b121b6c7d082cd13e6078c14a85c11c3a525c2598b270321079608d8029003e079401e81f9002601fc14a8ca90dca170470e8ed71ed24f5c14781f527c107e601e8b010b82004c14a86e51c3a3da42599399051e07d64308859056a225482c89f303c62b6a0f2c01f030b1b9470e89531e8d046e0c2829f07be061414f8185003e0a5c372811a83af416c11a4185803e12240428b2b001208dc1f940858dca3874015c00911d100a6015802903ae02120a9c4d509a63e72098c07f1286079404884770c820f3208bc07f09d2250c048816708c20f32014c0850d7200a4047c6e503d100a60478085001200ac00f848909ae018437281170052442c9cb81e3056a04c41828ed7087e3e6a08bc00902a6014c03084891f36088c4ab85c111e2045c47941538012018426b80130a8600a488581e3202a04c63768fa282370d047a3408f8462021601586e50db607d2015c01f19d600ac0428231011e12240048b2b0dca004c03f8cd90c1e0b3401e84471dae3e6c4aa806f29164d241ac90cd026251ea047c013003e00ac04282310912002459582cd0dca00f422389f303c607c4a398359246e216482c85c1291645a414a9496810b0694015c02b0dca007c24488e904964a7436d8013010a023c14e8cc6811f4d2442d88f112ae3e72042c085007a0d6442e88d3011e0a8c8d98f48811f122401e835910ba234c047844c821b0e4c24c408f86b22174429885920b217047b5820322e1021603f8ca880571b9400f86db11d208dc0f4401f803e02146d2808f00ae00ac6d5842b0f9e369a047c01f010a046c00f8085021a10ac6d38da50056023c6d5410d821a021400f811b80121b946d7410d803e02142158da71b4a00ac6d58db119da007c0428d4b09ae34ec1068d92810b007c7a7811b021a021208dc01f010a046c0a98009085607fa0a9cced00120ab208dc0850236007c047842b02a5023e04794168237007c08d808503f2002421580570dca06120ffc6e51fb907e6215875b02a71b6c7ef411b803e021408d8e75001210ac3728fdd19da002471b8061043a3eba08dc01f0481021600f802b010a00243728fea810b00ac00f86db1fd900960fc8084803f007c6c18013003e00ac01280570f9e3622012c01f0442009204dc89520b22b6a012cceb0056007c6c48153004a351c05c84e919b2046a012c4c3091e147c2ed91ff2272351c8c393c10a8e023c8e2861122be43044f9834b06ae026c94281fd0b26293c92f8431004a376c36b8dd882a733ac00f802b1b12135c3728153091e1f3c89c801502d607fc5438c7e83ff083c6eb415398f2350c5438248803f004c0a98009003e00ac0ff82ea843f473c06d41ff80ae1b943e780091f2906ee02b84c709ce123c0ec892908de087a0a9c013003e054c0b0833882a7004c00f802b037639e414b806102a507e60e58593115e132c27285430c0626d475c8aed255e1df2042c4cb016e13942a1858d06b62bdc042823f1476104c65c81f906ba33a20ddc0570f9e092a0a9cf790dfe3cf200fc01f02a6007c0ff81bb0056004c004848f243208e43728f950986147c2ed9139250a293c1584239891e4f042a38533059a27cc0f184ef00fe11cc45c800903fa0d243728f950a3e176c8a491390306457c2be85f91f36170476b84d3141507fe00f81530376007c015801304620024247913907be1b9424681fe846300241c641ff80c200245dc92068377007c0d2c00924dd06362938b36803f007c12a4179899213a405c858d083e08fc34c86030a86289c9f38ab0810b180ca09401f8026021405c802b19d613a466c801f0dca046c8a487cf091e176c28f808f00ba461c8af89f3238a0d2ca24857d0c1208e208dc7cf091e176c28f83fd0c6a508a047c48f0235007e67586e51172336470c8f95098a32d4274807f0172123c8c393c10a8e14fc113920f003e05e4102865308aa108c8d3854b0692106c021848d006e297a00fc0b909d2123c66c93c10a7e089c9078547230e495c14e871b03fe007a042c02b010a0694047842b0375023e030842b0dca063436d901f228a023a0c6c42b00c23934725914526ce43d47134085805606348ff823119d61b6c0429034846308c48ff86d71d6508c68ff8231051a3e5a118d1ff1c3106360c6801283771b6c75541a5834a10ac80d8ea703760a3480c41bb88563a9c80d89eb05323eea0c6c02b19d61b940c681bb09860a7428f87cf091e176c89c8015046208e20b5c75902d508e636d853084631ec4304925f04722e520ddc29d0db640d20c6c2310a3e) (q (ReplayFast.packedGroup 6 0x4e20a8c70d02a104ae007825e808333dc104400d8be2218442e888910da04ac422800d008104a6a1381f8808301040944283881a07120aec35d0cb24dca099c59302b9001e00381328503001c2d340e1800e038213fc00707ed09ee0038aa284f3001c5c64275800e441a138c0071da509be0038f3484db001c8154269800e34ca12fc0071ec509760038e5284af001c7c74255800e3502129c0071c2d09460038e06849f001c72b424d800e34d2125c00719dd09260038dce8483001c7e2423b800e404a11cc007205108de003902c846b001c7c64231800e3c02111c0071fc908860038fd0843b001c7f3421b800e393a10ac0072049084e0039026841f001c811420d800e3942104c0071f15080e0038ffe83ff001c7fd41f9800e3dc20fac0071de107a60038f0283cb001c6b041bf800e37da0d2c0071da1068e0038ee68327001c8174191800e3e420c5c0071f1106160038f3282f3001c798416b800e35d20b3c0071de905660038fb882ab001c7234153800e403a0a4c0071fb5051e0039016827f001c6e5412f800e361a092c0071f65048e0038fc2823f001c7d4411b800e3f2207ac0071e81039e0038fc08137001c76f4095800e38a2047c0071f8d02160038e3e8103001c64d4029800e39f2009cf53000f1b6c003801301420252009c6db011e1bc400980e7010200247ad40138052121c040800901a6039c00380130926026c05e810105ae500a014c08501020a6404d802902aa3d3a04dc0d301ce03d404d810081eb001c0738013092602140698081001200a41528e1305820b5c2438b7881cf021414c80808137020415280858136021467f808100120f5a04dc08509ae020400480291ef2083479e40858102021414f86db012b020400482b281031bc400380e722520b8c68382e3000e020404d926e81030b8c04082e3000e49bc07d86e51ed2039c014800700263d1c2498511086e51041848ed7090e0252073c6e500523dda071d0af059620c2061c1930f5620ba048c4cb0b260242058c50b037e03d204dc0fb145a004a04ac319187102460e585ca80cb139c562865100f212440b590a300a202dc2638929151618ec09f80b102a20242014c065045a00a2048cce5023d01960148009000e02843728e83012a0a5401480090dca025400380130142124403280bd00f2492413990a309ce02442d0805128f6030c42d88f125721be458285571f3607840a389570d022fea04ac007002600a403280910b421b940048f4725723e6c0a3821a81231b940148009000e44f47ca40898fb24762037c54700dd0196014800900ca020614d926e80df25140524065800e1254037829704e600a403280511c32004c27392b903024fcc58286f90aae08240b781e10cf901be032800719d600a4004805100de131c1ce80fb092a33948c489290612212c306815721860204161870f151a18447b4807527c605245d5804317221e340d14081800e12544948ce5109603ec1849189098e0e74675802900120144306815721860b0c3878a8d0c2201d49f18bab0086020478f8bde810310ac5c88ff10f16068a037c1a50051019689e80068053001c89e802880c7028409140298026094400380a10052062c372806300ca3e5473f8f9723ba01ba032c06500c700a400380a10dca018c36d81e91f423e748ee85fb0101018e003806311d1020610d8f4880df08347a14065800e3864031c49101f624a456f8a8a80534ae400340258b2a038a003c0290112001c14d802480530b7c01492c080b30a94073402980b200240148d8e80b31b8402c82a7000d016601480091b1e1b8401240298de200a200fc1f11285001e03780890052007c2158007004a132c14b80631b6a3664073829f1abe3714316805880c700a4110806f004a02240038029003e018c6db829f0dae3da2031c063052e039c14f806480b3016409b88890f0a235c9b191be80cb363c6a38d7d1aaa36348b7898d00b1018e07b84e9063501663168ccc804b054c014801f001234e45018d8c800f00a4110801f005202240378063000e009400940079b02170402c8d471b1e001c6c5402599d6007c014808900de018c0128059885610e407b8bcf052e411402c9411120a35cc6cc8d5f00be00c202cc0f7208a0a5c5e7842b00b201946b98dc71b8636641418d5e80cb03dc8228297179e13a403f89430122059c9e08479053e049202cc0590025018e0448029003e018c097801f0052018c69c8d47284e363a031c42b011200a400f843900ca002404d80631ae634fc6e18db51942128c6e240638012111c04a80630101025669c82cd13e6078c00484870129026e004842b013634fc6e28dc121dd026e166800900fe27cc0f190650102085404ac11b269243bc4308859013635da040d47d1a79019600f802900ca34e46c78d810b82362c08d84d5012901960378029003e33ac00980651a72056487784790101056636d8dd680df00a4110806f011200a46c7829f192901be0148d89011200a400f815300de04be69c80091a0d01be6c082cd1a7204bc0e0806e82a700a41f7412f801234e46c680131f9a43ba037cd390026362c0379348800f0e4c0034125824a35dc36b8d78824b049436b8410824b374c6d08d670506375a003c58909a61a4c16082e110d62204003411b836a1702074c68f2226) (ReplayFast.packedGroup 6 0x24d4009800b056a01bc85780d907361f6410f40278412002411a858109c2003e21d81b0800b002400e80d3000a011c2938253098e46246558027009e019412f85c1046a003c0c54065898e0a6c08181ce809f07247164047800a00740698047010e094c02781a50412062c032818f0b81019605b84c700ae07642478a8b0a4a139c2378ceb21a6062c0048235034a07240dd815120ce097c07a828b217a19443c78319187619ac621404f804e06941e482090316013c98885c0809f002411a818b003a021c06981c904be1e3c2c0843b034a00e40308009046a444c074884f22e1011e023812f001200745468253098e01948c54047825e0014129804700120f240098209046a161c0c54047803a125449484c700a200246758297053603ec12f8157218601dc387807527c602140234005803a034c89e804f2292009c0028253208a050c081804122160a5c434885302e20f22002c5a104aa00140409044809f007428f84c3227a0024069825300ae02c40fd804101ba040c052804f0542031c12f83a716b20e4c2e040dd825e0a6c12f85c1034a0d4410440b18a3e44f402b914303921d3c8e092b70e82182408187bd052e4302015cb531ac62d3200ec1f90056007405880090492034c2458b2b04ce088a058c02b003a24dc0974053801208d200ec01d0056014c058851101a602f408040b180a6007458282f90a21014e0fc83c90056002402940ada49605dc5fc4053a71608d2018c5450061009e06984dd004d012e0bc80e70c5a012a015c1f9001200ac9604045a89a2ef427f402b8056094c022823500a600744dd85c10316411c46b88cf112a4164056825f04fe043400740ad86820a8407a4053803a014c67581c3021e4c3c0f181f303da02c413480ad068208ec120854318d249348a740b1803a4c3c0f180b101a30f242a183fb057502c608781c300a602b6030847f12ba4b22022c2530056011411a812f003a26ec95c829b04be17040c5819d0791012e1c98290808b00ac129801d025e16640e192ab021e06a427592b9073a0a6c25583a312961c54a22402b801200ac12980450412012c11a4045803a034c0a18439041208d4022818a814b09f41408b568097411c0eb88ce80570024025825300564b0204cc37d013100ae015812e810b084c14982148057034c00e80fb00560a6c12f8209046a1704155818a8097007402590452582020607d812e8097034c00e8523010a07ec0208255041a0944960825d003a012c0408155160a124c1398e2b056d020621c8df8809726a4040825d08f22bc40aa8a8d030214fc2a3804b0dc6093a042c1430266095200ec009003901a6a1f8858803b07e400e8234808b13842c08173208d007602289370039011600e85ef0089013e06981030996034c06892b703aa01040fd942501c22d6a022c01d0026094c245829701ea29e414d825e803b007409740318fae13ac3668c91058e42bc3b19132803b07e4018801d046a4e2c1e44031a58200740188045009e08d40348167014a026a034c625010a0a6c12f80690162342c0ac83d1119e1b8c46d811b0c0e4f3a052c47d06190216312829b04be01a4058878f024616040a7406982a611f40ff40478c16010c5c840458062007414b825d037e055410d804709ba1a3c022820d22a21894226806b119e094446d86e3275e093c29983fa808b055444c88cf22a2475a018c439003a011412e8231047603ec14b93fb053601b41208031030901160d2801d05aa011c67584370c4a01a402284eb0b1a180c576804f09960b4c14d83eb0d161a7412f8a2714d21e14856813707a1013e04a815522a20c32022c62501a6094c07d93fb03f601045b0401d825e07e411a804f008a00743128013152203d200ec045034a33ac0c085470a7e2a34249862509ce01e400e82bb00962bec0c5404b94f61824857941b13650116027812f08be09ec21b80a5040602140fa81250c4e011402582610441012e2498a7b016e0604546807901f6084406e804a814b10dc96082350c4a029422f827b04a6012e0c0854709ce124ca028a7b151a4ae403c801d009603ec0378e3d015a157414d80e304be010c3e0821318d9029616b80a481bb012c9fd80dc814b124c53d8a8d04221894034818100f202940b180330096094a052d3fb04a5013e96082d5025e139c03c801d04e6013c67580bd01a6124c37c8a8d0302029453d94052492151c2ab80e305b30aec11a42d781f6094a16ac29704a50b2e18c8c4084c3098416540ffa17a03fa169c0b709960cc2168c78f0075084e3c5878f04250aae270800e83ff0aac0ff40938c4e099404942cf94e22bf2165c20725ca263495f4267a73201841339204857f444c8b640318062097a15ec5c1006e08240b284e120ae33dc12f81a5273e4664296826502da48c407a42bb8dc6064215cc3cf047d0ade21b8c0a856713ac30242ad8c4e2cba155ca7901cd0aa619a811085271e3411b421f83c610520f3c2a703cd00160819045027d000627182c117ca0014000821e851b09d4062428ba43a0cdc3a58a848077189c01d826523e104c62748130823302dc08c41178172045a039c29f00e5044602e8110836b06d456d41518e2e0542032cc8100c9020e38b808280b30a9c02c4233898608ca017c34b005d0a1e2cd93ee819f131406741398e1e)))) (q (q (ReplayFast.packedGroup 6 0x332c14f804d00530024014406b80d6002412b406b8002018c097829f00d61b740d1406b853e00e4037403d831607e401e81a50792142c26d806708fe46d40358533008a170203bc0f3032101d6153825e80df004c9d283c880db1d8c1e3406989b205a2025c2150426012a032c2cd09de4d0c078931500f607bc6014061851e499c0da40518c76114423d404f84a606bc0d240298dba095a000c00100510136004821d023e12740a44047899a0a9c00d40458b3207c42768009017232742fb8607081a39840d581050042133458f841f0fc500fe0108015028900c607782cd209a503430a8d5c805701fc274819e804f0d841a78183055d007602b8459007e2a2a001c541050d000600086d3004d000611a8001004e1b740094001853e094c01581a5000604bc000802713d603d40848c0103f1000e00182570062011400e827300562c140d24045879201b4023804509c600ac0d285c102fa0b0421e825f04e2474c06d4047803a09cc0278b05008e160c1e4920d2635011e0c58045a27a04a200ec047008a013405e80d302021444223801d06d601b4223801d00a20b942c5922d011d014610e8dff023d011605e80d3008a01e424989ef008f011c0264045809a0144a139223008901460268447003a3d6ca13804c808f509c223801d008d01360fc80d3017a040401581a502fa01340c491ad106a125429384ad004202cc04c814a809f00ac0d2404780563b62022c0031f0900fe30991ba8057000c01582568063074407a402b825200ac0008031027604ba018c027005604bc07a913d16fe062a015c02b10ce216c8b3818b0056219c44880010006147c3f9825722de03d2015c0032122095a013c00304ad00060008234804b145c64c40018006000412b400f84ae02d41e4400b89be4d2a002c68f02f5000e11680050b820074001800b0316160c00781b70496002411a8ceb01a6009c0978031006e00ac1e4848f230a194437181910c0e00942148134805710ec26e81b0804f00142e080030016062c2c1800f036e002495c83c90876137415f823480170074001800f09d644f4301858d23fe04bc1e4803700d20302002c003001208d4068800f003a000c002812f006e018405e80d301fa33ac01f818b0b32002411a824b09ba002c12f81c10f1e0314455893d0056218442e81e3056a078466488bf10a6016c293810f07220f141e18313082e052c0b6808d04b20bfa005c00319d6002411a824b004e0aea002c01d000633ac12580050956002c020c19100121b8c11a403f8176092c00482350986147c5348c9926560aea018c0bd0b42077413c80fd12c2097c00484eb0f1e2d4c3e082b1055212a42558277008900ae07e80bb001233ac2758b530f82002c15884ab0551009e30387d70852030c005400f803a000c0048ceb01a608d4125825304020f2421d84dd00da003c2e08027031606e4095812f0b06002411a801d01a601940d281b30072042c347918111c623b443388391102036c14290ea804f02dc26383eb00ae0024675851f14d24ecc14d832f0a7a44ea007c0b7098e0fac675824b001208d4058829b058600140c5825f0d3a04bc3c791bb007632649d180f4801b026c01d81e4801700c41fd4005892a014405d82c308ae0fac9524003803a0014005800f0b82000c0db818b227a249409784790579000e0078041000a082400685c109c2000a006c00f0082034c0fd82090016001405e801d031644f407e800c801f0014004823519d6092c104801d0016149c02d80d3021e02b40c5802b025e003c0d68271157a053412f816d065603d498f885905da416c23c86c903be2b92007c00501a600740058009046a092c675805b0a4e02b40c5802b025e00dc1048581021e138445380bf03c6218442c885f117e416c84b91fb0f120ad40c8802704be1e3c00783c909ce32ac2478a7b095212ac0d583910d9a0f143ec83130139003e00280d3003a002c0048235049633ac02d8527015a062c015812f041213842c08037001d009ea368027095232ac1e4402b821e05f455e81ad0a4e116c30e91ad0956129489e849502fa016c08782630296097c0658bf7160a17e40218bd50ec614d49b4400d89c22d0400681d304be13840b288a702d50036453813e80170014004801d034a08d400581ad04ea06f40c583330575002e0028009046a0824270800b025e01840d2803f017a034c07e80bf20ba217c84b800d031616043c48191008e078412f878f025a2d4c2eb8b550fa22054053802a808f082400281a5007e034c00580bf001a062c2c0885909c202f407e801d004e0f242478009046a02fc2c0886111122164270813d0362004c4c08295060e03d2013c009046a10ec889400d84120014005812f001208d40d2803f01a602fc42c88db10c2222403084e120ba078c82b85c1017a03f400e84c30a3e009c006848f079205a421d8174801b097c28f84c3034a44e422a80f5243a187400683190432022c5be4027801207348e88a4f22d61edc1d0400b800a0694104800b0082443c2e0400b834a001400e913d031606f40048235007e33ac1258209092a01448b3886110b2217c2fa90970f12064401383c909ce0604005825f0f1e382425592c1011201ba005c1810a8e007424a8a7b20b644f40c58581001208d42708ceb04960144347813d0362) (ReplayFast.packedGroup 6 0x40018593000a00e412f8ceb014204bc8a4800b009a1fcc12981a501ea00dc13282070632085c44488610519002e001800500721f3c02e82b08007000403b803303de000c6758039000a00fc00480230032182c00884c504be002c01284e91956123c072801b03c222dc29f8205044e115411f894f0a4a16743df8bca8067000407c8025800200f401f401980ee000426284ed03e2166401281c5047e103403988a9044d004600085f90086057c0f88282801709c41294005800200e412f8003001603dc14b8019000a1a44008828b0f82182c02182bb046e090410a82310f1a0b2a00cc001052e03dc005803904be000c0fc804700321f0402240198002002c07b803906360dfc27480330031011e00082970016028400b812e808b084c21b9485173100e601c8009007f000c16c403b800e07e201cc29d005a00ce37186d904d9006600080030032064a016c0030321009e051809e804701140004019816a051a002d2a30001000e0018609000a000407b829b0031001600080030c12028401981f90a3e08cc0138253000200cc0fc8003005a1ea43cf8ceb000a123c45785db259e461a002c001001e000403b80a1025e00dc0018593006607e43048b17035a147c01687a90f0a008c67584ef271e4ce434590b50a2a14cc062886110b221742fa88db10a6001411d8195007601740ac40058f0a019c0348037000a08e2016c0030b2600b40fc80338046001e00080a1000e04ba016c51f0986497a011c0030b260b7c675802b25fa032405585050a3e18740d681f904b6094a003c253126e08d2001c00704a6000c0fc802300020284097895301e9008e01182990469008e0018007000207e4050812f126e094a001c003000e00cc1298001014204bc01b80c110c2222415680f4800700040018023059a007c0038ceb007201fc0728a7b005a151c06a826b0ec6063414a85128073001c1298001004600cc9c780a1025e00dc01c820f02a6121426c920080730004050812f006e4e3c1e48209087613642c08a71018100ce029802280070004011938f0012001c23c848f000608d401c8001014204bc0aa809500ce0994019403980020284097803915fa216446d82650246039c0ac889900ce1364233868b062d00e600080a1025e2bf442e8853226a0564313817e8067481c0aa8c050129000e00080770046007c675806500ba123c01c82cd09de001c14a82f900060d2c03e820b134600cc1218197034204540b7805101be08f2001c0010046007c675806505f20a5402e848f00720024003803f228212ac34f869d022246ec9d18003050e0d8c2a9806c807f00044fd86170cb608f409c8ba5207605bc024403980020d5c489804727c5008e0068001003e33ac011800f00021314274848f01ca14fc2a5814108a9008e03b8001003e13140118ceb003a13a424780e5230e151c29f82270282483c22a80f90b3a46ec0f786530101008e00088b9003b003c0004017a7aa0902003c00b000e003611a86d304ad001e000801f002e181c2fc80f7001633ac050812f2686503407782cd195e019498a805f15d20bfc14d838904b20df412f800d000e00740a9823b05a20562003c497044a001a006c1c3007d001e21b81f9046a521461c8c4b000e0eec1dc850f0019007600080770876097c0778ae90ec6078c277800b22ea131c3488119033620ac11f87c70fa21a2c34e801d237611e4011823905120852011ca850c3a04bc0d2818b01ea00e43538199023a024a00fc00117de02d4123824c802f0004005808501ee33ac00b8161003e4c54007401f800201dc07b8017052e007c14d801122ea015c005808501424fdc01182ff00f2071c0758197048901e64188833238e1f4407f4023800233ac16682c50102044c4608078803f000405082c9084e524a00bc0010016021407b8ceb0142007c0118087002e42bc16482ff052e42e2043c00101ee03bc01784e9001d008e00080f700f607ac9a18943001d005e000807701ee33ac05090af06c61d8c03688310ee2021c0409343281a0b34032801500460bfc9ab8016810f000473088fd02b5007e0008ceb0142125c1a2807f003e5034017807921fa0202042c7030e1a50b466d878681030d8c8578763238d01e6000807b03d603b203bc0b9000101d61c2814a80e707c40af894b038901c619a908e805300041e492b911724fac09781f908f200a414c93d101e900a6014801280df42f411587c280d713b405c858d0a3e46dc04b87412765018e66c862f213a057432c871313e60d5c06781fc80b307dc67840478d3a196a022cbef016a093201ec009001d00ae14f80128017011c0c5803d0412160401581f9053e10e400482a5001500f614f8009008e00ac00084cd016e13b403980450b32079c0978543047e095c345803c8017095c00980f500160822023c29f008e1eb403b4047800201d41d5804700b2072c1528593045e4a4401581f92382018c0484047800247942c981cb09da07c420381a70812011a031c5630b2600241d580ab0abe15842a580e108664f0403180a90fce45aa031c06300d630c461a8c3718661fb4a23406b877e313462c8b9f288e0e0409087c903d1018e03880d7288d01362748cd90a3500ae02b8001099a02dc004804d03b213a466c848f19564584114802a809b0004031812f00d6)) (q (ReplayFast.packedGroup 4 0x284097806708760014001824128e63cda006c7d70081002e0008005014204bc57e886111120004050812f055a1b8c08d400780020b346ae8040800b0014129800101ee33ac001800b002a13a403f8943005e43f40038af9278211e40068117006a015c0fc8235290a113446b8889002203d2006c0770002504407b80030019005614b8001001e0004005801f01ee33ac00180a1059a32bc48280ef000e01ec1b184b52925003602a81308017002c006401180020284156812e8017000407b82970536097c0188003014204bc005823704de046c10381870559002e00080f7052e0a6c12f80312822000c050812f001607e421b8497044a0044822804b0f82005c3c7948518c9004600094110142002c112849703f203dc14b829b04be00c4001812f0022012c13f81db0f82486c00b401180025044050800b092e007c67582cd01ee13b401780cd120a00840188caf00b216141b182d30d3a196c1f3888d104a020c85a8a270ec215ca005c00101ee13b4017801f19d601642c28363059a0a5c14d8905002a00840189411195e000c005844b2286049c301806a8017000426380cd09da0acc037880513f6049c365888d216a1cec194852f00ea009a003c34d24c1001616f802b04a5000e00181f9000a001c079802c800700fc000803d00ee) (q (ReplayFast.packedGroup 3 0x2fc15182788023000400280a1025e2bf4000885920b2218444a8889000a0284097807f09d2000c2e08037055a018407a829504bd00360008077091e461c00180e50a7e22e4274802319d6131411380630bb60ae435b400b8002001c00281f9001608d4877847927d60072005c001000e003c22f8028800f002400280bd0076000445c83c90002001405e80030016013c050812f006e002405f885911b60b3400683e70c92001c25d8067090a11a4299944d05b1002e0008077000e1a74166800d07ce22e432d807d0d3e007c67591bb0956002427692ff100a016c39080710c6602bc39d8a69020e3374005823b0002) (ReplayFast.packedGroup 2 0x2002412b86dd0005000600092c08007004c000c00100061704005800f07920024003843b0412162426c8001000a08d405082cf025d002e000800d041222e4005400d802208d4004800d03f20004050812f000a10e400482570006170401b80bd0d26254c19e80f510b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34429 : (runProg 6 (evenMask 217) (s34429,get4 s34429 0) p34429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h56 h80 h85 h86 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s34429 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u56 Z3275 56),(R Z7746 u104 104),(R u1 Z3 1)⟩,⟨(R Z775 u80 80),Z4218,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1580 91),Z5180,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2449,(R (R Z6917 u16 16) u80 80),Z2449,Z2449⟩⟩,⟨⟨(R u65 Z129 65),Z3449,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1040 u116 116),Z4474,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u52 Z1824 52),(R (R Z5970 u16 16) u80 80),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u56 (R u52 Z2664 52) 56),(R (R Z7077 u16 16) u80 80),(R u56 (R u52 Z2664 52) 56),(R u56 (R u52 Z2664 52) 56)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3716,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1254,Z4638,Z1254,Z1254⟩,⟨(R u121 Z2109 121),(R (R Z6339 u16 16) u80 80),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2929 57),(R Z7269 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4011 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1424 91),(R Z4838 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2278 37),(R (R Z6782 u16 16) u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3150 121),(R (R Z7456 u16 16) u80 80),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3302,Z7795,(R u65 Z25 65)⟩,⟨(R Z909 u22 22),Z4276,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R Z1630 u16 16),Z5379,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2551,(R (R Z6945 u16 16) u80 80),Z2551,Z2551⟩⟩,⟨⟨Z183,Z3550,Z183,Z183⟩,⟨(R u86 Z1138 86),Z4520,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u37 Z1885 37),(R (R Z6109 u16 16) u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2748 u85 85),Z7135,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z471,Z3810,Z471,Z471⟩,⟨Z1331,Z4676,Z1331,Z1331⟩,⟨(R u108 Z2155 108),(R Z6538 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2945 121),(R Z7335 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z657,Z4070,Z657,Z657⟩,⟨(R Z1494 u85 85),Z5020,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2329,Z6803,Z2329,Z2329⟩,⟨Z3188,(R (R Z7486 u16 16) u80 80),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3326,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z941 27),Z4384,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5636,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2590 u116 116),Z6996,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3613,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u21 Z1164 21),Z4558,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1904 101),Z6257,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2824,Z7179,Z2824,Z2824⟩⟩,⟨⟨Z501,Z3864,Z501,Z501⟩,⟨(R u27 Z1369 27),(R Z4751 u8 8),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2200 108),(R Z6723 u104 104),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2977 121),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z691,Z4116,Z691,Z691⟩,⟨(R Z1521 u22 22),Z5085,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2371,(R Z6848 u104 104),Z2371,Z2371⟩,⟨Z3208,(R Z7540 u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3378,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u52 Z1002 52),Z4436,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1773,Z5774,Z1773,Z1773⟩,⟨(R u56 (R u52 Z2648 52) 56),Z7036,(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩⟩,⟨⟨Z331,Z3651,Z331,Z331⟩,⟨Z1206,Z4594,Z1206,Z1206⟩,⟨(R u37 Z1973 37),(R (R Z6312 u16 16) u80 80),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2869 56),Z7209,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u91 Z550 91),(R Z3978 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1392 91),(R Z4778 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2261 108),(R Z6756 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u108 Z3094 108),(R (R Z7435 u16 16) u80 80),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z723 u80 80),Z4162,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u86 Z1540 86),Z5150,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2412,Z6889,Z2412,Z2412⟩,⟨Z3258,(R Z7661 u104 104),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u56 Z3279 56),Z7760,(R u1 Z10 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4236,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1590 91),Z5256,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2473 108),Z6926,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z149,Z3495,Z149,Z149⟩,⟨(R u21 Z1057 21),Z4486,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1831,(R Z5998 u104 104),Z1831,Z1831⟩,⟨(R u52 Z2671 52),Z7084,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u1 Z408 1),Z3724,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4646,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2134,(R (R Z6344 u16 16) u80 80),Z2134,Z2134⟩,⟨(R u121 Z2933 121),(R (R Z7295 u16 16) u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z634,(R Z4022 u8 8),Z634,Z634⟩,⟨(R u91 Z1428 91),(R Z4866 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2291 37),(R (R Z6787 u16 16) u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3172,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3311 u120 120),(R Z7809 u104 104),(R u65 Z29 65)⟩,⟨(R u86 Z914 86),Z4284,(R u86 Z914 86),(R u86 Z914 86)⟩,⟨Z1647,Z5405,Z1647,Z1647⟩,⟨(R u52 Z2556 52),(R Z6951 u104 104),(R u52 Z2556 52),(R u52 Z2556 52)⟩⟩,⟨⟨Z187,Z3569,Z187,Z187⟩,⟨(R u86 (R Z1142 u85 85) 86),Z4528,(R u86 (R Z1142 u85 85) 86),(R u86 (R Z1142 u85 85) 86)⟩,⟨(R u101 Z1891 101),Z6169,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2764 56),Z7140,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z480,Z3823,Z480,Z480⟩,⟨Z1349,Z4688,Z1349,Z1349⟩,⟨(R u108 Z2159 108),Z6558,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2949 57),(R Z7354 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z669,Z4082,Z669,Z669⟩,⟨(R Z1499 u85 85),Z5067,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2345,(R Z6821 u104 104),Z2345,Z2345⟩,⟨Z3196,(R Z7504 u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3339,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z970 91),Z4398,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1726,Z5695,Z1726,Z1726⟩,⟨Z2594,Z7003,Z2594,Z2594⟩⟩,⟨⟨(R u86 Z287 86),Z3617,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1182,Z4566,Z1182,Z1182⟩,⟨(R u101 Z1939 101),Z6285,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2854 u120 120),(R (R Z7190 u16 16) u80 80),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z508,Z3874,Z508,Z508⟩,⟨(R u91 Z1379 91),(R Z4757 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2222,Z6734,Z2222,Z2222⟩,⟨(R u121 Z2981 121),(R (R Z7409 u16 16) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z705,Z4128,Z705,Z705⟩,⟨Z1527,Z5117,Z1527,Z1527⟩,⟨Z2378,Z6855,Z2378,Z2378⟩,⟨Z3219,(R Z7545 u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3385,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1010,Z4446,Z1010,Z1010⟩,⟨Z1789,Z5780,Z1789,Z1789⟩,⟨(R u56 (R u52 Z2652 52) 56),Z7047,(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩⟩,⟨⟨Z346,Z3666,Z346,Z346⟩,⟨(R (R Z1222 u8 8) u22 22),Z4602,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u101 Z1997 101),(R (R (R Z6317 u16 16) u80 80) u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 Z2873 56),Z7232,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u91 Z558 91),(R Z3986 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1396 27),(R Z4788 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2265 108),(R (R Z6764 u16 16) u80 80),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3106 57),(R (R Z7441 u16 16) u80 80),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z742,Z4172,Z742,Z742⟩,⟨(R u86 Z1544 86),Z5155,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2424,Z6896,Z2424,Z2424⟩,⟨Z3263,Z7673,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3283,(R Z7771 u104 104),(R u1 Z17 1)⟩,⟨(R Z878 u85 85),Z4250,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1597 91),Z5342,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2516 121),(R (R Z6935 u16 16) u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z164 u8 8),Z3519,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4502,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨Z1848,(R (R Z6042 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u37 Z2714 37),Z7094,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u65 Z441 65),Z3749,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4656,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2141 u44 44),(R Z6370 u104 104),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2937 121),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4032 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1447,(R Z4887 u8 8),Z1447,Z1447⟩,⟨(R u101 Z2310 101),(R (R Z6792 u16 16) u80 80),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3179,(R (R (R Z7467 u16 16) u80 80) u104 104),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3315 u120 120),Z7834,(R u65 Z33 65)⟩,⟨(R u86 Z922 86),Z4296,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R Z1655 u80 80),Z5598,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2574,(R Z6974 u104 104),Z2574,Z2574⟩⟩,⟨⟨Z191,Z3575,Z191,Z191⟩,⟨(R u86 (R Z1146 u85 85) 86),Z4542,(R u86 (R Z1146 u85 85) 86),(R u86 (R Z1146 u85 85) 86)⟩,⟨(R u101 Z1895 101),(R Z6202 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u86 Z2797 86),Z7160,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z486,Z3835,Z486,Z486⟩,⟨Z1355,Z4700,Z1355,Z1355⟩,⟨Z2168,(R Z6606 u104 104),Z2168,Z2168⟩,⟨(R u57 Z2953 57),(R Z7371 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z677,Z4094,Z677,Z677⟩,⟨Z1504,Z5076,Z1504,Z1504⟩,⟨(R Z2353 u38 38),Z6827,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3200,Z7521,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3352,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z979 91),Z4412,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1750,Z5735,Z1750,Z1750⟩,⟨Z2632,(R Z7011 u104 104),Z2632,Z2632⟩⟩,⟨⟨Z295,Z3633,Z295,Z295⟩,⟨Z1194,Z4578,Z1194,Z1194⟩,⟨(R u37 Z1959 37),(R (R Z6301 u16 16) u80 80),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2858,(R (R (R Z7194 u16 16) u80 80) u104 104),Z2858,Z2858⟩⟩,⟨⟨Z512,Z3879,Z512,Z512⟩,⟨(R u91 Z1383 91),(R Z4765 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2253 108),Z6747,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7425 u16 16) u80 80),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z715,Z4142,Z715,Z715⟩,⟨(R u86 Z1531 86),Z5128,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2382,(R Z6862 u104 104),Z2382,Z2382⟩,⟨Z3239,(R Z7644 u104 104),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z113,Z3433,Z113,Z113⟩,⟨Z1026,Z4458,Z1026,Z1026⟩,⟨Z1813,Z5854,Z1813,Z1813⟩,⟨(R u52 Z2656 52),Z7067,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z350,Z3690,Z350,Z350⟩,⟨Z1232,Z4614,Z1232,Z1232⟩,⟨(R u56 Z2028 56),(R (R Z6325 u16 16) u80 80),(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u56 (R u52 Z2878 52) 56),(R Z7249 u104 104),(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨(R Z589 u44 44),(R Z3996 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1400 27),(R Z4793 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2269 108),Z6769,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3132 121),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z765,Z4184,Z765,Z765⟩,⟨(R u27 Z1554 27),Z5165,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2431,Z6905,Z2431,Z2431⟩,⟨Z3267,Z7699,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3294,Z7784,(R u65 Z21 65)⟩,⟨(R Z905 u22 22),Z4268,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1621,Z5363,Z1621,Z1621⟩,⟨(R u121 Z2532 121),(R (R Z6940 u16 16) u80 80),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z172,Z3536,Z172,Z172⟩,⟨(R u86 Z1134 86),Z4512,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u37 Z1879 37),(R Z6071 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2732 101),Z7127,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,⟨Z1324,Z4668,Z1324,Z1324⟩,⟨(R u108 Z2147 108),Z6457,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2941 121),(R (R Z7305 u16 16) u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z647,(R Z4044 u8 8),Z647,Z647⟩,⟨Z1470,(R Z4892 u8 8),Z1470,Z1470⟩,⟨(R u101 Z2317 101),Z6797,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3183,(R (R Z7478 u16 16) u80 80),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3321,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z927 86),Z4308,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5611,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2586,Z6986,Z2586,Z2586⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3591,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1152 21),Z4550,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1899 101),(R (R Z6236 u16 16) u80 80),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2806,Z7171,Z2806,Z2806⟩⟩,⟨⟨Z495,Z3859,Z495,Z495⟩,⟨(R u27 Z1363 27),Z4724,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2193 u44 44),(R (R Z6716 u16 16) u80 80),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2973 121),(R (R Z7399 u16 16) u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z681,Z4104,Z681,Z681⟩,⟨Z1512,Z5080,Z1512,Z1512⟩,⟨Z2362,Z6839,Z2362,Z2362⟩,⟨Z3204,(R Z7531 u104 104),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3372,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z989,Z4428,Z989,Z989⟩,⟨Z1761,Z5752,Z1761,Z1761⟩,⟨(R Z2642 u116 116),Z7024,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3641,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1198 u85 85),Z4586,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1969 37),(R (R Z6305 u16 16) u80 80),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 (R u52 Z2864 52) 56),(R (R Z7200 u16 16) u80 80),(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩⟩,⟨⟨(R u91 Z541 91),Z3883,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),(R Z4772 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2257 108),Z6752,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7431 u16 16) u80 80),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z719 u80 80),Z4150,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1536,Z5145,Z1536,Z1536⟩,⟨Z2395,Z6882,Z2395,Z2395⟩,⟨Z3246,Z7650,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3443,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1036,Z4466,Z1036,Z1036⟩,⟨Z1818,Z5956,Z1818,Z1818⟩,⟨(R u56 (R u52 Z2660 52) 56),(R (R Z7072 u16 16) u80 80),(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩⟩,⟨⟨Z385,Z3707,Z385,Z385⟩,⟨(R u86 Z1239 86),Z4622,(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨(R u121 Z2096 121),(R (R Z6330 u16 16) u80 80),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2917 57),Z7263,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4004 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1404 27),(R Z4816 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2273 108),Z6777,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3142 121),(R (R Z7451 u16 16) u80 80),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4202,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1565 27),Z5172,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2435,Z6911,Z2435,Z2435⟩,⟨Z3271,Z7739,Z3271,Z3271⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3276,(R Z7747 u104 104),(R u1 Z5 1)⟩,⟨Z776,Z4226,Z776,Z776⟩,⟨(R u91 Z1584 91),Z5181,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2462 108),Z6921,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R u65 Z130 65),Z3488,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1041 u116 116),Z4476,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1825,(R (R Z5972 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u56 (R u52 Z2665 52) 56),(R (R Z7079 u16 16) u80 80),(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3718,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4640,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2112,(R (R Z6340 u16 16) u80 80),Z2112,Z2112⟩,⟨(R u121 Z2930 121),(R Z7270 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4012 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1425 91),(R Z4857 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2285 37),(R (R Z6783 u16 16) u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3155,(R (R Z7458 u16 16) u80 80),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3303,(R Z7803 u104 104),(R u65 Z26 65)⟩,⟨(R u86 Z910 86),Z4278,(R u86 Z910 86),(R u86 Z910 86)⟩,⟨(R Z1631 u16 16),Z5380,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u52 Z2552 52),Z6947,(R u52 Z2552 52),(R u52 Z2552 52)⟩⟩,⟨⟨Z184,Z3563,Z184,Z184⟩,⟨(R u86 Z1139 86),Z4522,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6110 u16 16) u80 80),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2753,Z7136,Z2753,Z2753⟩⟩,⟨⟨Z472,Z3813,Z472,Z472⟩,⟨Z1332,Z4682,Z1332,Z1332⟩,⟨(R u108 Z2156 108),(R Z6539 u104 104),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2946,Z7343,Z2946,Z2946⟩⟩,⟨⟨Z665,Z4072,Z665,Z665⟩,⟨(R Z1495 u85 85),Z5057,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2330,Z6804,Z2330,Z2330⟩,⟨Z3192,(R (R Z7487 u16 16) u80 80),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3327,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z945 27),Z4386,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5645,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2591 u116 116),Z6998,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3614,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1173,Z4560,Z1173,Z1173⟩,⟨(R u101 Z1936 101),(R Z6262 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2843,(R Z7180 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z504,Z3866,Z504,Z504⟩,⟨(R u27 Z1372 27),(R Z4752 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2201 108),Z6728,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2978 121),(R (R Z7405 u16 16) u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z702,Z4118,Z702,Z702⟩,⟨(R Z1524 u22 22),Z5086,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2374,Z6851,Z2374,Z2374⟩,⟨Z3209,(R Z7541 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3380,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u52 Z1004 52),Z4438,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1786,Z5776,Z1786,Z1786⟩,⟨(R u52 Z2649 52),(R (R Z7038 u16 16) u80 80),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z332,Z3661,Z332,Z332⟩,⟨(R u56 Z1208 56),Z4596,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u37 Z1974 37),(R (R Z6313 u16 16) u80 80),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 (R u52 Z2870 52) 56),Z7212,(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩⟩,⟨⟨(R u91 Z554 91),(R Z3980 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1393 91),(R Z4783 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2262 108),Z6758,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u108 Z3097 108),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z724,Z4164,Z724,Z724⟩,⟨(R u86 Z1541 86),Z5151,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2417,Z6890,Z2417,Z2417⟩,⟨Z3259,(R Z7662 u104 104),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3280,Z7761,(R u1 Z11 1)⟩,⟨(R u65 Z859 65),Z4242,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1591 91),Z5271,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6931,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z161,Z3496,Z161,Z161⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4490,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u52 Z1834 52),(R Z6000 u104 104),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2700,Z7085,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z411 1),Z3742,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4648,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2135,Z6353,Z2135,Z2135⟩,⟨(R u121 Z2934 121),(R (R Z7296 u16 16) u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z637,(R Z4024 u8 8),Z637,Z637⟩,⟨(R u91 Z1429 91),(R Z4867 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2294 37),(R (R Z6788 u16 16) u80 80),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3173,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3312 u120 120),(R Z7815 u104 104),(R u65 Z30 65)⟩,⟨(R u86 Z916 86),Z4286,(R u86 Z916 86),(R u86 Z916 86)⟩,⟨Z1650,Z5409,Z1650,Z1650⟩,⟨(R u52 Z2557 52),Z6956,(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨Z188,Z3570,Z188,Z188⟩,⟨(R u86 (R Z1143 u85 85) 86),Z4530,(R u86 (R Z1143 u85 85) 86),(R u86 (R Z1143 u85 85) 86)⟩,⟨(R u101 Z1892 101),(R (R Z6173 u16 16) u80 80),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7143,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z482,Z3829,Z482,Z482⟩,⟨Z1350,Z4690,Z1350,Z1350⟩,⟨Z2160,Z6562,Z2160,Z2160⟩,⟨(R u57 Z2950 57),Z7356,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z670,Z4084,Z670,Z670⟩,⟨Z1500,Z5070,Z1500,Z1500⟩,⟨Z2348,Z6823,Z2348,Z2348⟩,⟨Z3197,Z7506,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3341,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z971 91),Z4400,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1734 u38 38),Z5711,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2597 52),Z7006,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨(R u86 Z289 86),Z3619,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1183,Z4568,Z1183,Z1183⟩,⟨(R u101 Z1940 101),Z6291,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2855 u120 120),(R (R Z7191 u16 16) u80 80),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z509,Z3875,Z509,Z509⟩,⟨(R u91 Z1380 91),(R Z4758 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2250 108),Z6736,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2982 121),(R (R Z7410 u16 16) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z706,Z4136,Z706,Z706⟩,⟨(R u86 Z1528 86),Z5120,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2379,(R Z6857 u104 104),Z2379,Z2379⟩,⟨Z3233,Z7555,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3390,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1016,Z4448,Z1016,Z1016⟩,⟨Z1799,Z5788,Z1799,Z1799⟩,⟨(R u56 (R u52 Z2653 52) 56),(R (R Z7053 u16 16) u80 80),(R u56 (R u52 Z2653 52) 56),(R u56 (R u52 Z2653 52) 56)⟩⟩,⟨⟨Z347,Z3668,Z347,Z347⟩,⟨(R u86 Z1228 86),Z4604,(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R u101 Z1998 101),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 Z2875 56),Z7238,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z560,(R Z3987 u8 8),Z560,Z560⟩,⟨(R u27 Z1397 27),(R Z4789 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2266 108),Z6765,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3110 57),(R (R Z7442 u16 16) u80 80),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z761,Z4178,Z761,Z761⟩,⟨Z1545,Z5156,Z1545,Z1545⟩,⟨Z2427,Z6900,Z2427,Z2427⟩,⟨Z3264,Z7675,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u56 Z3284 56),(R Z7773 u104 104),(R (R u1 Z18 1) u5 5)⟩,⟨Z883,Z4260,Z883,Z883⟩,⟨(R u91 Z1598 91),Z5352,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2519 121),(R (R Z6936 u16 16) u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z165,Z3521,Z165,Z165⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4504,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u108 Z1853 108),(R (R Z6044 u16 16) u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7108,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u65 Z443 65),Z3750,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1307,Z4662,Z1307,Z1307⟩,⟨(R Z2143 u44 44),(R Z6372 u104 104),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2938 121),(R (R Z7301 u16 16) u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4038 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u21 Z1455 21),(R Z4888 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2311 101),Z6794,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3180,(R (R Z7474 u16 16) u80 80),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3316 u120 120),Z7835,(R u65 Z34 65)⟩,⟨Z924,Z4302,Z924,Z924⟩,⟨(R Z1656 u80 80),Z5605,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2577,Z6976,Z2577,Z2577⟩⟩,⟨⟨Z192,Z3578,Z192,Z192⟩,⟨(R u86 Z1147 86),Z4544,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u101 Z1896 101),Z6225,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u86 Z2798 86),Z7161,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨Z488,Z3841,Z488,Z488⟩,⟨Z1356,Z4704,Z1356,Z1356⟩,⟨Z2170,(R Z6620 u104 104),Z2170,Z2170⟩,⟨(R u57 Z2954 57),(R Z7374 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z678,Z4096,Z678,Z678⟩,⟨Z1506,Z5077,Z1506,Z1506⟩,⟨(R Z2354 u38 38),Z6829,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3201,(R Z7523 u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3353,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z980 91),Z4420,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1752,Z5736,Z1752,Z1752⟩,⟨Z2636,(R Z7013 u104 104),Z2636,Z2636⟩⟩,⟨⟨Z300,Z3635,Z300,Z300⟩,⟨(R Z1195 u85 85),Z4580,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1960 37),(R (R Z6302 u16 16) u80 80),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 (R u52 Z2860 52) 56),(R (R Z7196 u16 16) u80 80),(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3880,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1384 91),(R Z4766 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2254 108),Z6748,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7426 u16 16) u80 80) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z716,Z4144,Z716,Z716⟩,⟨Z1533,Z5131,Z1533,Z1533⟩,⟨Z2388,Z6875,Z2388,Z2388⟩,⟨Z3240,Z7646,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3434,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1027,Z4460,Z1027,Z1027⟩,⟨Z1814,Z5860,Z1814,Z1814⟩,⟨(R u52 Z2657 52),(R (R Z7068 u16 16) u80 80),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z352,Z3691,Z352,Z352⟩,⟨Z1233,Z4616,Z1233,Z1233⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6326 u16 16) u80 80),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u56 Z2879 56),Z7251,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z3998 u8 8),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1401 27),(R Z4794 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2270 108),Z6770,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3136 121),(R (R Z7447 u16 16) u80 80),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z766,Z4186,Z766,Z766⟩,⟨(R u27 Z1558 27),Z5166,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2432,Z6906,Z2432,Z2432⟩,⟨Z3268,(R Z7733 u104 104),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3296,Z7785,(R u65 Z22 65)⟩,⟨(R Z906 u22 22),Z4270,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1627 u16 16),Z5371,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2537,(R (R Z6941 u16 16) u80 80),Z2537,Z2537⟩⟩,⟨⟨Z175,Z3539,Z175,Z175⟩,⟨(R u86 Z1135 86),Z4514,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u37 Z1880 37),(R Z6072 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2734 101),(R Z7129 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z462,Z3763,Z462,Z462⟩,⟨Z1327,Z4670,Z1327,Z1327⟩,⟨Z2148,(R Z6464 u104 104),Z2148,Z2148⟩,⟨(R u121 Z2942 121),Z7310,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z648,(R Z4048 u8 8),Z648,Z648⟩,⟨Z1476,(R Z4901 u8 8),Z1476,Z1476⟩,⟨(R u101 Z2320 101),(R Z6798 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3184,(R (R Z7480 u16 16) u80 80),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3322,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z928 86),Z4310,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5615,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2587,Z6990,Z2587,Z2587⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3598,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1158,Z4552,Z1158,Z1158⟩,⟨(R u101 Z1901 101),Z6237,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2811 56),(R (R Z7173 u16 16) u80 80),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z496,Z3860,Z496,Z496⟩,⟨(R u27 Z1365 27),Z4726,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2194 u44 44),Z6719,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2974 121),(R (R Z7400 u16 16) u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z688,Z4110,Z688,Z688⟩,⟨Z1513,Z5081,Z1513,Z1513⟩,⟨Z2365,(R Z6840 u104 104),Z2365,Z2365⟩,⟨Z3205,Z7533,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3373,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u52 Z993 52),Z4430,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1762,Z5760,Z1762,Z1762⟩,⟨(R Z2644 u116 116),Z7025,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3642,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1199,Z4587,Z1199,Z1199⟩,⟨(R u37 Z1970 37),(R (R Z6306 u16 16) u80 80),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 (R u52 Z2865 52) 56),Z7203,(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3951,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),(R Z4773 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2258 108),Z6753,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3052,(R (R Z7432 u16 16) u80 80),Z3052,Z3052⟩⟩,⟨⟨(R Z720 u80 80),Z4152,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u86 Z1537 86),Z5146,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2401,Z6883,Z2401,Z2401⟩,⟨Z3251,(R Z7652 u104 104),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3445,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1037 u116 116),Z4468,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1819,Z5960,Z1819,Z1819⟩,⟨(R u52 Z2661 52),(R (R Z7073 u16 16) u80 80),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z391,Z3708,Z391,Z391⟩,⟨(R u86 Z1241 86),Z4626,(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R u121 Z2100 121),(R (R Z6332 u16 16) u80 80),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2918 57),Z7264,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z605,(R Z4006 u8 8),Z605,Z605⟩,⟨(R u91 Z1421 91),(R Z4827 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2274 108),Z6778,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3143 121),(R (R Z7452 u16 16) u80 80),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4210,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1566 27),Z5175,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2437,Z6912,Z2437,Z2437⟩,⟨(R u56 Z3272 56),(R Z7742 u104 104),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3277,Z7756,(R u1 Z6 1)⟩,⟨Z830,Z4230,Z830,Z830⟩,⟨(R u91 Z1585 91),Z5184,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2464,Z6922,Z2464,Z2464⟩⟩,⟨⟨Z139,Z3489,Z139,Z139⟩,⟨(R u21 Z1053 21),Z4478,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u52 Z1828 52),Z5976,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u56 (R u52 Z2666 52) 56),(R (R Z7080 u16 16) u80 80),(R u56 (R u52 Z2666 52) 56),(R u56 (R u52 Z2666 52) 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3719,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4642,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2117,(R (R Z6341 u16 16) u80 80),Z2117,Z2117⟩,⟨(R u121 Z2931 121),Z7280,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z618,(R Z4016 u8 8),Z618,Z618⟩,⟨(R u91 Z1426 91),(R Z4863 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2287 37),(R (R Z6784 u16 16) u80 80),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3158,(R (R Z7459 u16 16) u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3306,(R Z7805 u104 104),(R u65 Z27 65)⟩,⟨Z911,Z4280,Z911,Z911⟩,⟨(R Z1632 u16 16),Z5381,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u52 Z2553 52),Z6949,(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨Z185,Z3564,Z185,Z185⟩,⟨(R u86 Z1140 86),Z4524,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u101 Z1889 101),(R (R Z6112 u16 16) u80 80),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 Z2754 56),(R Z7137 u104 104),(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨Z475,Z3816,Z475,Z475⟩,⟨Z1345,Z4684,Z1345,Z1345⟩,⟨(R u108 Z2157 108),Z6545,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2947 57),Z7347,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z666,Z4078,Z666,Z666⟩,⟨Z1496,Z5065,Z1496,Z1496⟩,⟨Z2341,Z6819,Z2341,Z2341⟩,⟨Z3193,(R (R Z7488 u16 16) u80 80),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3331,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z964 91),Z4388,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5665,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2592,Z7000,Z2592,Z2592⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3615,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1180,Z4562,Z1180,Z1180⟩,⟨(R u101 Z1937 101),(R Z6264 u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2850,Z7182,Z2850,Z2850⟩⟩,⟨⟨Z506,Z3868,Z506,Z506⟩,⟨(R u27 Z1377 27),(R Z4755 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2203 108),Z6731,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2979 121),(R (R Z7406 u16 16) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z703,Z4120,Z703,Z703⟩,⟨(R Z1525 u22 22),Z5115,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2376,Z6853,Z2376,Z2376⟩,⟨Z3210,(R Z7543 u104 104),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3382,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u52 Z1005 52),Z4442,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1787,Z5777,Z1787,Z1787⟩,⟨(R u52 Z2650 52),Z7039,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z334,Z3663,Z334,Z334⟩,⟨(R u56 Z1210 56),Z4598,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z1995 101),(R (R Z6314 u16 16) u80 80),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 (R u52 Z2871 52) 56),Z7228,(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨(R u91 Z555 91),(R Z3982 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1394,(R Z4786 u8 8),Z1394,Z1394⟩,⟨(R u108 Z2263 108),Z6759,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R Z3100 u116 116),(R (R Z7438 u16 16) u80 80),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z739,Z4166,Z739,Z739⟩,⟨Z1542,Z5152,Z1542,Z1542⟩,⟨Z2418,Z6891,Z2418,Z2418⟩,⟨Z3260,(R Z7664 u104 104),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u56 Z3281 56),Z7766,(R u1 Z15 1)⟩,⟨(R u65 Z866 65),Z4244,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1592 91),Z5276,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2493 57),(R (R Z6932 u16 16) u80 80),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R Z162 u8 8),Z3510,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4492,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u52 Z1837 52),Z6029,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u37 Z2703 37),(R Z7087 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3743,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4650,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2138 u44 44),Z6365,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2935 121),(R (R Z7297 u16 16) u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4026 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1430 91),(R Z4876 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2304 101),(R (R Z6790 u16 16) u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3174,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3313,(R Z7816 u104 104),(R u65 Z31 65)⟩,⟨(R u86 Z920 86),Z4290,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R Z1653 u80 80),Z5545,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2560,Z6958,Z2560,Z2560⟩⟩,⟨⟨Z189,Z3572,Z189,Z189⟩,⟨(R u86 (R Z1144 u85 85) 86),Z4532,(R u86 (R Z1144 u85 85) 86),(R u86 (R Z1144 u85 85) 86)⟩,⟨(R u101 Z1893 101),(R (R Z6174 u16 16) u80 80),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2784,(R Z7146 u104 104),Z2784,Z2784⟩⟩,⟨⟨Z484,Z3830,Z484,Z484⟩,⟨Z1353,Z4692,Z1353,Z1353⟩,⟨Z2161,(R Z6570 u104 104),Z2161,Z2161⟩,⟨(R u57 Z2951 57),Z7361,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z671,Z4088,Z671,Z671⟩,⟨Z1501,Z5072,Z1501,Z1501⟩,⟨(R Z2350 u38 38),Z6824,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3198,Z7507,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3343,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z973 91),Z4404,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1735 u38 38),Z5715,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2600 52),Z7007,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R u86 Z290 86),Z3620,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1184,Z4570,Z1184,Z1184⟩,⟨(R u101 Z1941 101),(R (R Z6294 u16 16) u80 80),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2856 u120 120),(R (R Z7192 u16 16) u80 80),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z510,Z3876,Z510,Z510⟩,⟨(R u91 Z1381 91),(R Z4762 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2251 108),Z6738,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7423 u16 16) u80 80),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z707,Z4138,Z707,Z707⟩,⟨Z1529,Z5125,Z1529,Z1529⟩,⟨Z2380,(R Z6858 u104 104),Z2380,Z2380⟩,⟨Z3234,Z7564,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3415,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1018,Z4450,Z1018,Z1018⟩,⟨Z1801,Z5841,Z1801,Z1801⟩,⟨(R u56 (R u52 Z2654 52) 56),Z7054,(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩⟩,⟨⟨Z348,Z3670,Z348,Z348⟩,⟨(R u86 Z1229 86),Z4610,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u101 Z1999 101),(R (R (R Z6319 u16 16) u80 80) u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 (R u52 Z2876 52) 56),Z7239,(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩⟩,⟨⟨Z565,(R Z3988 u8 8),Z565,Z565⟩,⟨(R u27 Z1398 27),(R Z4790 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2267 108),Z6767,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z3112 57),(R (R Z7443 u16 16) u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z763,Z4180,Z763,Z763⟩,⟨(R u86 Z1546 86),Z5159,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2429,Z6901,Z2429,Z2429⟩,⟨Z3265,Z7676,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3291,(R Z7774 u104 104),(R u65 Z19 65)⟩,⟨Z898,Z4262,Z898,Z898⟩,⟨Z1603,Z5353,Z1603,Z1603⟩,⟨(R u121 Z2525 121),(R (R Z6937 u16 16) u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z166 u8 8),Z3524,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u86 Z1132 86),Z4508,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u108 Z1859 108),(R Z6069 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7110 u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u65 Z450 65),Z3752,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1318,Z4664,Z1318,Z1318⟩,⟨(R u108 Z2144 108),Z6377,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2939 121),(R (R Z7302 u16 16) u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4040 u8 8),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u21 Z1461 21),(R Z4889 u8 8),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z2313 101),Z6795,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3181,(R (R Z7476 u16 16) u80 80),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z35,Z3317,Z7840,Z35⟩,⟨Z925,Z4304,Z925,Z925⟩,⟨(R Z1657 u80 80),Z5606,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2584,Z6977,Z2584,Z2584⟩⟩,⟨⟨Z193,Z3579,Z193,Z193⟩,⟨Z1148,Z4546,Z1148,Z1148⟩,⟨(R u101 Z1897 101),(R (R Z6233 u16 16) u80 80),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u86 Z2799 86),Z7165,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨Z491,Z3854,Z491,Z491⟩,⟨Z1357,Z4708,Z1357,Z1357⟩,⟨Z2188,(R Z6624 u104 104),Z2188,Z2188⟩,⟨(R u57 Z2955 57),(R Z7376 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z679,Z4098,Z679,Z679⟩,⟨Z1507,Z5078,Z1507,Z1507⟩,⟨(R Z2355 u38 38),Z6830,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3202,Z7525,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3357,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z982 91),Z4424,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1759,Z5750,Z1759,Z1759⟩,⟨Z2639,(R Z7014 u104 104),Z2639,Z2639⟩⟩,⟨⟨Z317,Z3637,Z317,Z317⟩,⟨(R Z1196 u85 85),Z4582,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1961 37),(R (R Z6303 u16 16) u80 80),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2861 56),(R (R Z7197 u16 16) u80 80),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3881,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1385 91),(R Z4767 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2255 108),(R (R Z6749 u16 16) u80 80),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7428 u16 16) u80 80),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z717,Z4146,Z717,Z717⟩,⟨(R u86 Z1534 86),Z5136,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2389,Z6877,Z2389,Z2389⟩,⟨Z3241,Z7647,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3437,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1029,Z4462,Z1029,Z1029⟩,⟨Z1815,Z5872,Z1815,Z1815⟩,⟨(R u56 (R u52 Z2658 52) 56),(R (R Z7070 u16 16) u80 80),(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩⟩,⟨⟨Z380,Z3692,Z380,Z380⟩,⟨Z1235,Z4618,Z1235,Z1235⟩,⟨(R u57 Z2067 57),(R (R Z6328 u16 16) u80 80),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2883 56),(R Z7257 u104 104),(R u56 Z2883 56),(R u56 Z2883 56)⟩⟩,⟨⟨Z593,(R Z4000 u8 8),Z593,Z593⟩,⟨(R u27 Z1402 27),(R Z4796 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2271 108),(R Z6771 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3137 121),(R (R Z7448 u16 16) u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z768,Z4188,Z768,Z768⟩,⟨(R u27 Z1559 27),Z5169,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2433,Z6907,Z2433,Z2433⟩,⟨(R u56 Z3269 56),Z7735,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3297,Z7786,(R u65 Z23 65)⟩,⟨Z907,Z4272,Z907,Z907⟩,⟨Z1628,Z5376,Z1628,Z1628⟩,⟨Z2541,(R (R Z6943 u16 16) u80 80),Z2541,Z2541⟩⟩,⟨⟨Z176,Z3540,Z176,Z176⟩,⟨(R u86 Z1136 86),Z4516,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u37 Z1882 37),Z6094,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2738 101),Z7131,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z463,Z3773,Z463,Z463⟩,⟨Z1329,Z4672,Z1329,Z1329⟩,⟨Z2152,Z6534,Z2152,Z2152⟩,⟨(R u121 Z2943 121),(R Z7312 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z654,Z4052,Z654,Z654⟩,⟨Z1483,Z4988,Z1483,Z1483⟩,⟨(R u101 Z2322 101),Z6800,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3186,(R (R Z7481 u16 16) u80 80),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3323,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z933,Z4312,Z933,Z933⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5616,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2588 u116 116),Z6991,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z247,Z3602,Z247,Z247⟩,⟨(R u21 Z1161 21),Z4554,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1902 101),Z6245,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2813 56),Z7176,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z497,Z3861,Z497,Z497⟩,⟨(R u27 Z1367 27),Z4728,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2197 108),Z6720,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2975 121),(R (R Z7401 u16 16) u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z689,Z4112,Z689,Z689⟩,⟨Z1516,Z5082,Z1516,Z1516⟩,⟨Z2367,Z6843,Z2367,Z2367⟩,⟨Z3206,Z7537,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3375,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u52 Z999 52),Z4432,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1763,Z5767,Z1763,Z1763⟩,⟨(R Z2645 u116 116),Z7030,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3644,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1200 u85 85),Z4588,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1971 37),(R (R Z6308 u16 16) u80 80),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 (R u52 Z2866 52) 56),Z7205,(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨(R u91 Z546 91),(R Z3974 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1390 91),(R Z4776 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2259 108),Z6754,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R Z3075 u44 44),(R (R Z7433 u16 16) u80 80),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z721 u80 80),Z4156,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1538,Z5147,Z1538,Z1538⟩,⟨Z2404,Z6885,Z2404,Z2404⟩,⟨Z3252,Z7657,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3446,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1038 u116 116),Z4470,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u52 Z1821 52),Z5963,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2662 52),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3710,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1244,Z4630,Z1244,Z1244⟩,⟨(R u121 Z2102 121),(R (R Z6337 u16 16) u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2924 57),(R Z7266 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4008 u8 8),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1422 91),(R Z4828 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2275 108),(R (R Z6779 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3144 121),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4214,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1570 27),Z5176,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2438,Z6915,Z2438,Z2438⟩,⟨(R u56 Z3273 56),(R Z7743 u104 104),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u56 Z3278 56),Z7757,(R u1 Z9 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4234,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1586 91),Z5190,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 Z2467 108),(R Z6924 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z141,Z3491,Z141,Z141⟩,⟨(R u21 Z1055 21),Z4482,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u52 Z1830 52),Z5996,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2667 52),(R (R Z7081 u16 16) u80 80),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z406,Z3722,Z406,Z406⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4644,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2122,(R (R Z6342 u16 16) u80 80),Z2122,Z2122⟩,⟨(R u121 Z2932 121),(R (R Z7293 u16 16) u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z621,(R Z4020 u8 8),Z621,Z621⟩,⟨(R u91 Z1427 91),(R Z4865 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2290 37),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3161,(R (R Z7460 u16 16) u80 80),Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3309,(R Z7807 u104 104),(R u65 Z28 65)⟩,⟨Z913,Z4282,Z913,Z913⟩,⟨Z1641,Z5403,Z1641,Z1641⟩,⟨(R u52 Z2554 52),Z6950,(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨Z186,Z3566,Z186,Z186⟩,⟨(R u86 Z1141 86),Z4526,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u101 Z1890 101),Z6116,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2755 56),Z7139,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨Z478,Z3817,Z478,Z478⟩,⟨Z1347,Z4686,Z1347,Z1347⟩,⟨(R u108 Z2158 108),Z6546,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2948 57),Z7352,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z668,Z4080,Z668,Z668⟩,⟨(R Z1498 u85 85),Z5066,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2342,Z6820,Z2342,Z2342⟩,⟨Z3195,Z7502,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3337,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z967 91),Z4390,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1712,Z5671,Z1712,Z1712⟩,⟨(R Z2593 u116 116),(R Z7001 u104 104),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u86 Z285 86),Z3616,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1181,Z4564,Z1181,Z1181⟩,⟨(R u101 Z1938 101),Z6273,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2853 u120 120),(R (R Z7188 u16 16) u80 80),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z507,Z3873,Z507,Z507⟩,⟨(R u91 Z1378 91),(R Z4756 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2205 108),(R (R Z6733 u16 16) u80 80),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2980 121),(R (R Z7408 u16 16) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z704,Z4126,Z704,Z704⟩,⟨(R Z1526 u22 22),Z5116,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2377,Z6854,Z2377,Z2377⟩,⟨Z3211,(R Z7544 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3384,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u52 Z1008 52),Z4444,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1788,Z5778,Z1788,Z1788⟩,⟨(R u52 Z2651 52),(R Z7045 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z335,Z3665,Z335,Z335⟩,⟨(R u56 Z1219 56),Z4600,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u101 Z1996 101),(R (R Z6316 u16 16) u80 80),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 (R u52 Z2872 52) 56),(R Z7230 u104 104),(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨(R u91 Z557 91),(R Z3984 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1395 27),(R Z4787 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2264 108),Z6761,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3105,(R (R Z7439 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z740,Z4168,Z740,Z740⟩,⟨(R u86 Z1543 86),Z5154,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨Z2421,(R Z6893 u104 104),Z2421,Z2421⟩,⟨Z3262,(R Z7665 u104 104),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u56 Z3282 56),(R Z7770 u104 104),(R u1 Z16 1)⟩,⟨(R u65 Z872 65),Z4248,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1596 91),Z5341,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2511,(R (R Z6934 u16 16) u80 80),Z2511,Z2511⟩⟩,⟨⟨(R Z163 u8 8),Z3517,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4496,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u108 Z1846 108),Z6031,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7090,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u65 Z437 65),Z3746,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4652,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2140 u44 44),(R Z6369 u104 104),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2936 121),(R (R Z7298 u16 16) u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4028 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1446,(R Z4882 u8 8),Z1446,Z1446⟩,⟨(R u101 Z2307 101),(R (R Z6791 u16 16) u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3178,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3314 u120 120),(R Z7817 u104 104),(R u65 Z32 65)⟩,⟨(R u86 Z921 86),Z4292,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1654,Z5550,Z1654,Z1654⟩,⟨Z2573,Z6972,Z2573,Z2573⟩⟩,⟨⟨Z190,Z3574,Z190,Z190⟩,⟨(R u86 (R Z1145 u85 85) 86),Z4536,(R u86 (R Z1145 u85 85) 86),(R u86 (R Z1145 u85 85) 86)⟩,⟨(R u101 Z1894 101),Z6197,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u86 Z2788 86),(R Z7147 u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z485,Z3833,Z485,Z485⟩,⟨Z1354,Z4698,Z1354,Z1354⟩,⟨Z2163,Z6590,Z2163,Z2163⟩,⟨(R u57 Z2952 57),(R Z7362 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z676,Z4090,Z676,Z676⟩,⟨Z1503,Z5075,Z1503,Z1503⟩,⟨(R Z2351 u38 38),Z6826,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3199,Z7509,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3351,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z977 91),Z4410,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1737 u38 38),Z5716,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2604 52),(R Z7010 u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R u86 Z293 86),Z3632,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1193,Z4572,Z1193,Z1193⟩,⟨Z1958,(R (R Z6296 u16 16) u80 80),Z1958,Z1958⟩,⟨(R Z2857 u120 120),(R (R Z7193 u16 16) u80 80),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z511,Z3878,Z511,Z511⟩,⟨(R u91 Z1382 91),(R Z4763 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2252 108),(R Z6740 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7424 u16 16) u80 80),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z714,Z4140,Z714,Z714⟩,⟨Z1530,Z5127,Z1530,Z1530⟩,⟨Z2381,(R Z6860 u104 104),Z2381,Z2381⟩,⟨Z3236,Z7643,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3432,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1021,Z4452,Z1021,Z1021⟩,⟨Z1812,Z5850,Z1812,Z1812⟩,⟨(R u52 Z2655 52),(R Z7060 u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z349,Z3689,Z349,Z349⟩,⟨(R u86 Z1230 86),Z4612,(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨(R u101 Z2000 101),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 (R u52 Z2877 52) 56),Z7242,(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z3994 u8 8),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1399 27),(R Z4792 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2268 108),Z6768,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3118 57),(R (R Z7444 u16 16) u80 80),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z764,Z4182,Z764,Z764⟩,⟨Z1549,Z5162,Z1549,Z1549⟩,⟨Z2430,(R (R Z6902 u16 16) u80 80),Z2430,Z2430⟩,⟨(R u56 Z3266 56),Z7691,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3293,(R Z7775 u104 104),(R u65 Z20 65)⟩,⟨(R Z904 u22 22),Z4264,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1606,Z5357,Z1606,Z1606⟩,⟨(R u121 Z2529 121),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z167 u8 8),Z3525,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u86 Z1133 86),Z4510,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6070 u104 104),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u101 Z2729 101),Z7122,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z455,Z3754,Z455,Z455⟩,⟨Z1321,Z4666,Z1321,Z1321⟩,⟨(R u108 Z2145 108),Z6383,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2940 121),(R (R Z7304 u16 16) u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z645,(R Z4042 u8 8),Z645,Z645⟩,⟨(R u21 Z1467 21),(R Z4891 u8 8),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u101 Z2316 101),Z6796,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3182,(R (R Z7477 u16 16) u80 80),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3319,Z7852,(R u1 Z36 1)⟩,⟨(R u86 Z926 86),Z4306,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R Z1658 u80 80),Z5607,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2585,Z6979,Z2585,Z2585⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3589,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1151 21),Z4548,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1898 101),(R (R Z6234 u16 16) u80 80),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2800 u120 120),Z7170,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z492,Z3858,Z492,Z492⟩,⟨Z1358,Z4722,Z1358,Z1358⟩,⟨(R Z2191 u44 44),Z6684,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z2956 57),Z7396,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z680,Z4102,Z680,Z680⟩,⟨Z1510,Z5079,Z1510,Z1510⟩,⟨Z2361,Z6837,Z2361,Z2361⟩,⟨Z3203,Z7526,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3359,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z985,Z4426,Z985,Z985⟩,⟨Z1760,Z5751,Z1760,Z1760⟩,⟨(R Z2641 u116 116),(R Z7015 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z320,Z3639,Z320,Z320⟩,⟨(R Z1197 u85 85),Z4584,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1962 37),(R (R Z6304 u16 16) u80 80),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2862 56),(R (R Z7199 u16 16) u80 80),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3882,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),(R Z4768 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2256 108),Z6750,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7429 u16 16) u80 80),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z718 u80 80),Z4148,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u86 Z1535 86),Z5138,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2392,Z6881,Z2392,Z2392⟩,⟨Z3245,Z7649,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3441,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1032,Z4464,Z1032,Z1032⟩,⟨Z1817,Z5946,Z1817,Z1817⟩,⟨(R u56 (R u52 Z2659 52) 56),(R (R Z7071 u16 16) u80 80),(R u56 (R u52 Z2659 52) 56),(R u56 (R u52 Z2659 52) 56)⟩⟩,⟨⟨Z382,Z3696,Z382,Z382⟩,⟨(R u86 Z1238 86),Z4620,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u121 Z2093 121),(R (R Z6329 u16 16) u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2915 57),Z7259,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4002 u8 8),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1403 27),(R Z4797 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2272 108),Z6776,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3138 121),(R (R Z7450 u16 16) u80 80),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z770,Z4190,Z770,Z770⟩,⟨(R u27 Z1560 27),Z5171,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2434,(R Z6909 u104 104),Z2434,Z2434⟩,⟨Z3270,Z7738,Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3300,Z7794,(R u65 Z24 65)⟩,⟨(R Z908 u22 22),Z4274,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1629 u16 16),Z5377,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u52 Z2544 52),(R (R Z6944 u16 16) u80 80),(R u52 Z2544 52),(R u52 Z2544 52)⟩⟩,⟨⟨Z181,Z3545,Z181,Z181⟩,⟨(R u86 Z1137 86),Z4518,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u37 Z1883 37),Z6096,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2740 101),Z7134,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z465,Z3799,Z465,Z465⟩,⟨Z1330,Z4674,Z1330,Z1330⟩,⟨(R u108 Z2154 108),(R Z6537 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2944 121),Z7319,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z656,Z4058,Z656,Z656⟩,⟨Z1489,Z5010,Z1489,Z1489⟩,⟨Z2325,Z6801,Z2325,Z2325⟩,⟨Z3187,(R (R Z7482 u16 16) u80 80),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3325,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,Z4376,Z936,Z936⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5623,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2589 u116 116),(R Z6993 u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3603,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1163 21),Z4556,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1903 101),Z6249,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2815 56),Z7177,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z499,Z3863,Z499,Z499⟩,⟨(R u27 Z1368 27),Z4732,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2198 108),Z6722,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2976 121),(R (R Z7402 u16 16) u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z690,Z4114,Z690,Z690⟩,⟨Z1519,Z5083,Z1519,Z1519⟩,⟨Z2368,Z6847,Z2368,Z2368⟩,⟨Z3207,Z7538,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z88,Z3376,Z88,Z88⟩,⟨Z1001,Z4434,Z1001,Z1001⟩,⟨Z1765,Z5773,Z1765,Z1765⟩,⟨Z2646,Z7034,Z2646,Z2646⟩⟩,⟨⟨(R Z326 u5 5),Z3645,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1201,Z4590,Z1201,Z1201⟩,⟨(R u37 Z1972 37),(R (R Z6310 u16 16) u80 80),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2867 56),(R Z7207 u104 104),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u91 Z548 91),(R Z3976 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),(R Z4777 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2260 108),Z6755,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u108 Z3090 108),(R (R Z7434 u16 16) u80 80),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z722,Z4160,Z722,Z722⟩,⟨Z1539,Z5148,Z1539,Z1539⟩,⟨Z2406,(R (R Z6886 u16 16) u80 80),Z2406,Z2406⟩,⟨Z3257,Z7658,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3447,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1039 u116 116),Z4472,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1822,(R (R Z5969 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u52 Z2663 52),(R (R Z7076 u16 16) u80 80),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R Z402 u104 104),Z3713,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R Z1252 u120 120),Z4632,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u121 Z2106 121),(R (R Z6338 u16 16) u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2928 57),(R Z7267 u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4010 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1423 91),(R Z4836 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2276,(R (R Z6781 u16 16) u80 80),Z2276,Z2276⟩,⟨(R u121 Z3149 121),(R (R Z7455 u16 16) u80 80),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4216,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1571 27),Z5177,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2443,Z6916,Z2443,Z2443⟩,⟨Z3274,(R Z7745 u104 104),Z3274,Z3274⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34429 ok34429)
