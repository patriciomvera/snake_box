import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s26167 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424627) (lf 57349) (lf 57349)) (node (lf 53328528793629) (lf 81369229582356) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592287) (lf 720654010268516366) (lf 4362592287) (lf 4362592287)) (lf 974931)) (node (node (lf 7379454317793767399558) (lf 837768496401563700) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11342766243) (lf 557107) (lf 11342766243) (lf 11342766243)) (node (lf 13490512009) (lf 122055723565076) (lf 13490512009) (lf 13490512009)) (lf 68727329235005)) (node (node (lf 7822230220957683957892) (lf 7822203199355556839452) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 131403519221903) (lf 666607517010395144) (lf 131403519221903) (lf 131403519221903)) (node (lf 16711950537) (lf 8781650066171335786528) (lf 16711950537) (lf 16711950537)) (lf 3227913)) (node (node (lf 15944730714125) (lf 9297996777246626889772) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515671) (lf 81367887151116) (lf 1515671) (lf 1515671)) (node (lf 140752589668512) (lf 108857825738820) (lf 140752589668512) (lf 140752589668512)) (lf 3309885))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 106113677893777) (lf 792721498770374688) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356260913) (lf 78070694838286) (lf 35738356260913) (lf 35738356260913)) (lf 2007157)) (node (node (lf 86871083442310) (lf 1117002668415320136) (lf 86871083442310) (lf 86871083442310)) (node (lf 31338833158153) (lf 6174670899) (lf 31338833158153) (lf 31338833158153)) (node (lf 1513262256791076936) (lf 10335256602) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 140204578824415)) (node (node (lf 7895918115861830975622) (lf 8412553052910864777244) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3288703017) (lf 8191075019440519381000) (lf 3288703017) (lf 3288703017)) (node (lf 68725987057749) (lf 11006410788) (lf 68725987057749) (lf 68725987057749)) (lf 3522835)) (node (node (lf 88521223397525) (lf 9371954901322555981888) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362543129) (lf 87965493886988) (lf 4362543129) (lf 4362543129)) (node (lf 15369789605) (lf 17180917828) (lf 15369789605) (lf 15369789605)) (lf 3195211))) (node (node (node (lf 1543577607) (lf 810733704497758236) (lf 1543577607) (lf 1543577607)) (node (lf 1368227) (lf 891811143516471332) (lf 1368227) (lf 1368227)) (node (lf 141300197630113) (lf 6051252713483388846100) (lf 141300197630113) (lf 141300197630113)) (lf 16980549813)) (node (node (lf 5570207763) (lf 8264916047727113371672) (lf 5570207763) (lf 5570207763)) (node (lf 828759099802157192) (lf 140754065293404) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14295916693) (lf 6493992592248802672672) (lf 14295916693) (lf 14295916693)) (lf 8658083905)) (node (node (lf 10805780631) (lf 9150539909450900865052) (lf 10805780631) (lf 10805780631)) (node (lf 434227) (lf 74772965195784) (lf 434227) (lf 434227)) (node (lf 105785658228184424664186958) (lf 11811651632) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3490079)) (node (node (lf 34636696870927) (lf 74772159815688) (lf 34636696870927) (lf 34636696870927)) (node (lf 67624059232283) (lf 11811553292) (lf 67624059232283) (lf 67624059232283)) (node (lf 1630370142700265570) (lf 140746079043664) (lf 1630370142700265570) (lf 1630370142700265570)) (lf 3539287))) (node (node (node (lf 1122313) (lf 774711504548495400) (lf 1122313) (lf 1122313)) (node (lf 125906229469349) (lf 11811577904) (lf 125906229469349) (lf 125906229469349)) (node (lf 98530627489893313900199942) (lf 9932603412) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 17249018101)) (node (node (lf 83418980840616371656237074) (lf 6862945485923151052828) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11879686309) (lf 74772964802568) (lf 11879686309) (lf 11879686309)) (node (lf 15101255893) (lf 10737909792) (lf 15101255893) (lf 15101255893)) (lf 1157564759124410592)) (node (node (lf 85232590831888008332066826) (lf 6641602572536254922782) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 828761849185206420) (lf 9127559176) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 70925010329693) (lf 122057602613296) (lf 70925010329693) (lf 70925010329693)) (lf 3211569)) (node (node (lf 122608365609119) (lf 1466380) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738221977645) (lf 130849266335756) (lf 35738221977645) (lf 35738221977645)) (lf 140203773452463) (lf 3457381)))) (node (node (node (node (lf 548871) (lf 3375481) (lf 548871) (lf 548871)) (node (lf 53330676293657) (lf 9932529684) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341855) (lf 738668408778031118) (lf 8523341855) (lf 8523341855)) (lf 811059)) (node (node (lf 221195) (lf 864793392700719162) (lf 221195) (lf 221195)) (node (lf 11745419427) (lf 130853897093188) (lf 11745419427) (lf 11745419427)) (node (lf 5436465223) (lf 720660606801412122) (lf 5436465223) (lf 5436465223)) (lf 17249050869)) (node (node (lf 1677910023) (lf 9150368772665060474908) (lf 1677910023) (lf 1677910023)) (node (lf 16040583343) (lf 693629114774667272) (lf 16040583343) (lf 16040583343)) (node (lf 1117010369560772760) (lf 792723698934480932) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 3178765)) (node (node (lf 51129237069837) (lf 9371810775139363586092) (lf 51129237069837) (lf 51129237069837)) (node (lf 1466519) (lf 1153002877057400844) (lf 1466519) (lf 1466519)) (node (lf 6778806307) (lf 122052099571780) (lf 6778806307) (lf 6778806307)) (lf 3178821))) (node (node (node (lf 1409392645) (lf 3473791) (lf 1409392645) (lf 1409392645)) (node (lf 123705863905425) (lf 98417028759584) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738222010401) (lf 78071500242958) (lf 35738222010401) (lf 35738222010401)) (lf 8121131061)) (node (node (lf 88520417992841) (lf 1144031962760986710) (lf 88520417992841) (lf 88520417992841)) (node (lf 97318121824421) (lf 655411) (lf 97318121824421) (lf 97318121824421)) (node (lf 102157552558725185994768402) (lf 891797393983979546) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 9445881521099733975230)) (node (node (lf 31338296188949) (lf 7379562406379015110684) (lf 31338296188949) (lf 31338296188949)) (node (lf 106114751783081) (lf 738665110243147784) (lf 106114751783081) (lf 106114751783081)) (node (lf 12839492374438441861204) (lf 108862657576996) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3375385)) (node (node (lf 10537353364) (lf 9298167929425630068808) (lf 10537353364) (lf 10537353364)) (node (lf 12953526453) (lf 999887084514967564) (lf 12953526453) (lf 12953526453)) (node (lf 61029808365639) (lf 1071965570347958342) (lf 61029808365639) (lf 61029808365639)) (lf 3244369))) (node (node (node (lf 2617368583) (lf 954848892573876252) (lf 2617368583) (lf 2617368583)) (node (lf 55528357404707) (lf 999889283538378788) (lf 55528357404707) (lf 55528357404707)) (node (lf 1153027620231053472) (lf 738671706776043540) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 991351)) (node (node (lf 10403094675) (lf 6862900449926877265948) (lf 10403094675) (lf 10403094675)) (node (lf 11678351522) (lf 1153057309192093790) (lf 11678351522) (lf 11678351522)) (node (lf 12618104422856248672326) (lf 738678305993293856) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 8658067553)) (node (node (lf 10805780629) (lf 9371909845535072895004) (lf 10805780629) (lf 10805780629)) (node (lf 1482931) (lf 74772965261320) (lf 1482931) (lf 1482931)) (node (lf 105785658228184424395685918) (lf 1071953475719954480) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3326241)) (node (node (lf 86440483642843358226989070) (lf 9127780360) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 16845856923) (lf 6174507020) (lf 16845856923) (lf 16845856923)) (node (lf 16913301676) (lf 17180917840) (lf 16913301676) (lf 16913301676)) (lf 3342685))) (node (node (node (lf 9740205143286557491204) (lf 963862688898400296) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 125906229436549) (lf 7986511932) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023044231) (lf 1071938082557165588) (lf 127008023044231) (lf 127008023044231)) (lf 2056315)) (node (node (lf 99516339626131) (lf 9150341751067296202780) (lf 99516339626131) (lf 99516339626131)) (node (lf 61026184060943) (lf 1152996279987568648) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101255881) (lf 999887084515262496) (lf 15101255881) (lf 15101255881)) (lf 1157563659344150720)) (node (node (lf 102814874558611) (lf 8265006128515753967656) (lf 102814874558611) (lf 102814874558611)) (node (lf 1098977826827436180) (lf 8781650052977196253192) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 70925010329633) (lf 557116) (lf 70925010329633) (lf 70925010329633)) (lf 3522869)) (node (node (lf 122606218076303) (lf 140754065293324) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311917) (lf 130849266434060) (lf 68723839311917) (lf 68723839311917)) (lf 17047609518) (lf 3457383)))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 1106053) (lf 1106053)) (node (lf 88521357631633) (lf 792718200235491354) (lf 88521357631633) (lf 88521357631633)) (node (lf 17114341567) (lf 792711605917188110) (lf 17114341567) (lf 17114341567)) (lf 2007267)) (node (node (lf 9887652997285959254020) (lf 1008911879311720512) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15503515783) (lf 135802974240838) (lf 15503515783) (lf 15503515783)) (node (lf 6375989319) (lf 90170288537626) (lf 6375989319) (lf 6375989319)) (lf 115457138711704186634747966)) (node (node (lf 10268893331) (lf 7084360458003596869660) (lf 10268893331) (lf 10268893331)) (node (lf 8781505959783715618958) (lf 8781343808202534502408) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6241869907) (lf 96768029491236) (lf 6241869907) (lf 6241869907)) (lf 3293453)) (node (node (lf 51129505521685) (lf 7084387492795500675124) (lf 51129505521685) (lf 51129505521685)) (node (lf 1368215) (lf 891797393312530444) (lf 1368215) (lf 1368215)) (node (lf 126459139874978) (lf 122052099670084) (lf 126459139874978) (lf 126459139874978)) (lf 3293509))) (node (node (node (lf 4630683653) (lf 774702708455473176) (lf 4630683653) (lf 4630683653)) (node (lf 8265006124671624773784) (lf 10737836064) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862469153) (lf 1071934784022478862) (lf 70922862469153) (lf 70922862469153)) (lf 7852564565)) (node (node (lf 792721505079378056) (lf 1135043455203901560) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 97318121808009) (lf 140746078945331) (lf 97318121808009) (lf 97318121808009)) (node (lf 117661972979858) (lf 10335420442) (lf 117661972979858) (lf 117661972979858)) (lf 70927023841401)) (node (node (lf 10330428900450345598996) (lf 9298023790048298139676) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106114751733905) (lf 90169080578056) (lf 106114751733905) (lf 106114751733905)) (node (lf 12839492374438441811996) (lf 11006509092) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3490073)) (node (node (lf 18144022454287) (lf 135798812934152) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526441) (lf 90164517175308) (lf 12953526441) (lf 12953526441)) (node (lf 131407143297191) (lf 122059079008326) (lf 131407143297191) (lf 131407143297191)) (lf 3391829))) (node (node (node (lf 10134560903) (lf 1035913685866692636) (lf 10134560903) (lf 10134560903)) (node (lf 88255274378863047984037892) (lf 891809487940640816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 680003) (lf 8781388850795878055956) (lf 680003) (lf 680003)) (lf 2040055)) (node (node (lf 14161240211) (lf 7895918118056491204636) (lf 14161240211) (lf 14161240211)) (node (lf 1417261) (lf 17180917811) (lf 1417261) (lf 1417261)) (node (lf 14967038163) (lf 9445471644047699640352) (lf 14967038163) (lf 14967038163)) (lf 8657838145)) (node (node (lf 101715631349897) (lf 9371954881531346681884) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 8191246156226359771144) (lf 1482805) (lf 1482805)) (node (lf 140202699579551) (lf 108863462883376) (lf 140202699579551) (lf 140202699579551)) (lf 3375401)) (node (node (lf 88521357615255) (lf 98417296834572) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026781) (lf 557068) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449960495) (lf 17180917852) (lf 7449960495) (lf 7449960495)) (lf 3318163))) (node (node (node (lf 92918464454791) (lf 810742500590780460) (lf 92918464454791) (lf 92918464454791)) (node (lf 8412526037914533249156) (lf 6174507059) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575462789254) (lf 81370035126292) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 8255135803)) (node (node (lf 99516071190661) (lf 6862963500321660567580) (lf 99516071190661) (lf 99516071190661)) (node (lf 91277957943850287122137102) (lf 7305550239107557474312) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430052505) (lf 891800692518862880) (lf 14430052505) (lf 14430052505)) (lf 3252619)) (node (node (lf 102265185861787) (lf 9298059825442386935848) (lf 102265185861787) (lf 102265185861787)) (node (lf 516147) (lf 792711602964119564) (lf 516147) (lf 516147)) (node (lf 70925010214945) (lf 1071965570347876412) (lf 70925010214945) (lf 70925010214945)) (lf 3473719)) (node (node (lf 7010483411371519295630) (lf 9530433550) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570810909) (lf 15972810764) (lf 68723570810909) (lf 68723570810909)) (lf 7449747505) (lf 3441003)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 106113677910161) (lf 135800021450778) (lf 106113677910161) (lf 106113677910161)) (node (lf 12819226783) (lf 78069889466382) (lf 12819226783) (lf 12819226783)) (lf 2056403)) (node (node (lf 9961593105864873598986) (lf 1144019868133081152) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 22542605918217) (lf 13289021510) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989263) (lf 96767358402586) (lf 6375989263) (lf 6375989263)) (lf 141304358985951)) (node (node (lf 14429642899) (lf 9297969746852769595420) (lf 14429642899) (lf 14429642899)) (node (lf 3288719405) (lf 720650711733633032) (lf 3288719405) (lf 3288719405)) (node (lf 8255168603) (lf 11006345252) (lf 8255168603) (lf 8255168603)) (lf 3244303)) (node (node (lf 33537050976269) (lf 8265042170506912530496) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362543157) (lf 1153006175592333324) (lf 4362543157) (lf 4362543157)) (node (lf 1603345245797105700) (lf 14898937924) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3227975))) (node (node (node (lf 11074183301) (lf 711654512695427100) (lf 11074183301) (lf 11074183301)) (node (lf 1335331) (lf 1112519960582537248) (lf 1335331) (lf 1335331)) (node (lf 141300197744801) (lf 140747018862606) (lf 141300197744801) (lf 141300197744801)) (lf 16712114405)) (node (node (lf 792721505079378056) (lf 6641530511643681980440) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 828759099802173604) (lf 1466460) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 51132995510293) (lf 1153006175592874010) (lf 51132995510293) (lf 51132995510293)) (lf 8658083961)) (node (node (lf 88520954929301) (lf 9298059818845317169180) (lf 88520954929301) (lf 88520954929301)) (node (lf 864788446912544912) (lf 792708306576998408) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332690001951) (lf 122056797306916) (lf 53332690001951) (lf 53332690001951)) (lf 3326235)) (node (node (lf 34636831121423) (lf 720650710592782344) (lf 34636831121423) (lf 34636831121423)) (node (lf 16711622825) (lf 891809487940616204) (lf 16711622825) (lf 16711622825)) (node (lf 1108016365720617126) (lf 9445804931310846591046) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408215))) (node (node (node (lf 11208351879) (lf 864777999537930270) (lf 11208351879) (lf 11208351879)) (node (lf 125905424130211) (lf 96763197677616) (lf 125905424130211) (lf 125905424130211)) (node (lf 11953940559313576148996) (lf 792714904452071444) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1693423836756623476)) (node (node (lf 46731190542357) (lf 9297870667660967264284) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538124849165) (lf 693629111150673928) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430036119) (lf 96767761055776) (lf 14430036119) (lf 14430036119)) (lf 141304358969537)) (node (node (lf 6789122479188201341064) (lf 9298275991627431346204) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 93091568025198314593337364) (lf 999873890375827464) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1144037465621446814) (lf 11811815472) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3440943)) (node (node (lf 88521357582479) (lf 16576544780) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860085) (lf 13288128524) (lf 68723570860085) (lf 68723570860085)) (lf 7449731119) (lf 3490145))) (node (node (node (lf 6198790635083801870468) (lf 1008900884195442732) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 2751782947) (lf 974908) (lf 2751782947) (lf 2751782947)) (node (lf 40136939708425) (lf 1153002877057892372) (lf 40136939708425) (lf 40136939708425)) (lf 139654890217658)) (node (node (lf 6641530511650192507012) (lf 7895981168451274506268) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 8781289765007005958152) (lf 16040468655) (lf 16040468655)) (node (lf 15101239449) (lf 10738073632) (lf 15101239449) (lf 15101239449)) (lf 3383707)) (node (node (lf 18143888236565) (lf 6862999537914772619308) (lf 18143888236565) (lf 18143888236565)) (node (lf 93696104730989123072213014) (lf 1071934784021839884) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 17248821471) (lf 14898937916) (lf 17248821471) (lf 17248821471)) (lf 3391803)) (node (node (lf 8191210140627843072142) (lf 792714901700608020) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 95509714816837451367415836) (lf 81373390077966) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 202317522141232) (lf 3457393))))) (node (node (node (node (node (lf 155653) (lf 3473779) (lf 155653) (lf 155653)) (node (lf 35736342749209) (lf 81371847065620) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341883) (lf 87970459942926) (lf 8523341883) (lf 8523341883)) (lf 1007699)) (node (node (lf 7379454317793767399556) (lf 864790094165835828) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11745435815) (lf 1466436) (lf 11745435815) (lf 11745435815)) (node (lf 13490503816) (lf 9445732846229017837588) (lf 13490503816) (lf 13490503816)) (lf 14020102025499227619420)) (node (node (lf 7822230220957885309060) (lf 7895990175650529263644) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11745419407) (lf 81372987424776) (lf 11745419407) (lf 11745419407)) (node (lf 16711753881) (lf 130852622024736) (lf 16711753881) (lf 16711753881)) (lf 3260681)) (node (node (lf 33537051025429) (lf 8265006130714777223212) (lf 33537051025429) (lf 33537051025429)) (node (lf 2023609) (lf 81369229328396) (lf 2023609) (lf 2023609)) (node (lf 1859683) (lf 13288128580) (lf 1859683) (lf 1859683)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 123705863938193) (lf 87964957171744) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738356260897) (lf 9530015758) (lf 35738356260897) (lf 35738356260897)) (lf 8389599349)) (node (node (lf 95667176464518) (lf 1135017066924834888) (lf 95667176464518) (lf 95667176464518)) (node (lf 10920724719606218145828) (lf 16576643152) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 5839167571) (lf 1071941381091983386) (lf 5839167571) (lf 5839167571)) (lf 140204578824383)) (node (node (lf 1253401) (lf 9150422815860589019164) (lf 1253401) (lf 1253401)) (node (lf 4362477613) (lf 87970057289736) (lf 4362477613) (lf 4362477613)) (node (lf 53332555767837) (lf 1071946878650187812) (lf 53332555767837) (lf 53332555767837)) (lf 3227925)) (node (node (lf 87971467575444) (lf 9298276011418640646208) (lf 87971467575444) (lf 87971467575444)) (node (lf 3825541145) (lf 891800691847462924) (lf 3825541145) (lf 3825541145)) (node (lf 16443547813) (lf 108857825820742) (lf 16443547813) (lf 16443547813)) (lf 3342667))) (node (node (node (lf 2617319431) (lf 837755302262030364) (lf 2617319431) (lf 2617319431)) (node (lf 1859747) (lf 90165322604580) (lf 1859747) (lf 1859747)) (node (lf 869299194036617376) (lf 720657309608706068) (lf 869299194036617376) (lf 869299194036617376)) (lf 16443547861)) (node (node (lf 1812127763) (lf 6198817663272125448220) (lf 1812127763) (lf 1812127763)) (node (lf 12550791341) (lf 14898937907) (lf 12550791341) (lf 12550791341)) (node (lf 16443416725) (lf 738678303845810208) (lf 16443416725) (lf 16443416725)) (lf 8658067577)) (node (node (lf 10268893321) (lf 9298113862040845713436) (lf 10268893321) (lf 10268893321)) (node (lf 483379) (lf 9127297032) (lf 483379) (lf 483379)) (node (lf 105784551419033653416149022) (lf 96762392510512) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178785)) (node (node (lf 52228882915343) (lf 999873890375589896) (lf 52228882915343) (lf 52228882915343)) (node (lf 11585104751532957909018) (lf 1071953475719790604) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2072805) (lf 14898937936) (lf 2072805) (lf 2072805)) (lf 3178845))) (node (node (node (lf 40133852209159) (lf 783718703803252776) (lf 40133852209159) (lf 40133852209159)) (node (lf 125905424130181) (lf 12013928496) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217785703672605851654) (lf 1071938082557100052) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16712114361)) (node (node (lf 83418980840616371454885892) (lf 7084306414808068325404) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1433647) (lf 999873890375270408) (lf 1433647) (lf 1433647)) (node (lf 14430150857) (lf 1071944679626866720) (lf 14430150857) (lf 14430150857)) (lf 1157564759124410560)) (node (node (lf 85232590957989897477251082) (lf 8264925063722461151272) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1098979476296319140) (lf 1071931485487595528) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332690051105) (lf 130853695766576) (lf 53332690051105) (lf 53332690051105)) (lf 3309873)) (node (node (lf 87421577519247) (lf 974860) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221977629) (lf 140746078945292) (lf 35738221977629) (lf 35738221977629)) (lf 17047609574) (lf 3359079)))) (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (node (lf 10625756950164884652056) (lf 12013699092) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575611) (lf 90169483231246) (lf 12953575611) (lf 12953575611)) (lf 111830139851395718072385586)) (node (node (lf 1206980094170578948) (lf 1135009370343440442) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 15503515811) (lf 108857020432435) (lf 15503515811) (lf 15503515811)) (node (lf 6376005711) (lf 720660608948895770) (lf 6376005711) (lf 6376005711)) (lf 140754468946164)) (node (node (lf 5838675991) (lf 9297942725255005323292) (lf 5838675991) (lf 5838675991)) (node (lf 16040452239) (lf 693629115579973640) (lf 16040452239) (lf 16040452239)) (node (lf 1117015867253129368) (lf 7305703376888051138596) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3195149)) (node (node (lf 51131384569883) (lf 9298276000423524368428) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564839) (lf 720660604922314764) (lf 1564839) (lf 1564839)) (node (lf 7181492323) (lf 655428) (lf 7181492323) (lf 7181492323)) (lf 3195205))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 123708011454617) (lf 87968916832288) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738221944865) (lf 9530114062) (lf 35738221944865) (lf 35738221944865)) (lf 8389566565)) (node (node (lf 97316511015049) (lf 1117015862554853472) (lf 97316511015049) (lf 97316511015049)) (node (lf 92919941079177) (lf 1466448) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430150867) (lf 108861986488346) (lf 14430150867) (lf 14430150867)) (lf 9445881518900173848766)) (node (node (lf 31337759285257) (lf 7822284264148849655836) (lf 31337759285257) (lf 31337759285257)) (node (lf 97318524493969) (lf 7305649318299359805448) (lf 97318524493969) (lf 97318524493969)) (node (lf 12839366271999406669852) (lf 8781541981979301953572) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3408153)) (node (node (lf 10738704532) (lf 9298276029010826690656) (lf 10738704532) (lf 10738704532)) (node (lf 12416622761) (lf 10737680396) (lf 12416622761) (lf 12416622761)) (node (lf 61029808136231) (lf 999907975236386886) (lf 61029808136231) (lf 61029808136231)) (lf 3260753))) (node (node (node (lf 4764852231) (lf 963856091828633628) (lf 4764852231) (lf 4764852231)) (node (lf 55528357437477) (lf 11006271524) (lf 55528357437477) (lf 55528357437477)) (node (lf 1153027619828400288) (lf 738671707312914452) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 1040503)) (node (node (lf 14161191059) (lf 7084261378811794538524) (lf 14161191059) (lf 14161191059)) (node (lf 12483674284) (lf 15972810803) (lf 12483674284) (lf 12483674284)) (node (lf 12618104422856248672278) (lf 8191093047033168429088) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8658067521)) (node (node (lf 101715094446217) (lf 8412724189696705167388) (lf 101715094446217) (lf 101715094446217)) (node (lf 1532083) (lf 9127362568) (lf 1532083) (lf 1532083)) (node (lf 140202833862871) (lf 891809488611885104) (lf 140202833862871) (lf 140202833862871)) (lf 3195173)) (node (node (lf 86441664369572614550798358) (lf 16577003528) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1126004372998078618) (lf 491532) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1957999) (lf 14898937948) (lf 1957999) (lf 1957999)) (lf 3162463))) (node (node (node (lf 9740205152082650513412) (lf 1008898685172187176) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 6641602578041397330052) (lf 108856349261875) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 126458200129735) (lf 1153002877057794068) (lf 126458200129735) (lf 126458200129735)) (lf 8523849851)) (node (node (lf 117108525670547) (lf 9297915703657241051164) (lf 117108525670547) (lf 117108525670547)) (node (lf 61026049777679) (lf 5682236760618164142088) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711950551) (lf 10737975328) (lf 16711950551) (lf 16711950551)) (lf 3162371)) (node (node (lf 102815008776339) (lf 7822320299542938452008) (lf 102815008776339) (lf 102815008776339)) (node (lf 466995) (lf 9445732839631948070920) (lf 466995) (lf 466995)) (node (lf 70925010313297) (lf 130849266237500) (lf 70925010313297) (lf 70925010313297)) (lf 3359031)) (node (node (lf 122608365592731) (lf 806234502782550030) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723839311901) (lf 140746079043596) (lf 68723839311901) (lf 68723839311901)) (lf 139654017630382) (lf 3506535)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 106113677910173) (lf 84666422288410) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325103) (lf 8191147080333092323342) (lf 12819325103) (lf 12819325103)) (lf 2056439)) (node (node (lf 1171471) (lf 1026926277821235264) (lf 1171471) (lf 1171471)) (node (lf 8486285992611741450374) (lf 108863664390214) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731143) (lf 7305703371390492999706) (lf 7449731143) (lf 7449731143)) (lf 115457138711704186634616894)) (node (node (lf 10671562903) (lf 7822230220953321111580) (lf 10671562903) (lf 10671562903)) (node (lf 1450033) (lf 9445426594857286320136) (lf 1450033) (lf 1450033)) (node (lf 8255152219) (lf 90164517371940) (lf 8255152219) (lf 8255152219)) (lf 3326221)) (node (node (lf 33537319477261) (lf 9297996781644673400884) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023591) (lf 84667764260876) (lf 2023591) (lf 2023591)) (node (lf 1876069) (lf 753732) (lf 1876069) (lf 1876069)) (lf 3342661))) (node (node (node (lf 4630814725) (lf 864774701003046936) (lf 4630814725) (lf 4630814725)) (node (lf 8265006124671624773776) (lf 12013797408) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96718788228421268019740704) (lf 122055320911886) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 7852564533)) (node (node (lf 87970662170760) (lf 1144050654458658936) (lf 87970662170760) (lf 87970662170760)) (node (lf 101716168319113) (lf 140746079264848) (lf 101716168319113) (lf 101716168319113)) (node (lf 1744981) (lf 1071941381092147226) (lf 1744981) (lf 1744981)) (lf 8658083965)) (node (node (lf 10330428896601853558792) (lf 9371810766343270563868) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7084346957107568115856) (lf 8781388844198808289288) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1826911) (lf 1071946878650286116) (lf 1826911) (lf 1826911)) (lf 3162395)) (node (node (lf 52229017165851) (lf 639585921863368712) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953526425) (lf 90165322481676) (lf 12953526425) (lf 12953526425)) (node (lf 1108016365720846534) (lf 8781650087062056714310) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3473749))) (node (node (node (lf 11208302727) (lf 1116978479159509020) (lf 11208302727) (lf 11208302727)) (node (lf 88255274414891845003001860) (lf 891809491229130800) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042054213) (lf 792714902841458708) (lf 55531042054213) (lf 55531042054213)) (lf 2089207)) (node (node (lf 7748434236364146507923) (lf 8264852999531353325596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538393350181) (lf 17181892736) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134471) (lf 792721499911225376) (lf 14430134471) (lf 14430134471)) (lf 141304359002361)) (node (node (lf 10805780617) (lf 9150611967044938924060) (lf 10805780617) (lf 10805780617)) (node (lf 33538930286629) (lf 108860778528776) (lf 33538930286629) (lf 33538930286629)) (node (lf 139653010940118) (lf 8781541988576371720240) (lf 139653010940118) (lf 139653010940118)) (lf 3408169)) (node (node (lf 88521357615247) (lf 96760446189580) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311931) (lf 130849266237452) (lf 68723839311931) (lf 68723839311931)) (node (lf 8523735143) (lf 130856782774366) (lf 8523735143) (lf 8523735143)) (lf 3342687))) (node (node (node (lf 92919001391241) (lf 837764098355052588) (lf 92919001391241) (lf 92919001391241)) (node (lf 8412526040113556504708) (lf 122052099407923) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126458200121478) (lf 999880487445594132) (lf 126458200121478) (lf 126458200121478)) (lf 17114833147)) (node (node (lf 117110136316053) (lf 7084324429206577840156) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 639585920051429384) (lf 11879702695) (lf 11879702695)) (node (lf 16711868569) (lf 108862389141536) (lf 16711868569) (lf 16711868569)) (lf 3514795)) (node (node (lf 102265051635858) (lf 8265096200508301541416) (lf 102265051635858) (lf 102265051635858)) (node (lf 417831) (lf 78069352218636) (lf 417831) (lf 417831)) (node (lf 12987084341976450695200) (lf 655420) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3506487)) (node (node (lf 8191075032088930599054) (lf 16577052686) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570745373) (lf 17180917772) (lf 68723570745373) (lf 68723570745373)) (lf 8657707057) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (node (lf 123705863954577) (lf 84668569772058) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114325167) (lf 78071500079118) (lf 17114325167) (lf 17114325167)) (lf 2056371)) (node (node (lf 96216999387271) (lf 1008916277358231624) (lf 96216999387271) (lf 96216999387271)) (node (lf 26940786663433) (lf 13288529990) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731087) (lf 84666959233050) (lf 7449731087) (lf 7449731087)) (lf 141304358887647)) (node (node (lf 10671546503) (lf 7084387479601361141788) (lf 10671546503) (lf 10671546503)) (node (lf 35737416622121) (lf 7305631303900850290696) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376087579) (lf 891802890871013412) (lf 6376087579) (lf 6376087579)) (lf 3260687)) (node (node (lf 51129237020685) (lf 9298059838636526469184) (lf 51129237020685) (lf 51129237020685)) (node (lf 3825639449) (lf 738678302235164684) (lf 3825639449) (lf 3825639449)) (node (lf 1603336999258325028) (lf 1071978764487606340) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342663))) (node (node (node (lf 90169886703749) (lf 756690508969213980) (lf 90169886703749) (lf 90169886703749)) (node (lf 11208532131) (lf 792723702357032996) (lf 11208532131) (lf 11208532131)) (node (lf 106115288670369) (lf 5903651739295679725588) (lf 106115288670369) (lf 106115288670369)) (lf 16712114357)) (node (node (lf 96767761850504) (lf 7084252369413516525592) (lf 96767761850504) (lf 96767761850504)) (node (lf 792726454291169416) (lf 974940) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12544308438262509879364) (lf 122056126218266) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 70927023808609)) (node (node (lf 84122774184073) (lf 9371846795140289593372) (lf 84122774184073) (lf 84122774184073)) (node (lf 864788446912512144) (lf 792708307382304776) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 69825498701855) (lf 130852890460196) (lf 69825498701855) (lf 69825498701855)) (lf 3359007)) (node (node (lf 52229017165839) (lf 74770817638408) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711622809) (lf 96762392346636) (lf 16711622809) (lf 16711622809)) (node (lf 9076870067985174806694) (lf 122052099670096) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424599))) (node (node (node (lf 13355835527) (lf 963857191340261406) (lf 13355835527) (lf 13355835527)) (node (lf 125906229436579) (lf 96765009952816) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940565910645915652) (lf 96766955749396) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13872528070710259515448)) (node (node (lf 46732801155093) (lf 9371657643955939688476) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 720650709317550088) (lf 11879686309) (lf 11879686309)) (node (lf 122609976631495) (lf 8781442900588476366880) (lf 122609976631495) (lf 122609976631495)) (lf 141304224751809)) (node (node (lf 1269787) (lf 9372062967922403770396) (lf 1269787) (lf 1269787)) (node (lf 93091568007182266614972436) (lf 9127460872) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139652943757470) (lf 999895880608481328) (lf 139652943757470) (lf 139652943757470)) (lf 3457327)) (node (node (lf 122606352326807) (lf 12013240332) (lf 122606352326807) (lf 122606352326807)) (node (lf 33539064438813) (lf 6174670860) (lf 33539064438813) (lf 33539064438813)) (lf 69826438324327) (lf 3514795))) (node (node (node (lf 7379382255801213173892) (lf 1116987275252531244) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154452519) (lf 2023484) (lf 3154452519) (lf 3154452519)) (node (lf 44535120453641) (lf 9932865556) (lf 44535120453641) (lf 44535120453641)) (lf 2072701)) (node (node (lf 7822122132367603810436) (lf 9371720694350722990108) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 131403519221927) (lf 9445372551661757775880) (lf 131403519221927) (lf 131403519221927)) (node (lf 16711852233) (lf 10738171936) (lf 16711852233) (lf 16711852233)) (lf 3424519)) (node (node (lf 18143888236557) (lf 7084360466799689891884) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515699) (lf 693635708220506124) (lf 1515699) (lf 1515699)) (node (lf 15101321377) (lf 15972810812) (lf 15101321377) (lf 15101321377)) (lf 3178813)) (node (node (lf 8191210140077751713934) (lf 81367887405076) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 95509714830349899516968988) (lf 84671925010446) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1007733) (lf 3482023))))) (node (node (node (node (node (lf 155655) (lf 3539315) (lf 155655) (lf 155655)) (node (lf 53328528793625) (lf 81370034888724) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228243487) (lf 6493992582353198022670) (lf 4228243487) (lf 4228243487)) (lf 1007667)) (node (node (lf 106507) (lf 900818891184865332) (lf 106507) (lf 106507)) (node (lf 11342766215) (lf 974916) (lf 11342766215) (lf 11342766215)) (node (lf 745551) (lf 130851816718356) (lf 745551) (lf 745551)) (lf 14020102025499227619388)) (node (node (lf 1677910035) (lf 8264925057125391384604) (lf 1677910035) (lf 1677910035)) (node (lf 16040452263) (lf 693629113432489992) (lf 16040452263) (lf 16040452263)) (node (lf 1008923978503880856) (lf 140748226822176) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3293449)) (node (node (lf 51129237069845) (lf 9150449846254446313516) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564851) (lf 81370034634764) (lf 1564851) (lf 1564851)) (node (lf 6913040483) (lf 1071965570347876420) (lf 6913040483) (lf 6913040483)) (lf 3375425))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454621) (lf 891800691847618592) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356162593) (lf 1071934784022282254) (lf 35738356162593) (lf 35738356162593)) (lf 8121131109)) (node (node (lf 95668115996815) (lf 1144024266179592264) (lf 95668115996815) (lf 95668115996815)) (node (lf 10920688686960707141640) (lf 122057803939920) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 5704933395) (lf 84667764604954) (lf 5704933395) (lf 5704933395)) (lf 9445881521099734106334)) (node (node (lf 18143619768329) (lf 9297996768450533867548) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362477609) (lf 8781370829800298774536) (lf 4362477609) (lf 4362477609)) (node (lf 68725987057693) (lf 1153011673150816292) (lf 68725987057693) (lf 68725987057693)) (lf 3277077)) (node (node (lf 87971467575444) (lf 9372062987713613070400) (lf 87971467575444) (lf 87971467575444)) (node (lf 8120639529) (lf 87966299193356) (lf 8120639529) (lf 8120639529)) (node (lf 134155788370084) (lf 999907975236288582) (lf 134155788370084) (lf 134155788370084)) (lf 3178833))) (node (node (node (lf 4764803079) (lf 864776900026302492) (lf 4764803079) (lf 4764803079)) (node (lf 1351717) (lf 90167940087844) (lf 1351717) (lf 1351717)) (node (lf 1153027620231119024) (lf 720657310414012436) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16443547829)) (node (node (lf 82814444134824463330082835) (lf 6346391615862070296604) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12550791331) (lf 14899634270) (lf 12550791331) (lf 12550791331)) (node (lf 134154714497172) (lf 738678304382681120) (lf 134154714497172) (lf 134154714497172)) (lf 70926889590881)) (node (node (lf 88520954912905) (lf 9371900838335818137628) (lf 88520954912905) (lf 88520954912905)) (node (lf 417827) (lf 1071931485487333384) (lf 417827) (lf 417827)) (node (lf 105785658228184424664186910) (lf 999895880608284720) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3211553)) (node (node (lf 52228882882575) (lf 9127223304) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325083) (lf 4563894284) (lf 12819325083) (lf 12819325083)) (node (lf 16980418733) (lf 1071978764487606352) (lf 16980418733) (lf 16980418733)) (lf 3195229))) (node (node (node (lf 40134926082057) (lf 864783497096069160) (lf 40134926082057) (lf 40134926082057)) (node (lf 99517413499013) (lf 11812134960) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 81369229721620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 17249018041)) (node (node (lf 83418980840616371656237060) (lf 7822176177757792567324) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 26941189316623) (lf 9126903816) (lf 26941189316623) (lf 26941189316623)) (node (lf 16711868629) (lf 87966299488288) (lf 16711868629) (lf 16711868629)) (lf 1157564759124213952)) (node (node (lf 85232590957988797898440714) (lf 7379508369780556333096) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1098979476296319124) (lf 1152996279988224008) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 70925010329681) (lf 140749300564016) (lf 70925010329681) (lf 70925010329681)) (lf 3391797)) (node (node (lf 122606218076311) (lf 2023436) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723839311925) (lf 122052099670028) (lf 68723839311925) (lf 68723839311925)) (lf 139654017630382) (lf 3408231)))) (node (node (node (node (lf 548883) (lf 3424633) (lf 548883) (lf 548883)) (node (lf 10625756967207516225564) (lf 9933086740) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575599) (lf 792711604306575374) (lf 12953575599) (lf 12953575599)) (lf 2023669)) (node (node (lf 1206988890263601156) (lf 900825488254632000) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11745419399) (lf 108863664291910) (lf 11745419399) (lf 11745419399)) (node (lf 7449747535) (lf 87971265249306) (lf 7449747535) (lf 7449747535)) (lf 2089087)) (node (node (lf 5838659603) (lf 9371729701549977747484) (lf 5838659603) (lf 5838659603)) (node (lf 131403384938639) (lf 8191047997842755108872) (lf 131403384938639) (lf 131403384938639)) (node (lf 1117015867118911640) (lf 792723699739787300) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3244301)) (node (node (lf 18143888187405) (lf 9372062976718496792620) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564823) (lf 792718200033984524) (lf 1564823) (lf 1564823)) (node (lf 15504023779) (lf 130849266335812) (lf 15504023779) (lf 15504023779)) (lf 3227973))) (node (node (node (lf 4630618117) (lf 864776894858919964) (lf 4630618117) (lf 4630618117)) (node (lf 7084274890716363292816) (lf 135800424103968) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 70922862567473) (lf 1152999578523009038) (lf 70922862567473) (lf 70922862567473)) (lf 8389566549)) (node (node (lf 97317584773263) (lf 1135030261064368224) (lf 97317584773263) (lf 97317584773263)) (node (lf 97318121824393) (lf 974928) (lf 97318121824393) (lf 97318121824393)) (node (lf 14295916691) (lf 84668570009626) (lf 14295916691) (lf 14295916691)) (lf 9408965512754617893054)) (node (node (lf 31338296188937) (lf 7896071240443822080028) (lf 31338296188937) (lf 31338296188937)) (node (lf 106114751783057) (lf 738665111048454152) (lf 106114751783057) (lf 106114751783057)) (node (lf 12839492374438441861148) (lf 90166128148516) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3424537)) (node (node (lf 1302559) (lf 9372081032898448162936) (lf 1302559) (lf 1302559)) (node (lf 12416622745) (lf 1071944679626637324) (lf 12416622745) (lf 12416622745)) (node (lf 13208400242012121219110) (lf 13288308806) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342673))) (node (node (node (lf 79187223900077411688054791) (lf 1008892088102420508) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 55528894308389) (lf 12013830180) (lf 55528894308389) (lf 55528894308389)) (node (lf 565315) (lf 738671708118220820) (lf 565315) (lf 565315)) (lf 974951)) (node (node (lf 10403111059) (lf 7379409283991684235292) (lf 10403111059) (lf 10403111059)) (node (lf 12483657890) (lf 15973376110) (lf 12483657890) (lf 12483657890)) (node (lf 12618104419007622332438) (lf 90170691190816) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8658034785)) (node (node (lf 10268876937) (lf 9150593952646429409308) (lf 10268876937) (lf 10268876937)) (node (lf 1466531) (lf 891787498379329544) (lf 1466531) (lf 1466531)) (node (lf 123710025162911) (lf 891809489417191472) (lf 123710025162911) (lf 123710025162911)) (lf 3227941)) (node (node (lf 86441664369572614550765582) (lf 98415820259340) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35738222026805) (lf 130849266171916) (lf 35738222026805) (lf 35738222026805)) (node (lf 7449960551) (lf 1071978764487606364) (lf 7449960551) (lf 7449960551)) (lf 3211615))) (node (node (node (lf 9740205152083657170950) (lf 1116985076229275688) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8412526040113757855906) (lf 108863664209980) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117661167575174) (lf 891794095449096212) (lf 117661167575174) (lf 117661167575174)) (lf 8389615675)) (node (node (lf 117110136283283) (lf 9371702679952213475356) (lf 117110136283283) (lf 117110136283283)) (node (lf 61027123585039) (lf 5903597689503081414664) (lf 61027123585039) (lf 61027123585039)) (node (lf 15101255833) (lf 1071944679626932256) (lf 15101255833) (lf 15101255833)) (lf 3195139)) (node (node (lf 837756402579759250) (lf 8265042157312772997160) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 516153) (lf 130851011411976) (lf 516153) (lf 516153)) (node (lf 53332555735073) (lf 108857825738812) (lf 53332555735073) (lf 53332555735073)) (lf 3408183)) (node (node (lf 122606218043535) (lf 9529876494) (lf 122606218043535) (lf 122606218043535)) (node (lf 33538661785629) (lf 14898937868) (lf 33538661785629) (lf 33538661785629)) (lf 8657952849) (lf 3539303)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 123705863954589) (lf 891797393312735258) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325087) (lf 96766553096206) (lf 12819325087) (lf 12819325087)) (lf 2023603)) (node (node (lf 9961593097067773902854) (lf 1116998270368809024) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1384489) (lf 135802974339142) (lf 1384489) (lf 1384489)) (node (lf 5302181903) (lf 792718202181648410) (lf 5302181903) (lf 5302181903)) (lf 115457138711701987074490430)) (node (node (lf 10268893319) (lf 8412526031313100505116) (lf 10268893319) (lf 10268893319)) (node (lf 26941189365801) (lf 6493974564656153624584) (lf 26941189365801) (lf 26941189365801)) (node (lf 6241869851) (lf 891802890870947876) (lf 6241869851) (lf 6241869851)) (lf 3162383)) (node (node (lf 51129505521677) (lf 9298023803242437673012) (lf 51129505521677) (lf 51129505521677)) (node (lf 9076653869361316282518) (lf 84668569567244) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 55531981545509) (lf 130849266434116) (lf 55531981545509) (lf 55531981545509)) (lf 3162439))) (node (node (node (lf 10000343173) (lf 900803498022076440) (lf 10000343173) (lf 10000343173)) (node (lf 8265006124671624741008) (lf 10738393120) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691323553) (lf 8781650056275731136526) (lf 106115691323553) (lf 106115691323553)) (lf 7852433461)) (node (node (lf 96766755192968) (lf 1144052853481914492) (lf 96766755192968) (lf 96766755192968)) (node (lf 101716705222793) (lf 140754065293392) (lf 101716705222793) (lf 101716705222793)) (node (lf 51132995625029) (lf 10335518746) (lf 51132995625029) (lf 51132995625029)) (lf 70927023841377)) (node (node (lf 10330428900450345598984) (lf 7822320292945868685340) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 864788446912544936) (lf 9445471630853560107016) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53332690034775) (lf 1153011673150914596) (lf 53332690034775) (lf 53332690034775)) (lf 3195163)) (node (node (lf 18144022421519) (lf 666607515064238088) (lf 18144022421519) (lf 18144022421519)) (node (lf 16711688377) (lf 11006148620) (lf 16711688377) (lf 16711688377)) (node (lf 1108016365720846502) (lf 130855172161606) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490133))) (node (node (node (lf 13355786375) (lf 1134992877669023772) (lf 13355786375) (lf 13355786375)) (node (lf 88255274414894044026257412) (lf 96762392371248) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940565910847266882) (lf 7305703368091958116372) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 2023655)) (node (node (lf 1220629) (lf 8412426952121298173980) (lf 1220629) (lf 1220629)) (node (lf 26941055082509) (lf 639585914816921608) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967038151) (lf 792721500716531744) (lf 14967038151) (lf 14967038151)) (lf 141304359002337)) (node (node (lf 12416458905) (lf 9298185919634883772444) (lf 12416458905) (lf 12416458905)) (node (lf 33538661720085) (lf 8781541966586139164680) (lf 33538661720085) (lf 33538661720085)) (node (lf 123160269340830) (lf 96763197915184) (lf 123160269340830) (lf 123160269340830)) (lf 3424553)) (node (node (lf 105014166282395) (lf 96765009592332) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064504365) (lf 140746078846988) (lf 33539064504365) (lf 33539064504365)) (node (lf 7449927727) (lf 140752387571806) (lf 7449927727) (lf 7449927727)) (lf 3375457))) (node (node (node (lf 110511187435657) (lf 864785696119324716) (lf 110511187435657) (lf 110511187435657)) (node (lf 8412526040113757855876) (lf 491571) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1646665) (lf 9932767252) (lf 1646665) (lf 1646665)) (lf 16980598971)) (node (node (lf 117108525670533) (lf 7379472334386467536924) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819243183) (lf 8190993954647226564616) (lf 12819243183) (lf 12819243183)) (node (lf 15101239497) (lf 87967104892960) (lf 15101239497) (lf 15101239497)) (lf 3547567)) (node (node (lf 102265185853586) (lf 9298113868637915480104) (lf 102265185853586) (lf 102265185853586)) (node (lf 417815) (lf 78070694395916) (lf 417815) (lf 417815)) (node (lf 12987084341976450596896) (lf 753724) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3522871)) (node (node (lf 8191210140627843104918) (lf 738671706172063764) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 95507501207548606221221916) (lf 666610814203101198) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 202318730346576) (lf 3408241)))) (node (node (node (node (lf 89070240841860) (lf 3416479) (lf 89070240841860) (lf 89070240841860)) (node (lf 123708011454623) (lf 10335182874) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325151) (lf 9529950222) (lf 17114325151) (lf 17114325151)) (lf 1859763)) (node (node (lf 96217938927759) (lf 1026930675867746376) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339370061861) (lf 16577511494) (lf 31339370061861) (lf 31339370061861)) (node (lf 6510223439) (lf 891797393312808986) (lf 6510223439) (lf 6510223439)) (lf 141304358887615)) (node (node (lf 14429708439) (lf 7822257242551085383708) (lf 14429708439) (lf 14429708439)) (node (lf 3288719401) (lf 720650712538939400) (lf 3288719401) (lf 3288719401)) (node (lf 53332555817045) (lf 90165322743844) (lf 53332555817045) (lf 53332555817045)) (lf 3326223)) (node (node (lf 51131384569877) (lf 9150593972437638709312) (lf 51131384569877) (lf 51131384569877)) (node (lf 8120639541) (lf 792721498568917004) (lf 8120639541) (lf 8120639541)) (node (lf 13134604253569890156580) (lf 1153043558988234820) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3375433))) (node (node (node (lf 1105927) (lf 774704907478728732) (lf 1105927) (lf 1105927)) (node (lf 1351843) (lf 90163980427300) (lf 1351843) (lf 1351843)) (node (lf 141300197695665) (lf 693635710502256660) (lf 141300197695665) (lf 141300197695665)) (lf 16980549861)) (node (node (lf 1204243) (lf 6346391613663047041048) (lf 1204243) (lf 1204243)) (node (lf 828755251310133384) (lf 2023516) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12544308438262509879316) (lf 130852219371546) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 70927023808577)) (node (node (lf 10268893333) (lf 8265096193911231774748) (lf 10268893333) (lf 10268893333)) (node (lf 864788446778294416) (lf 96766150443016) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 52232909938719) (lf 140748495257636) (lf 52232909938719) (lf 52232909938719)) (lf 3408159)) (node (node (lf 17044242358287) (lf 891787497708085256) (lf 17044242358287) (lf 17044242358287)) (node (lf 1531963) (lf 96763197653004) (lf 1531963) (lf 1531963)) (node (lf 7449960547) (lf 753744) (lf 7449960547) (lf 7449960547)) (lf 3473751))) (node (node (node (lf 13355901063) (lf 1008893187614048286) (lf 13355901063) (lf 13355901063)) (node (lf 99517413531813) (lf 135801497944112) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 81368424349716) (lf 1630279) (lf 1630279)) (lf 1693419988264583224)) (node (node (lf 83417800140907063963435012) (lf 6420223628153316507676) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450157) (lf 74770817318920) (lf 1450157) (lf 1450157)) (node (lf 118211661586583) (lf 87965494116384) (lf 118211661586583) (lf 118211661586583)) (lf 141304224555201)) (node (node (lf 32437673615379) (lf 9372080982320913285148) (lf 32437673615379) (lf 32437673615379)) (node (lf 101716973625493) (lf 1152996279988125704) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843297) (lf 11811913776) (lf 1843297) (lf 1843297)) (lf 3506479)) (node (node (lf 105014166282383) (lf 16576643084) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860077) (lf 122052099571724) (lf 68723570860077) (lf 68723570860077)) (lf 61030076833839) (lf 3391845))) (node (node (node (lf 7379454313395251101828) (lf 1135001673762045996) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6912548903) (lf 130849266171955) (lf 6912548903) (lf 6912548903)) (node (lf 44535120437257) (lf 1071938082557362196) (lf 44535120437257) (lf 44535120437257)) (lf 68727731888189)) (node (node (lf 7822230220957885309074) (lf 6862972507520915324956) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015240155279) (lf 666607515668217864) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295834777) (lf 1071944679627128864) (lf 14295834777) (lf 14295834777)) (lf 3178761)) (node (node (lf 33537319477275) (lf 9297969755648862617644) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564857) (lf 720657306387382284) (lf 1564857) (lf 1564857)) (node (lf 141302345490593) (lf 17180917820) (lf 141302345490593) (lf 141302345490593)) (lf 3195197)) (node (node (lf 1318945) (lf 891794094777851924) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 6051252710184853962766) (lf 1564735) (lf 1564735)) (lf 958563) (lf 3359091))))) (node (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (node (lf 53328528777241) (lf 999897533499818004) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341871) (lf 738668408241160206) (lf 8523341871) (lf 8523341871)) (lf 811091)) (node (node (lf 122891) (lf 1135006071808557108) (lf 122891) (lf 122891)) (node (lf 15503532199) (lf 2023492) (lf 15503532199) (lf 15503532199)) (node (lf 12175328519692063621130) (lf 140747421515796) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 17249050875)) (node (node (lf 2080579607) (lf 8412499009715336232988) (lf 2080579607) (lf 2080579607)) (node (lf 12819226767) (lf 7305604282303086018568) (lf 12819226767) (lf 12819226767)) (node (lf 1117015867253227672) (lf 9445804910420125663264) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3326217)) (node (node (lf 33537051025421) (lf 9298023798844391161900) (lf 33537051025421) (lf 33537051025421)) (node (lf 1466535) (lf 9932275724) (lf 1466535) (lf 1466535)) (node (lf 7181475939) (lf 6174670916) (lf 7181475939) (lf 7181475939)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (node (lf 106113677861009) (lf 87966299349024) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738222010417) (lf 108861181181966) (lf 35738222010417) (lf 35738222010417)) (lf 8121131093)) (node (node (lf 95668115988614) (lf 1008923973939626070) (lf 95668115988614) (lf 95668115988614)) (node (lf 10920724719606218145800) (lf 135804584968272) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 6107619411) (lf 10335322138) (lf 6107619411) (lf 6107619411)) (lf 9445881521099734106302)) (node (node (lf 18143619751945) (lf 9371783744745506291740) (lf 18143619751945) (lf 18143619751945)) (node (lf 11215908654132681343016) (lf 9445453616455050592264) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 68725718556701) (lf 891802891542118436) (lf 68725718556701) (lf 68725718556701)) (lf 3326229)) (node (node (lf 10738704538) (lf 9372081002112122585152) (lf 10738704538) (lf 10738704538)) (node (lf 8120639513) (lf 87967104499724) (lf 8120639513) (lf 8120639513)) (node (lf 1892455) (lf 13288210502) (lf 1892455) (lf 1892455)) (lf 3211601))) (node (node (node (lf 1543626759) (lf 900805697045331996) (lf 1543626759) (lf 1543626759)) (node (lf 55528088969251) (lf 90166127910948) (lf 55528088969251) (lf 55528088969251)) (node (lf 1153027620231119008) (lf 87970862596116) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16443416757)) (node (node (lf 10134659219) (lf 6420178592157042720796) (lf 10134659219) (lf 10134659219)) (node (lf 102266259734690) (lf 14899142750) (lf 102266259734690) (lf 102266259734690)) (node (lf 1761367) (lf 738678305187987488) (lf 1761367) (lf 1761367)) (lf 70926889590849)) (node (node (lf 101715631349909) (lf 8265105201110486532124) (lf 101715631349909) (lf 101715631349909)) (node (lf 417811) (lf 74772159954952) (lf 417811) (lf 417811)) (node (lf 105785658228184424664121374) (lf 11811717168) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3277089)) (node (node (lf 52231030431759) (lf 12013600776) (lf 52231030431759) (lf 52231030431759)) (node (lf 138001528610971) (lf 108856349261836) (lf 138001528610971) (lf 138001528610971)) (node (lf 2072749) (lf 15972810832) (lf 2072749) (lf 2072749)) (lf 3277149))) (node (node (node (lf 9740061028098481635332) (lf 900812294115098664) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 125906229502117) (lf 4563894323) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007083520135) (lf 9932668948) (lf 127007083520135) (lf 127007083520135)) (lf 1153058410315284664)) (node (node (lf 99516071190675) (lf 8264898035527627112476) (lf 99516071190675) (lf 99516071190675)) (node (lf 34637904994319) (lf 1071931485486940168) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430150809) (lf 87967104794656) (lf 14430150809) (lf 14430150809)) (lf 1157564758855778496)) (node (node (lf 102815008792731) (lf 7379562412976084877352) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002839869819446395028) (lf 122054918258696) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332689952801) (lf 108856349327420) (lf 53332689952801) (lf 53332689952801)) (lf 3473717)) (node (node (lf 105014032031887) (lf 130853897093132) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738221912093) (lf 753676) (lf 35738221912093) (lf 35738221912093)) (lf 16040902830) (lf 3424615)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756967207516209176) (lf 738675004706947098) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575583) (lf 7305703364793423233038) (lf 12953575583) (lf 12953575583)) (lf 2056437)) (node (node (lf 1206988891270258698) (lf 954868683783176256) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 15503581351) (lf 108859637760070) (lf 15503581351) (lf 15503581351)) (node (lf 5436465167) (lf 738675006653104154) (lf 5436465167) (lf 5436465167)) (lf 70927023726687)) (node (node (lf 5838725143) (lf 6862999529118679597084) (lf 5838725143) (lf 5838725143)) (node (lf 131404458745999) (lf 84671522357256) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376104027) (lf 792723700545093668) (lf 6376104027) (lf 6376104027)) (lf 3260685)) (node (node (lf 33537319477269) (lf 9372080991117006307372) (lf 33537319477269) (lf 33537319477269)) (node (lf 2023615) (lf 84666422083596) (lf 2023615) (lf 2023615)) (node (lf 15504007331) (lf 140746078945348) (lf 15504007331) (lf 15504007331)) (lf 3260741))) (node (node (node (lf 2483200005) (lf 702645114417414168) (lf 2483200005) (lf 2483200005)) (node (lf 8264866511433774596240) (lf 87967104655392) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 70922862567457) (lf 9530212366) (lf 70922862567457) (lf 70922862567457)) (lf 8389566517)) (node (node (lf 97317584773257) (lf 1144037460319125600) (lf 97317584773257) (lf 97317584773257)) (node (lf 101716705222821) (lf 2023504) (lf 101716705222821) (lf 101716705222821)) (node (lf 14430134419) (lf 999883785980477466) (lf 14430134419) (lf 14430134419)) (lf 2105473)) (node (node (lf 10330320810210796666888) (lf 9150449837458353291292) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 106114751766673) (lf 8191093033839028895752) (lf 106114751766673) (lf 106114751766673)) (node (lf 12839492372788973043740) (lf 999889283538616356) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3473689)) (node (node (lf 18144022454295) (lf 1466487) (lf 18144022454295) (lf 18144022454295)) (node (lf 16711622837) (lf 792723697592205324) (lf 16711622837) (lf 16711622837)) (node (lf 131407143526599) (lf 1071965570348056646) (lf 131407143526599) (lf 131407143526599)) (lf 3162451))) (node (node (node (lf 9597689991) (lf 1026906486611935260) (lf 9597689991) (lf 9597689991)) (node (lf 88253503491431971867082756) (lf 11006828580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 581699) (lf 90169885884436) (lf 581699) (lf 581699)) (lf 974935)) (node (node (lf 14161207443) (lf 7822131141761518780444) (lf 14161207443) (lf 14161207443)) (node (lf 12483674274) (lf 16577839214) (lf 12483674274) (lf 12483674274)) (node (lf 12618104422856248573974) (lf 8781388857392947822624) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8658034753)) (node (node (lf 12416393365) (lf 9298167905236374257692) (lf 12416393365) (lf 12416393365)) (node (lf 1466515) (lf 891787499184635912) (lf 1466515) (lf 1466515)) (node (lf 140202833862815) (lf 8191246178216592326704) (lf 140202833862815) (lf 140202833862815)) (lf 3309861)) (node (node (lf 86441664369572064459407374) (lf 98416625664012) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738222026797) (lf 5369266188) (lf 35738222026797) (lf 35738222026797)) (node (lf 8523735147) (lf 15972810844) (lf 8523735147) (lf 8523735147)) (lf 3277151))) (node (node (node (lf 9740205152083657170948) (lf 783720902826508332) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8412490009117514285188) (lf 5369200691) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 126457260597382) (lf 108861583835156) (lf 126457260597382) (lf 126457260597382)) (lf 8523833403)) (node (node (lf 99516339658901) (lf 6641602571436743295004) (lf 99516339658901) (lf 99516339658901)) (node (lf 11142328850567662002214) (lf 639585917903945736) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16711868617) (lf 1153009474127560736) (lf 16711868617) (lf 16711868617)) (lf 3227907)) (node (node (lf 86871888846994) (lf 9150485872852442087464) (lf 86871888846994) (lf 86871888846994)) (node (lf 466967) (lf 140746616209416) (lf 466967) (lf 466967)) (node (lf 70925010313249) (lf 13288128572) (lf 70925010313249) (lf 70925010313249)) (lf 3424567)) (node (node (lf 122608365592719) (lf 12013649934) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570810925) (lf 1153043558988234764) (lf 68723570810925) (lf 68723570810925)) (lf 8657952817) (lf 3359083)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 106113677910169) (lf 84667764465690) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325179) (lf 8781442890692871716878) (lf 17114325179) (lf 17114325179)) (lf 2056419)) (node (node (lf 9961593105863866925062) (lf 1135012668878323776) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 26940786663461) (lf 13288128563) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 792718202986954778) (lf 7449862223) (lf 7449862223)) (lf 141304358985967)) (node (node (lf 10671546515) (lf 9150395794262824747036) (lf 10671546515) (lf 10671546515)) (node (lf 35737416622125) (lf 720650711196762120) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376087635) (lf 90166127984676) (lf 6376087635) (lf 6376087635)) (lf 3211535)) (node (node (lf 51131384602653) (lf 9298023806540972556346) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515577) (lf 10334978060) (lf 1515577) (lf 1515577)) (node (lf 64328208785445) (lf 140746079043652) (lf 64328208785445) (lf 64328208785445)) (lf 3211591))) (node (node (node (lf 11074084997) (lf 1008889889079164952) (lf 11074084997) (lf 11074084997)) (node (lf 8265006124671490523280) (lf 16577200160) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 141300197744817) (lf 130851414065166) (lf 141300197744817) (lf 141300197744817)) (lf 16980582645)) (node (node (lf 96767761850510) (lf 6346382606463792283672) (lf 96767761850510) (lf 96767761850510)) (node (lf 6789194545579406164104) (lf 753715) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 64327672045637) (lf 1071941381092245530) (lf 64327672045637) (lf 64327672045637)) (lf 70927023841345)) (node (node (lf 10330428900450345582600) (lf 8265042150715703230492) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 797232803100295312) (lf 7305703361494888349704) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 69825498701911) (lf 11006607396) (lf 69825498701911) (lf 69825498701911)) (lf 3277083)) (node (node (lf 52229017165847) (lf 693629112828510216) (lf 52229017165847) (lf 52229017165847)) (node (lf 12416524441) (lf 96761587040268) (lf 12416524441) (lf 12416524441)) (node (lf 1108012517094375590) (lf 140750776959046) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359063))) (node (node (node (lf 10134610055) (lf 1144000076923781148) (lf 10134610055) (lf 10134610055)) (node (lf 99517145063587) (lf 135801497845808) (lf 99517145063587) (lf 99517145063587)) (node (lf 11953868501719538221060) (lf 792714903646765076) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 2023639)) (node (node (lf 46730922074131) (lf 9150296715071022415900) (lf 46730922074131) (lf 46730922074131)) (node (lf 33538393350157) (lf 666607512983797768) (lf 33538393350157) (lf 33538393350157)) (node (lf 14967038103) (lf 792721501521838112) (lf 14967038103) (lf 14967038103)) (lf 141304359002305)) (node (node (lf 12416393353) (lf 9371972895929856196636) (lf 12416393353) (lf 12416393353)) (node (lf 93091568025198314593337380) (lf 74772965359624) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139653010940062) (lf 999895880608383024) (lf 139653010940062) (lf 139653010940062)) (lf 3359023)) (node (node (lf 122606352326811) (lf 108863664209932) (lf 122606352326811) (lf 122606352326811)) (node (lf 33539064504349) (lf 108857020432396) (lf 33539064504349) (lf 33539064504349)) (node (lf 8523735087) (lf 140753461313646) (lf 8523735087) (lf 8523735087)) (lf 3440993))) (node (node (node (lf 110512261243017) (lf 900814493138354220) (lf 110512261243017) (lf 110512261243017)) (node (lf 1368103) (lf 1466428) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 1071938082557263892) (lf 44535120453701) (lf 44535120453701)) (lf 17114816699)) (node (node (lf 117110136348821) (lf 7822194192156302082076) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702671) (lf 78074452492296) (lf 11879702671) (lf 11879702671)) (node (lf 16711950549) (lf 999887084515360800) (lf 16711950549) (lf 16711950549)) (lf 3358983)) (node (node (lf 1286173) (lf 9298167911833444024360) (lf 1286173) (lf 1286173)) (node (lf 974871) (lf 9529573388) (lf 974871) (lf 974871)) (node (lf 12987084341976316379168) (lf 130849266434108) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3359035)) (node (node (lf 8191210140627843104910) (lf 806234503185203220) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 95509714830349899919622172) (lf 666610815545278478) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 202318730346544) (lf 3441009)))) (node (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 106113677893785) (lf 12013748250) (lf 106113677893785) (lf 106113677893785)) (node (lf 1581121) (lf 1071934784022216718) (lf 1581121) (lf 1581121)) (lf 9224480056518695862450)) (node (node (lf 783713206245908614) (lf 1035937875122503752) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 26940786647049) (lf 1071965574978715718) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510223433) (lf 84668569845786) (lf 6510223433) (lf 6510223433)) (lf 141304358756543)) (node (node (lf 14429642887) (lf 8264979100320919928860) (lf 14429642887) (lf 14429642887)) (node (lf 4362477615) (lf 720650713344245768) (lf 4362477615) (lf 4362477615)) (node (lf 53332555816989) (lf 999889283538518052) (lf 53332555816989) (lf 53332555816989)) (lf 3391763)) (node (node (lf 51131384569869) (lf 9298167925027583557696) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362543145) (lf 87964957016076) (lf 4362543145) (lf 4362543145)) (node (lf 1603345245796859940) (lf 15972810820) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3162443))) (node (node (node (lf 1006706695) (lf 783712106733486108) (lf 1006706695) (lf 1006706695)) (node (lf 15235063971) (lf 98417297031204) (lf 15235063971) (lf 15235063971)) (node (lf 141300197695649) (lf 693635712649740308) (lf 141300197695649) (lf 141300197695649)) (lf 16980549845)) (node (node (lf 1812111379) (lf 7379454317788934766616) (lf 1812111379) (lf 1812111379)) (node (lf 828759099802173576) (lf 130853897093212) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12544308438262509764628) (lf 140747824168986) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 8658083937)) (node (node (lf 88520954929289) (lf 8412670146501176623132) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466419) (lf 891787497708158984) (lf 1466419) (lf 1466419)) (node (lf 69825364418591) (lf 96761587138608) (lf 69825364418591) (lf 69825364418591)) (lf 3440927)) (node (node (lf 52228882915351) (lf 1112497968739041288) (lf 52228882915351) (lf 52228882915351)) (node (lf 34638710399003) (lf 999895880608120844) (lf 34638710399003) (lf 34638710399003)) (node (lf 8255299691) (lf 130849266434128) (lf 8255299691) (lf 8255299691)) (lf 3490135))) (node (node (node (lf 13356032135) (lf 1144001176435408926) (lf 13356032135) (lf 13356032135)) (node (lf 125905692598437) (lf 999895882286219312) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768226848834) (lf 81370034962452) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1693423836756623416)) (node (node (lf 83418980732527781374738436) (lf 6641584557038233780252) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1417381) (lf 891787497707765768) (lf 1417381) (lf 1417381)) (node (lf 9076798001593970114710) (lf 87967104729120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141303956119745)) (node (node (lf 85231410240267290920763402) (lf 7379454321087469649950) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 134702322458773) (lf 999873890375925768) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332690051153) (lf 1071953475720151088) (lf 53332690051153) (lf 53332690051153)) (lf 3178801)) (node (node (lf 122606352326799) (lf 417804) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570860061) (lf 655372) (lf 68723570860061) (lf 68723570860061)) (lf 69826438324271) (lf 3424613))) (node (node (node (lf 7379454317793297612932) (lf 900815592649981998) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6912598055) (lf 16576544836) (lf 6912598055) (lf 6912598055)) (node (lf 1477224663142154248) (lf 1153002877057990676) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 70926889361469)) (node (node (lf 7822230218758660702340) (lf 7084333436405832597532) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 131404458762415) (lf 7305577260705321746440) (lf 131404458762415) (lf 131404458762415)) (node (lf 16711852185) (lf 122056528871456) (lf 16711852185) (lf 16711852185)) (lf 3211529)) (node (node (lf 51129505521691) (lf 7084387488397454164012) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515687) (lf 792714901499052044) (lf 1515687) (lf 1515687)) (node (lf 17248821409) (lf 108857020432452) (lf 17248821409) (lf 17248821409)) (lf 3277117)) (node (node (lf 18144022470681) (lf 891811142442729492) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592303) (lf 6493974567954688507918) (lf 4362592303) (lf 4362592303)) (lf 958515) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p26167 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bac0074def892a021c6f74407880e39e2356c6530d591a9e32986a68d57194c35540d3869e034a1b2c34906c916de32a85b68b7719542dd45b38caa16ca6eec6551bb916d632a85b48b7319542dc44df8cae137a30ac6151d393c8616f8e148fe702b402d8df88f9f1fcc3e74e5d810a060405f8e5d01213c7e16d8e149e3b01540a280351e37120403d4f19872a051c1ae80f89e2f1e2c37f4f1585b609ba789c26b0c8a38da788c0371d3d3c3e15a82ad03aa3c360e883949e170b6c1364f0985b60bdc70a4f078602179a77bc1451ded3c1621d8efa9e0700e41374f018cea0b3277fc0870dfe1c5c034809502463bf60d6822e9df7014402983949def3bdc07d4ef99d2a01a41d18df48eb30de43b7880f0eb20bba77bc01700f11c1e3c187069deb131c0918504810735e42b28d728103020400880829de70be41644275808a3a52136c275002a09b2778c059061a028a777c1e3072936ce6d98491092637123bac1a710791d1e1bc87870ee91cd640b87348e071c0c3a34eeb803603fa717c39500b20c0c05347c59c5e1f12644c1e91dd52e7e6448b9f171e05fc5e44c89991205ec0ca8c9e9913337c0c48c889ddb1bfc385c8170e15377e1a58dde8f8f1f1c3f9878e9dd705bc00b80a09d37008474d4ee9860e0e52773c04f006a01e2772c69d061e17a276bc3b31dae05621e5c34b082a0f2a770cee1032605f40cb8b949dc70c2c0534ee19dc22e2e0cf818b17153b865d3818719153b7e1a583ca9dbb0d4407f4edb847a0b323f3c80f0fcd1ffe3ff860a9db3006413747418fb61d02381c7f30e0501be0f48e0e80db01bc000806c9daf0e342214ed5877a0fd2769c0e30e47201c3914ed1901a1f5a399c733102a1e223ddc80f0f753b3e1dd83949d9b0c2c2f44eab8d363aaa3a4c7830e913b2e0ef8e8c9d9310ac1064ec78752110a762c27106ba0e526d9c7fd1b52125c6d247fd891a122c6d947b18ffa1ec2761c12301f53b061de82cc9d1b15f47464ebf8d3617a275ec23d058d3aee11e826a8efb205c3be4eb98766110a75bc5610a593ad61ae80fe9d673a2c11a4eb1828a01ea3bfc7f30efd1c4e3c187129d5f1fcc3a34ead902e1f12755c5790aad3aa60538ea7809e02ea752c30b1c293a8e02780a901413a86010808c9d3f08f400e4e9d870e18742da4e9b81161c243858815102e1ccc37f8161000a01aa74cc0ad1d2f0c040514e95804201aa749c17b1cfe02fc72e47378fe61cda748c23d059d3a3e0ef85569d1b1a6c2ab4e8b887210fc1ca4e89869e0d3400e4e87853e093a742c30b01451d8e3e887629d07077c2aa4e818f5a1f2425084850a5539660168e589cff0214014818d011539f60ec81dd0729376613e8dd89c3f194c20b8e1e8d53194c3544e7b87720afa73cc66b0c961acc2eb86909cef0d2407783ad06c939d603487158e2a205437e4e7387020df40fd47a38f46121a738c78b0f4d39be0168e6d811a39ae2508e698e261e0c3d64e678822111271fc08d0e1a01ac380c8070e01208671f88209ccb065464b41f187020df40f84e6390462082333c6510772199a730c51b0386058272fce5701191e2e40b878a9cbb058472dcde70e11396604584571caf1c4c3c187929cab1e6440387189ca719346ec4e51829a01ea3bbc8230eed393e08784a3099939360fb83589c9719443334e4989aa155271ac649073a38d2723c41b0bcd1ede32486271bc6197471f87b69beb0a8c1bc8df50ea139160cf8c608ed306745ca46f58dea1da21acc34106b11a9632986730d49390e40e87b08de71bcc0994e4186920ea432083649c4319547104e3f9046202271ec3a908892036407880c9c77344468c82d7176938e631e868a8de71bcc409436986920da271bc34907520d9271ac65d06ae07de3b2880a83e707cc1c681f69c6706145c54e3184161c2c717c8170e8938b661e818918bd38ae320868a8e5b203c3964e2981aa04c2713c7bd0fd31fec3f44e258ca218ec1d786668ffb207439546f98df21ff43054e238eca1caa710c58d0b6d1d9640e87649c3f19dc354476b8df21dac1bc4755901e1d523f1c8230fc5387609883791bea1ca23fcc7fb0ff130ee0ca8c3a8c37186c1ca4e1b8ca6106c35486ab0c360bec1ca4c4582a601fa398c18902f63112379c6f30e610d8e1a4836286cf0d241b34e19829a01fa70bc8230f6d385611e82c8852708ec14947258fe61c921b0c34906c10ffe1ff843306f237d43c2444b8caa0a2c2c785b48893112c1be84489c270df41c582bc9c23075c707c0c902dd38361db82be9c1710f421b83949c131354236478d900e1e323adc3b1057e1a561c58444899f193c26742f187620edc11a42c18c96101c34a82f110521fec3ad42bb85760dfc1604e0785f2179a378c08d0e1a1bc43c684589c0b1c3c701c7f30f8d38060a280f88f231e443a7c7d10e9d37fe1748096811b02140464dfd80660a7c23c8dfb808a01aa04bc087012d37e617b80a29bef132c30587b9103a1ffa3cac8150f2937d6411876a9be70ac403e4df1824e082a6f7c04b012d37b63848deb902a1c526f4c13f0729379e40a87329bcb1cd440b87168e9b1c34403874c8fb31f6c3ec4de38946132a6f0c655050e0e526efc4170cee0f2a2ddc28f0b75377614385b49bb716142cc4dd98b0a16b232cc6490cb1) (q (ReplayFast.packedGroup 6 0x26281dc01700fd40b6322902ca073031c1ca4791829e03ea128c79104a140de00e80e904e540d614a8336a067012c24a8094a06313642364ec3804e115c7618068a05f144c288802708f21184034810b205d3b0e2598ec2a05f115c22c846108c612dc2c28df6a05b099c1b1502b8a8640a6263846ca04f0ba404c502580aa12047044dff893637fa811c39d0cb5408626a85b508e5407e3c787930e4a1c1c80ec0df000a01a2353c0bf1ff919de33b84170d4d406e23a8e08a03300fc0188fd91e2e3de20b9c41502e53de60188f78a02f1e7c2a147038e06082a80ac5b508d53fbe0dd85631fdd404e7b08fe70e3a1f22808c14b01f5403e14a824e9bf3013c6fc500d82ae050c1ca500b8e1639fa804c4970ed9401e701852aa00b0eb41b2430d861a0c3c1ca4f9f847a3e7a774c3031dd1400e0f681ef07293d862b18f609bf302ac6fc50018dfe1c2c72c481990321a127ffc25b00393ff60d9851b02c13e360c68f8d1fb13ad60a78eb49ddf015c02c839483cf079c77747b38946161425e85990fa21eca7fdc4a3099612f472187b89ff314540d8873702c13fde00c8270854f1d441534ff5829e04f41ca4ff3835a02527f8c1bb04153fbe7f3820b1d5e1c6a40ec14d1039386601a8e189fdb00dc03d807f056202da7f5c05f07293f9e24c8fe69fd302fc06f4fe7837602527f2c035029a03ea7f1c4d109613f860258495036205ec7efc0951bda022a78ac23d1e293f7601f80689fb73ef40454fd9824e01a27ebc2c9059a0a0c20983109fab395c77c4fd38e4a1c3a7e8c2d501193f3e7dd8dee9f9b0bcc1644fcb8192095e07c825700393f2633a83ca9f8f1dac39481349f8b077c7514fc381523bc473e8ea29d0b02a40278e849f830eac1b14fbf811a3ef672b84589f771c5c385808c9f7303e407d864706c53ede16e8ef29f6b02fc0c087de9f67090c2d24fb184d609bc2d183649f5f118c17185a70bcd040e081824e9f5b134c2584fab879205ca7d4c4991bb13e0e24c8f829f4f032c2584fa5803609ba7c4c2d5053e3e2413a4f039e060d927d1cdeb1f433d546f74e5588c639546f7410386a203f6081801301f93e7e16f826e9f3b0b5414f8f9b9d423bb474a4f9985c63e5e16e82c89f2b055411b4f9386163c827c8c58504fa16b431887e58fca1e842cc4f8f83a63cba7c6ceed01153e2e16a8dfd1f133bb47504f87833612e43fe4f858f161c047accf591d413e0e0e180949f030c2c7b64f7f9bda37ba7bec80f00f13dee344861e9ef312e422b4f778e2e1c2c0474f758afe1ba27b9c70901213dc66f680909edf1ba437386730d593db60518211014d3dae20b86770d591fa62c685b48ee316643e887708e431fa43904f698142015c1ca4f3589363cd27b3cf1708ad3d960a980789ec714540b24f618a1e14aa6f4c1511bd13d7e3c98f5d8e26022a7adc4d902413d66016847904ea3d5e12584589eab0b8c7904f5388263b7a09fc4410afa0ce419e82f5101e04fc0ed8f309ea31e5c385808a8c7f18fc3454f4f8f2a1bf27a6c69b0aa53d2e05f818502c13d261ca811b822e046c00e4f479bd6025239bc7370e3602527a2c64309893d0e00b807a9e83107c1184f3f80aa007279ec4e708d93cee78b84589e73054c0404f379df601e279ac03f1bfd3cce17c85e89e63110405782349e5f06847074f2d8af61552795c2f507293ca62f585590b4e131c2324f278a1e1e8a792c23b00393c8e28a81629e3313d411b433b88820cea788c19b00520242782c1a110393be625c845a9d3b04fc4074e9380723c6273cc515017e0592730c037056201e272ec4351e093966010808a9c9f146c3f84e35807e02520a3c139028e0e526f1c7f90e41376601f80969b67016c742482380b6029a40ec0c901f5206e1748dee902f070c3ef8815800a0252407c2ad056a0e52403c05b0141201601f87091bd6025a401c0551e21200633b8ede8fff008477c47fd810a39623fdc0891d251bc601686f08fe300a472e47ef8c5238d23f0c64f1c9d1f7e0448e608fbb19346ec473183021cc22d6c64d0b59115e226845688b7113422d4455889a115222cc44d08b10f0e1a183c28993193c26444cb8c9e132a3edc64f1bc5197e324865e8cb7192432d465d8c921972266c64f09991a4e32586928d23192c3484465889e11920afc08902bd0596044816482c702240b1445f889e117a231c44f08c5058604481608133021c04c435786820d5a1adc34106b50256043809488c3113c230408b810a022a047c085011d024604280908f0f36cc24487fc818b1e1c0624773901e1dca38fc80f0e3d1bb640786ec8f07203c3ef47398f061ce2393c7830e4d1c763c1871c890f205c243400f902e003a3a5c8170e951efe3ed87be8f6b1f6c3da47d18ff61f823e5c81d0ffd1bde40e86f68f5f207440d47a1903a1f723bcc81d0ef1170641185c0809b208c026475790461d5a39dc8230e751e063e887808ddf201c3774799900e1e62254c81509511db640a876c8dd72054375479f902a1f2a305c8050c151dce400860a8ee3200c30545c18fde17023b7c7f10b8112a63d784a8890f1e84243476d8f3e121a1bcc77306f11c863b883788e3f1dbc1bc46fb8eda0de2062c72101891bde38f80c4809b1bdc02646ed8df60132007c6ed001d1bbe377800e8dd7) (ReplayFast.packedGroup 6 0x115a815c50f0f3e37ac2b18fe7037600f481550938f2a37ac0259093012a131c3b050f7808a118a3e3c4570f8e14a287ac1951ebb14b47ae87c8a1e7034425850f19cb6022a2a6c8070a9a226a877cd11011d41b61cd906c897f043c3ed41378a4218b425f412f826e0dbc09743ff87fe07e2876c02121bd3fae02e8feaa1d70e4415f50e9876e0562873c8170e11439623e803f091e1c243868deb0e02025c04a806b2166041c202827b21c70e8c70e50e1830e205a86fc03f091e417682e8068a1bb011423c8068a1b7010c3b550d98036005407f4eeb80723bac13950d7847a09ca86ac4a30979434e3d584a09cd739ac04550d182f64202223c05b08d90ece1d98446a19f092c12683faa19b11f425050cb86aa21027fbc0111fed432601c80ff003609c2863c49521254316417884101b62122861c48f094143060e18e34a17f066404550bd85b2024285dc8471092114c42750b98c4e196a85bc879093e21da4bfc3e707da0f6c4c848f191e20f5c47783cd11e50f5e47883d107ae25ea4bcc03f20b201aa478c8f112f20f8c4bf4981a16e261c4be83cd130142de85b897f07b225ea85bc3d307ca25e279dcaaf08ee2a7208ac0271e7642ca088c1150222007285ac4591ce21282859c47d004e01a2858c02d011942be2478096a15b123c73ac03f1cea025a854c30506120e52853c2df0b49205e6f38deb0932205a852d06b20ee08d2850c6570ca2141a7edc02d1fb5425e3c684588233046400e43ff88321054167431b863609ec1ff5023891e026240fc62920451bd637a881ea10f12042375085805a397c22b50398caa194c2f15019804a405e01f806a9e8f00e407c4ecb97b237bc5bb46f1889a1bc271dcdeb1bdd1f7e6f287de9a7b00e407e80fb069240e269ccefb00fd348600980110241313e01f8f470e1101be690806f1a611d860d685548e8b016c70441c1831214540b0406f8e8a33343b08d3700de34e485081c080df01bc6278d370972143c2af8bb51a77066c5278d119c0a14aa3b0cecb0e8b1d142b68d368e8b01bc62787451a6e1d846948c91a11611dc3ccc7a70f163de23b0c06f189e34dc8528d390ec2016c02a8c0b166211f480c476180de313c5da844d20363e1a3a2cd37090a01bc3cc8c4e80df01bc69b40ab8ace146c0d990170e1101be843806f08ee34a423e8b31204a34e42af850f08ea053401a805500fe0a5423684c7091601ec3b087cd0a8606b43a28ccd0376302c05580a71a220b8c68c8e3b08560c9a3a2c1ad1d463cbc60581c3192101be84b848f0916302c69c8d3d00de34dc64890850e8a34ec0bf8ecb9d963332842d0971a7a34dc2458d39091e302c0379085192134f684b8177214e1d1469b8d3b891234a42468d3b091634e48548d3d215715e47a650a99d96333485484891a52123c605805b091a34ec24285f31a220c045da80a7210206b4387820d1c061b2c2964ecb891234a42478c0b00b6123469d848b1a723b2c74c8d3d0be63442854c48d1a76122c69c848f181615b42b58ccd1d9634f2853c177214d425e69b90970f4e421e85390871769429e385908117694296287856d0f331e6425c852b0f921c4c84a8bb4a14311f423b90a0a147143c24584868f33065c68c41c1a12e1e946f581c10f3206b40ef8c0b012a012c01f90a19a5240945984f4d89aa3d3284dc44102a6426a84fc4e508d942760258462a13702bc11b5099862a3a8284bc1c109414256016905ea127012c230509183ae1552847ce7901c60f642974f4b8a2a3d2a39cc7390f91423622b8f7d8f8e14aa3ffc145006a10d421d8fb91df6031c7be4315804200fc6ec80951d2a01a42028107062a09ec3ff508b88ee4122844c1931a31421e68c819f1a6d3df60578f7c8f3334dc3cc8d20949f00a40cd808a8f33293c6488f2f189e3de43c687a90f31293e84287a70f33128469841c18ad634f42b68ccd0abe34e42ae844d149e3244044851503822cc48128fc502a634a4605804b210e06b404a87170e32121c3cc846108c6131c2e68f4d1a75421e7468f311a7617c468841c1a10a07043cb8c0b03be155426384d51a5237d60228460949f15b4666855f1a7211340eb8f2f189e3e1c5da41c1807e009c5278a4b210a1bfc38b806900d6025c04a83a304f60c740de81c11be942163858bb521070624840c02d011541fe3128658a0fb0a3c2da4289803a3a241448394a0f7004400c8272a0f311dc250507788163b7a83ac05b014541ce02a846d09da01ea838c6410cea3b7c1be841320df3c841b1506d81b604c2835c167079541a633986a89d6f143c75b50678002022a820c19520824122356c41d0d5941962fb87f7205f1f9c3dd85ad0c0e132a3a9c0450a1e40ba0b9c1731c1d166615187530b313e360228f8d004e113437f87970f4e01a423084a1024a159c103808b0ffa1c347fd878d0c6211623d0c0ad03be08d23a9c7a10ea53f660118fd8a0c741847349048a0c3008482fc1950115417637d84a0a0b705540a08394a0b33d1c37e4e118342384282bc6ef0e1941560ef80a0a0a7110411b505188820cf2827cf470f49413638e87aca0971e946f58e34a09315b425046fb8e0e1eb237bc00f0dee1bea823c69b0ab141160228f8d80423e32821c7990f514106734808aa07f1454243475f9bd61d7a81ec4990376))) (q (ReplayFast.packedGroup 6 0x12a2545c0311df11fbe1a087ee94e700d48854a6f806e4432535c4952139100e20191469487075c7464a25830a39e24e1c6411ced26d601689b4916b22cc44c86c711692706781826c937b397411b49bb9ce211624dcc3611109094e1298ab6936f103418849b59fa20b54388874f2305181628785428bbf177c2a3425384a63b4c50445ff8bae151a294c5d1012d094e55489b50a522b2c24d802d010e024c1a283410bfe05344db81fd212a06542b686050e221c3c3858a8b1c321d3c70187a71fda0a542508a97149640941298ac308a63d824dbc5ff142a2a5c5188a1d103301542408e19006a032400e828114851e8e259918a8e3306248c446ef85ae45f2304c1a103aa457420582308b830b447794529942a28747698a09155217fc4da80870a521704302c44d007a015482b8195144917fe247802d089a021c1a38345009611dc37590570f121e9422b852309411706554848f138228c454b90951c121c248158ac28a5326d4554848f1382172c016844d010e18142ff8609028a462c70881a109661bbc01e8eb1015e298438c870f0e26380c561855f0a1e14a43d1852b0be617040cf88188e3300d403f8a611fa23f2c52546ef891e00b42268087068e0d143778719012a06b479749b5955226f450a8ed3137226d44dd89b6937b123c016844d010e0d1c1a2803f0dd6415c3c487a5138526e6554848f005a11340438347068a26f437590570f121e940ca89b9138743ec29190cc937b2aa424789c1007a012c01f89bd1372425470487092056270a4ddc44d010e26ec0cf918d20ad26ee554802d231a38442268087068e0d1437587a5137629cc23e9168948700d40648eb1028a0684057807f01f20eac7e582b8942b06248418e5b231127f601a8eb1028a06846f48e5d222927068c389c1033e06240cd817708ea00b42268087068e0d145218a6b21f212cc29190c30f4e003c02589fd142a207601a881c94d7021c1a383450f121bac025848114d5290e8c3819f14dd27060c4819b02ee11d4016844d010e0d1c1a2918d0dd61c2437e87890f4a023487c84590a46430c5008a1713820324761806b0072092c521518d807e27128c3c475089a021c8c3905721023b4c01f87090e1627044da8de70f4e123c8b490492312270c4dc8e11136d461e8c38a8b88ea463484a870b0f4e45542408a8aa31b11d422687fd21023b4c25987091bce462450a89fd2316120451249fd890227f28c5c035028a3c1250ac481142946261a383431ec5461e22680870096415e1a38345005a415c8404e479c8e178a8a6c037229946162408e189da700b41a38341149e12e47694fd5805a3f545275183868a0d0401582549da7066c769870ca30311343fe4e87868a0d04743517f868a0d04015824ea2fb0d0c1a0819308560fd28bdc04521651e663cc90489d3b122423d90f69bd337a403d8e9d00f937a602980511bd2203c04051798a1e34ea8bbc7c90e26293a758c0351d6145d60a28e609be700dc6f951739cae3c428b8c055188945be02a8f1aa2db3bb40364eff807e3bfa8b5c0e7003945a6245855f0941457e245915ea03b00fc7f34e818a1e14b2353c1790d4d1c9e2b6847d004e12e409381911d021c1c393901c9fd305e47f451679f5e1bf281ac2e320691386270846a8923113c28784910ed9434e295848b1c06434a8b2c4992055412e247904b2091458e3c487931bd61c1c04b831d00d509461288458a2c33de4098515f8ace128288ec1bb0932158c287911ca2ab123c82450098a1e40220fbd15503ee207a8aec0c902d93c9602f8f24a2b7066c0cc8b409dc30be478f43598c660d625cfcee1173d456629c84be81e7191c07990048cb70e9432d5157874a197a8a1c4032285188e311865aa2ab18a41ab5153875245463208362a29f03bc0d1514d856209ba20dc41b0d55452e3358692a293123c627cc4f1cb11d363a68254a21314548848e5b011d451e3378692a003008401f900100d545162c98fdaa28719bc29d8692a283011c024871e9ca30ebc1b241098212394289fc3af0c760d8a7d7c4951f5d399e04883f90eff1dfc3874e51820e058424280948db30ed436c8e668d3f00d472845578d3e07842ab513d8c72199a88ed11d0a8544ee38e87d2a273424c3d251378af608d289ac195011d057e0d8817b01321c5c38587350116000c0af508780aa421a899c02b1fa144c623984e308dd0586061810702c1436e02090daa25f016c00e512d89b216c41ca50c1893243026f8c1911be1445e2169116a2570eb41b05129815e3ce2163c3c5058d449e2638472a1c7376413d803f012a00840348107080a438a773c14d1dcd449602381b50129416682c80689db3004476c51238032112c2375121892643da88fc0371e2916ce02a846e8b1b16342d9511d8fa61c7404a511b8246157411a51199cfa027a88bc67f07ed1fc628a87f0a22b07541165113819a07440b7511187560d82887c1971d914436155823b04d5442e063813b01fd44260c48160a20f0ac4057833ca20b168c2d0861e842b088c10a8806a207029c10d80a29f1b12247c65101837238d287fc05b0b5e11ba849c49521253bd638687010e121e54022849300d23bd42304edb85be3b6a3b8c5bf0ee13ebe0258deb0f2a3ebc04b50fd8a2a05fc0b050fb804e11f422b50f9805a) (q (ReplayFast.packedGroup 6 0x51c69e4a95942e2a52081c007020545b614f916d22653a062b18e809efb3df41ca4151809e02a40a88fc29d1b039c746519f8afe1b926d9c0bb1b6541ae063906aa333466463a519d88f209d27d2cfa500d1466e63a8dc31c9e32c275ac0391d6946666d38cf9208a2d6a8cbc1e7104543c60bd90f1231d465611f801ca3270d2407f51918af2411a28cc5bf0a321db28c7c17b1ff9348626b8d20a31b173c2a04f9188ee11f45a94f858f4e1ea47c28f90a3130ea41ca518783be029a8c1c4c306be03fa39cd17d0e723d2a8bfc4c7035a18128bec515097206142954eb38afe3aca8b9c35d01f9454e2468b68a28f195c3298558a1ab016c7048bec8fbb077c18588228fb7011401387db00d51ed686a87b50fb91f6e6fa846322f6042c3ed47718b7a1dc20a8c03702a204d288ac40d08894436328850aa2134424166510b889a1e543a9876ca2130ef40b24df7896e12d46fb50c98f7e132a80fc027024e3de425c8191203d42fe20886aa9fc713047f1509d891a358a37dc6fb2199422e2d884729f23011424480270f4e1e943d4878b0f2a1c0487d845921ee3e44035507399f63de4623506b819207d27f1c0cb1fc51f6e3ed8e270fb90dae1858ecd06d6029a7ffc23f0b213fe62af8b209f97016c26a84729f4b035c37547e58b0a1f942d64f878be22fc27bec35d21911ed63da87ea9ed31be44044e5b8ca6195418585ea8297052c72d40cd819a00727a9c349069a09c2769c04f1dc53a9615982ab0729399e08983949cb70d747a34df1803a031c7744cf58276031c090416b822e05aa65bc1b318752a8601b82b31541328e00d826a987705f47644b27861e208a568c69b1d992ade23b8bd895430d7413545438366146c2a14a7d832212e47b0416b882a05ac0fa4a719b4e11e45ad4a618326083252cc56f14ab10bc1064a4b809e00dc74447318e62292c0c6819b1915292e3988c3b187d29261348ffe948f004c7d24a3d86920d341394a31855e0d741364a2f8326067c67a4a238356190c0d34a21805a062450d8a1d9c0a024250dc515031214b250bc6550cae016c2394a15942a061c0cf8cb6942b328c0c48d769427338c0cf8cfc942312e47be8f78941f024472b845694133de43998f4a940b12342458dcc93f317b46e849f588ee36b24f6d1731ef12716593856b163d26d62a785510a0d04f602b81ed09ae031c09e812092c333ec0cd8c469233195423949179c122d9a45ec1951ec11dfe2498df48ddf0c0475f46ed9376457a1b9c48b0a361db21b8c5150a1e32ba0b1c51b0366058a1a0c2f70595094e2968531090a114c250404d84a601344f640638be635f2026c371009a0b441a18341005a0234388878106e6018c5508d73142a3b4c48c819f142e280433f83f50292074c0d08ab1083e04ce2bf823080c72adc50a804d05a200b404687110f021d3c1a1834105be1bb40998a1300c60fd4192917e8ddb013416f8ab71da60b44016808d0e161e9c388874f06ea271423e8e5b22d227d47088a4886eb074c751437386e229d402682d1005a1bba1b8ca6105ba01321b5c1ad0d1a151a026c04d1f950726048877f07e904d61598078826704cc50a819f142504ce53881871435018e5238a15141d013655489b503fa04cc2c9806304a60dd41b5834706e60dc41a28341005a11340428a61122e11f423b8a7505ae023438486eb0dda013439f8729026a27e40fe815b03a607244b088bd0c8a052480249fb809e02a475849f9943a285455b49b580c600b45308a7505ae1bbe04687110f021bba48bc9b5005a11643c98713011a17c416b8a7d1d4a28f2377c6ef1461073e1668f53059104ce03182530b9219ec48b81cf0266295448c8d72922f245c50a8ed313f224644fd8f8f142524661a18341005a24624fcca111f1e27e2099c343068200b40e781331442288c48cc2d7033e399a48bc343068200b45388a5905ae0234388878107f206640c38a051f1e286a0e7c02d14e2296451782d70dde1dfc0464133a12a06542b681330e1e11f48318e03090a14b2099ced3142a0dd41b5837306e211340429095032a15b4387870b20ae3abc70187a70a5a3a1c28786ed009a1cfc39481cf0266082a031c0631f952456269861e91bf077c0524643819205d231ec64506c518e673e8f688663195c08e839480c70bdc16482411e123e1c0318209866e0ce40f1c3b10579018e0568a3105ee0b24120824300320b2c784833f0682018c19a82090b4a1834307863d0c72191483b80a71ff241ac0f18919122e382c3618ad084130d042e4867522a6029c7fc906b122a23bc46f824b1495018e05682f70592090412180150032006c1658f091f0e0d04226808506620af41d583b70412164c2d2863d0c8603fc0d58ff920ae23bc48889191fb622e41f48063168508261a0802d0b9219d40538ff920d606b40458911117203e438782091d5e271455b8df114113fe60c9819514e13f4670583349f670b3476d8fb29ce3116473891689f97094c4f64f8784a637e44f64f038b2637a633d85c893fb02bc4fe439f815e37a2128c03304a10c6e1cf831a9df305fc7fc4e8d80723f2a4bfc18922110f5e4bf83d69d0f1224845411588fa045273cc48120e5396e0128e8683ef0e740fb45578afa155a565c031217d12a62268f86818b0d1c062445188a2) (ReplayFast.packedGroup 6 0xb4046870d0f1a11640578f1d028a07f4030804d01aa0c4c88f82dd00de20c42ca812f0e521cbc3fc86010a0e369a300d085005a0234386878d08b218c4384844d010a123c2c48e6f1b5a2a6c28e856b096a1be43b685bf0bed17e678081ce8a0f05140fe806101aa00b4046908510621c24259812f1bd61e548c587292066431c6588e17038612fa084c115005a3efc3b98115005a0234842870b09661e9c0848b5b16c2123c2c48e6f22aa15ac8b48b530aba2c8c5b78b670292135428382dd0b921b4c2a9410981aa04543b9802d011a1c3438087091bd6013418983771b7a04240599017052a0b7481a833709360be46e34109862603540268377005a023438687010e1237ac7768aad202e0e8c3c68de703fa12f424d84991b86384465881890212458439787f90bf10dde01691d306ed12f61d1803f1bb2025413d8a3086ef4214016808d0e1a1e3422c86310e021c246f5848f1cde11340428eed202e28f46ec83a306ee1804098872f0e561fe472184bd0ad614742fb85d10ed91dce4f8804d022a00b41898c2b011a4214386870f0e161e3470187a708b2164c3188eb7180630bc0ca84b5209215b424682530cf617241708c0b183a1654746867d0ee61fdc2fb4eb798560454016808d0e161e9c386878d08b2164c3878e0313e627bc617916918663f8c7088bfb031230747468c3905ba172434386890c3e090c0e74e9385e60cda50ec02d033e287470e4e8d8ad619fc1294e1d8cfe3ada3edc4891d3a1f6c2e6910a986b110416e833c957b123461a47ff828a46e43ff4589805a0234386878d08b21c2c3d387090f2a37ac8428a75218509e613c85890b3128f6750802d23a64392518c107080a38723d8c4bd0f6204c24ccc6cb1331045608a9059146228f473a82d1005a064c0cf8f21223e0b8c2c984590f1237ac6f78cfb00720ac48f091750402015454e4a3d85a2416401c8a310562478408a802d13e63c8411e911f05ea2a842c98efb08b245d43c98c030e26064c0454a319dd6416408a8a3103262af2518c03905a200b47ed808b0b261c245188a3d1bd6172401c8edb1e423c5433a82e305ea0a547468def2002272c7f58b52957b3bac82c811505a2067c67d8177005a3c8477082e3157a164c22c87891bd63a4c8d18b5a9d27123c6ec91b4957b3c8417a82f31db60d2c11e803904e6172483880c922262af47494eeb95ee30ac82c8ee1186e12347758c0320c630ba775c11520b23c8417a82f31db627cc4f7803905a211340a391a10ffa3f6c25985931dd63c1483885c8a343067c6175059822a0b640374201806a02bc0a282009def19fc2984e75a28a447a6f4c0c91a33068407c4115983a04546b991db1ae929ee6bd85ed1af929e68128dc2937b40946e54115983a0454016844d1ae6338405789bd02ee1ff47ed808b0e121c2c6f587950f4e3c748618d6f14eb475c8f149bd828a02bc53b8a7b006a0b444de82b1056a46cc7dc80c7101e0bd416449bd828a02bc01a8079137a051401a8ef709ea020209dc13b1e6d080603c8e5d0679045601681151ae62d0c60e8a7514f2123c10083159fb6022c800870b04960c52103cde904a50806247802d239e4334100820720b10456168802d1ae62d0c6708a7b14ee307453a8a79091e045412283150e161e2c045845908ae05dc2c984b3146200e478a8f1f05520bd48d041159a3204540bb91e91fb50456247803f05a200b473a8459022a1e243c981231bd61c1c6ec901705c60a5416483350036005421d8fb89ceb0b4401685930492092c73a85c88eaf04c4394875705dd39d64bc81ad1c1e39d281ad017206a376273ac02d1ce947a61259000a35f0b8c14a83349ecf3f8c30f42758dfa09d273ac03f1cea01ac2598f669ceb479c091802d089a021401f8fdd1cea1bfc171800f05960b2405e9071235d479e07e9071059a006c00a80faa3cb06ec81951e394d6431c8198def04fe394c713915893d710442f442ff93d637bc52042fb85f60bfa8c9c34f232547861a4834d04d5477e0f480a085ff0bfc1ca51dd9a5a12a462651dba2aa47667349094a3af37bc2ea8a6a9ea7064c0ca8b409d8b00e47a9801900ae3b128eacee11a0546260858ffaa06f0d248c44e8d847a0b6c01c90371e2a09cc00e8e8d1dbd474e046870b0f4e1c246f5848f1dda38d410290c2a3a30bdc41151cf891e1e9c3d287a90e1637ac3808e591c6a07fc7ee51cd8af23922538cf9114e1472e5558477153146b62bf91a491bf0d2c1a682ce8f43067c0c38cac8c7306848d642fd815a237c17e857b03be451c82a805920b618e421d87a0a39302b48e3c2f711bd3c465b784791b6d395e7888e57151547160eb8e48a38712643b651c18032005403d51bf8c8a40128dec0af1be5447e158911ea3772c0c4f68b60938f272c4e38394a2eb02bc8ba51b99cba39828dbc1991ae939167228c7aa0b300fc82c51b59686067c5b051b3802a006400d814500f20ad47dc51b1803646be00a8100862b1bfc38b831498ff06640cf8c7ea35b032474951ab85b60b328d4c35d1fd53bb67508eed1fb9469e2598f049f7f164c7df4d2988ee34a279cc0af05623ce28d2c6510ca61b9a896c6e90dca199434e8feb08da44b42374113822608da8d1cdd90936371a089c11304651e161f2887088671be43c28432a343)))) (q (q (ReplayFast.packedGroup 6 0x110c2e29097016e0c2c4498a331ff617c454489b9157d171643289311ff628cc215834d06960b3c17190b51db60c4c1c2837b0886442c33d85c50ebe0c2c2f88acc912717c44f3475f9ff60c4c1a480b71106224c4e7808f13a227341268def0ebe0c9a4e7c7110e121d8c3c08deb064e433c17f486592623fec519842b069a0d2c16782e3216a3b6c189838506f6110c885834913ae29040c9808f0e221d8c19385f1052a2a7c18580b7212e21942e2889292633fec519842b216a0d341a582cf06260e141bd844322ea446c05d809d126246144e781ab06960d2441a8910939f0d2c1a78177032605f40b689cea30b171c85a5175a16a0e141bd8443016e446e2e39096a2170b4485a50fd8ada00c43cc84b9090a423251ec47d147932462448c90a1e30afc13550b5869a0d2c166509786960d24849c88311120f6444b486590ca093444150899bda420283cc47702113c4e0178f129ff739d45314f3f8d96083273ac34d06960b741664e6b88fa0422705c70b0f161c1c7ac49c79cd243321c4c387070a0dec1c489c6999b00a47354c4b869a0d3c79f4931869a0d3c01a8f3e906b24c41ec891a8e071c0c03645db841618143cf87428b57382c7b744a7818a37e459180c50bb603542d58c4b106a129a625c0c519f116ae0628baa894f0084042847b008a124c2278e3f011a1c24386870b0f2a1c043d38e9d0efe01a425085cd02160e8c3b68131094e14d43948e17099503160628df90b56312c5a589b916c127762c990b48b5703147848ccc818b16ac23d80c509262f448318d928b5703147848e74818b009c23c80c51e1216ac4dc8ffb1f1a1c2c844808a8b57176c062802708f201142d587930f1a1c1c3d4806b1d0e457c2f6829513b627745f28beb05ee3bac16e813d066a090470545ab8bb603147848479092611746fc90fb09662f9c82487a50f521e54380877f22f6131c0918eeb21b244fc2418508818b009c23c80450926113c1898d731e1241e40c987fd21023f6c384870d0c621e5438090f71d2a01a42d585a9025a03142cc5079818a2eca77ac02708f202343858f8c9ceb031468e4ccd9bf203145964bb58cf61b82598c1e9014d2ca673a870c93e307a42aa45db9e1237e45948ef513e231346638b2d0bb62eca4f8cbb51bf2333459889b908ee176c7c6870b13e2396277ac0c516523bd483c847709262e1c3cc8be6a0f32eac77acb291dea3fec4dc90459bf22d827fdc9b9010a11dc019844f008a41147c6870b0f1602347ac90fb08b21bf4380859704921e543d486eb0efe457c086c10d1ff53bd65948df9164637e4019845d0906205423b8493210a023473784b30aba3bd282cc80d20fd312e6fc8ae4974b0ef40ba4b299bf22e945948d1d189633143058bb0974b2e940628bd119d611ec8228c66974b37e45a5460b88f641122edc479208903166c58ba520b22f7c67c804d010a011423c80d50066124c2278dbd20c20654384870d1fb61ff43ca879f0e021e342cb8595096a43dc3bf806900d6193488587530bb6049412385bf1bee1bac3058563018a06cc2a34ba59b16416423c845d1bf241e48cc8ba4a0f32f7c23c904518e941666fc8b5aa06b07a43214fbf82ce069a7c2c8b7225623ba644c1ab19113cc6320836886e7074c050434185ba0d02006c51b036605ec042849721e2022c00687090f3e0dcc2e785469e2b00ac85e4f1386aa0952698c02b0052312a3a6c19906aa1d340484d299a5234c2780c4771b693bae17b8f969ceb1e3422d4ab7956e2f7a5d4c56d0abe2ea2716c5ed17e534de89580808303060464f4c4182a615fc7984c3f9c5a061c0cf8c3e941b18f48a885c893734764743483585ee3c7c666881585b2338230dc6130c35180602a918486ef0ac401b823d1e26447a154c2af05520e52163c2f5058d04ae0d8881521f904565238ec2821304247758115062620d41bb89ed02562d843008dbc906b4214189837713da04ac5b080af1b7a054c2c48dad00aa12047309129106a0ad406d89b886ef01341898c7518f600b4046870b0f4e0ddc2c491692376310463741159dd6042408a43158a2a14ba08ac115062a12a46de431598ea04561898315095204545b08d7509520b640cc8e751a6d045625491b702290c5602683151c8a31847ed82d90b26447c0374315941a123c5818e4506293bae0848eea81bf3de43c78e030e4a12e450480bf22fa06b488d80de9dd72fe42548c2e9d6f08e43754c0b989206346054c49988e064c6304c41a04a3202605c19919c128c62c985c893e331240c98c40937b122483c477385120a341ca412b805a113404690850e1a425c318808d0e1a1c04384808502550456016844d02290c5601683148e5f1224866854b891200b404287a70f4a1ea4385878b0e023d647c2845908ae442c31884b50ee109e62a58472825f0bcc806412b9dda00fc80b83a31f4a091c13c41159fb61ff4045870d0e021c243188085007e40047ee8fa5049604ac13c4109805a04543b981091f7e0134016812f011a4214384870d0e1e1e3470184590c0236f467c8195155a1e546f5911f05ba34c42e485950cf63a046e190251b4e12548639093224a15746fb85130a591806016808d0e161e9c2c4860122aa45a4679902519fd180667d8dad22be26f2283c055090201fc333850c825f) (q (ReplayFast.packedGroup 6 0x3d7c1b1493795ca11f45ef46b3926e1b243598950926f2564366894e926b24d449c8521126d251e53889471b0611ec6c54e158ca6104481b47699c2a1da45bd818b17091da60c187689c2b066461f49c1923e248c35d892683f3102c0fc912b075a27040a484429383102c1d681f906c6183481b824105e63e5a4a3ca7116950ece0108eec83f30eb42058947088638541d98f0903f10ece2058947076639dc2bc89c09cef0eb42058947088639dc81b49c18816251c1d684430ca6194411e82db225e0d7c4e083b30b861b824e0c44305b627041948f20a29b447c0ac4e159c2a0eb42058947088639de11e82db1f9938561d6840b206e186c306907706ca39dc707494782923852468c8d1229a251c29f8950a29b14ec29c894891a3234c468853711b5385616f840b075a0d9430690370c8a453452382831c29453610b821f075a0d94307816f20ed44be1d6836502b219148a6511b949218f2078c0f122d50a161428280a1c7009c24c90010952022c38687010e1237ac871510b80aa054c78d50f18a1e157c69d45ff8376143c247856d0e2e1f342ff80989e8712647a150cf9bd61d8404a4fbb805a3eec7f345cd8b9a43da84fc10917953ef60138fbd1d41425e0dd8a76a0cf123c3c4878d1bd61e543d49033218e14e425044bd9bd61c0425e8e94a0bb0be41654fdd84ba3f72140c2810039397632f88529a7712e469d4d2185060c420c2c64704e5037e0c280de80f7054c89482b5055a01ec0f081db06624434407407ba252054c0579147046a397421a807b1a42203a827c02500cd40ae6ae829f16c1409e0dd81b1197540661c5837d056d404e24789f722a93fee8c08fdb0e16145c7fd500ba06641344de4ffb8f4e26f27a8c0211ea229aa7dad1650e124182006c567005a00326f2c04b1f4933367da8de521812a7e0cd8ccc92fb15ec8e2497b808a2a7a28bc7090f2a37ac53a43eb8e8e1db42a487c10a2e1332187c30f014d0f8e1f183eb07e60fb44ca43eb87c6261c1f8897a87c70f9c1f583e312f93f761d591509c9b0d241d5839493230fbc1ee89908c5318a4726881e93270f3c1f483e113253e968af904d1fcd3e5602d9075230e02ea6fdc025053e37ea7c6c29f00dd37b62bf8dec818b07f4062490f8072460a2c8c5a10b2105ce06481728c6b18d44874d31805a34c27afc23d235533d60288cf494530e145144e9b81123a6a4d4c9b91f1926664cc89a89eaf1c2c8994f43a056447438490669deb07a47554ea79bd61e548f14e55836238c271fc4810d3d38c6247803f209e4332700c04b0d3617a42f182e30b4e39526f8c499010e37ac3b680091fcd37b621f8f949a7f07ac1e286429a330c2c0f489ce971f384464d4b818882467a2c4c4770b1127de3d389f70f492ca6012829f00d5164611f85af0b212b361a58ef4958b0a7c80c4abf9f32025a55cc0270e021e347ab9016953f122423d905c953311d42544a93877a3b6a544c23d0bf129de24d902681bf00c406f4a6d80263d0a30ec19f1e2916ee2dd828f0c3a0e52531c019002a01f24d6c6cf1359268e35c86c10d66268a4d6c6cb1359293619483b1222929060168b29012128fe0168f5f08b528ce03584bd1fb9287e8058716941722f40ca90130f920004389905e940f06347188e7e8047008c7d2433b815a0c0419d49ff944605c24fbc7351bd604aa4f3c02d089a021428a89e693df1c5c3cb91d693cf1db4384837293b70b0c05249d780421c2c1b949d1831239624e7c04f014d163e145858f0b6d246e11e8df0922337e4084490f8736036c1ad48f191e20b5c16a8d1291e334fc16c8d0887af23c41eb891b121e0f3c488491b87c20f5448d49af97922e040c28b8e92631ac444b48df89f6427a3fec0a3083202821c4c38912c22eaa1c4c38917ce063463d4389832206545c343738312022a1a5c47b0912418a19fc411081619e217fc05b08dd051601a8349069e051468c401f803e2a0a128c48f1bb100ee01a8e00803f39d41a5801f1db60e2401d8a63149a278414f838502920354013847d03fa0cfc1a4910b06e645b48428e3f0e221c242598007000a01043a78de701fa0944127906d02ee06841cd87290e561d941ac89af1572287c86d83bf1ec500ee1c4802708fa0dec1c382b71416298c52687fd0906298c526829f0076278417f910b1c7e00fc4f747fd853e0d244b2835514ed0dce885808c869b0d341a4803904e10bfe1a6834f225d007e17f8011003e00d41b989ef13c21ff48e58a0b204a237c25c8ab891bf2b143af8ab88ffb442c046870b0f4e1ff455c89ed22d2281a3fed10b0ffa12a42c4902515251ff6812858913fd0dce4f0910b070a02a41b98fc51d4606b45058ac51c9e287a17fc2ff11260e1c1bd82b913de0e1402780a91ec90bfe1a582ff1db60e140a2919309660d3c1a480f902ee11341c3837b0572237c3fe89e091bf0e1423a917123950bfe1a58edb091e024c85a88df18960b4417182ff006624c423b89d714da27fc046835503321c243868deb0e46025c00380050e9a273622980e285ff28fc4fb89d105fe37b45654931953216244f0489386963b6a432c38706f60d341a490f08ebf157c8bc45d3913e174c45245c5814e3a9c052438594ee28cc1c28193032e276a1c2c8651ff628cc215834d06960b3c189838506f6) (ReplayFast.packedGroup 6 0x201475042a58ac6181201dc349069e00ea149c01f1555097617190ae8477221c1e6888a845722ac45686b1115d085e362865e83f300b472f845a837f3bec14941b788221aa20bcc3211ab905b6398816d172a2e140bc8ba681e700dc079416d82da38cc5be416d832205fc5bd415982da0564292852111c905b64ba89770a4623aa0acc52711cd04de55b8bd081e70aac11d40b983861ce2058c0b902b20eb4058838b088605240fc8159075a02c41c58443042e087c0b8818081730eb40ac80b10716110c10f822701e621241d6815901620e2c221821f045604dc33d80b9088a1abc10b822703fa0b04426816d10a6148432c88130fb215dc41c849f0a72211c278884a82db19ec16086af03fa148442986591da215ca09bc0b902b202c40fc83ad0716110c1138217088a087c11580f310aa1b5c42682a50d2102e61d6815901620e2c221863b114d02c64548ba302da39dc20783fd071e3bb470a815903f203cc1d68349016245447208245037e097409b85fb036e0d0c3578e8b08061a4c152840711ae256c4a9853b04c202e2203c0f3080617ec34981b70c4e233c4a2893f2286098441388e5101a455a201c93d0c4e25321a1c1590162390412e813711522e8c0b680f30892089c152c8490c4e214a12ec6db0ea904de0ac80b1037e39044548ba302da39dc207838f1c2a07e41a48137054a3a2c12e814d01750a960ac80b1037e04dc4548ba302da39dc2078e1503f21124113825d909a3a4432d8842837f08ac36e8448826f05b44548ba302b2253409b86af187e112209bc16d1cee103c4548ba31c2a07e477680b102b2248c1d691511d7a235c4ad853b075a45441228fdd0cde089c05c40b181e607e470a8e77081e05b44548ba3075a232481682a5016204dc49088d512ae24fc4a9894b0a760b04201413781620a944548ba302da39dc2078e1503f203cc0db81371382140c4b98de5129904de079816d11522e8c0588137036f18943188940826f03cc0fc81591c2a39dc1fe840f02da22a45d188c9054a3bb41d6902d080e02c431586b504ba03cc09b81b7068606fc46b434381e60d0c48e864b12850d0e0df892312b219b48a18521104a1ebc34141bf8cb2100c40489251cc6452a0dbc95b128a249c4ae88db11da192432c83a50a420d0c336827b1012204c3bb876b0fb215cc0d783c2826f03cc46c88d109e21aec13d81370a76256c4a289270c9219641d28521068620243b581b7037e322a09bc0f3119e235c46685210cb2114c408880b0fa2390c09b84bb01aa181c89582450b391aee476853b11851ad607981f902b2385473b83fd081e05b44548ba311920a9477683ad205a101c058862b044e1a464218e910cdf214c32dc40310ad18ae1d6893d123e253c318862b04bb097415c464b9282192c472462b91a62534473864b12a1140e4ae88d9129e100c4ac40b1854a0eb4464902d11522e8c0b68e77081e0e3c7768e1502b203cc1a4863b06ca1d54745814d0a0613cc2ac88d11b322d9c6e58935217611e405888231b61101e48088c711fa24344858907120a18c429d86b52296100c41389090f7645642798902854b0eb4464902d11522e8c0b68e77081e0ff47768e1502b207e4079822b08921abc36f866f054a2404463890d1212241c318840711ba196c4048e63229614fc2768902880f097480c8073107d0a961d680f307fa40b4337862b12ae24fc4a9840705820a92325c66d0686192a315c3ad07fa40b4337862b0d22249a315c62b07fa0d0c348895b11b6192435d88ed04f60e9432d88090ed6043c27689488d77097480c807310ad1a462eb8407104e20a440687f90bee0c7483f885311d201cc05d466f924a2574485895512b219bc2eb88210d21100e35d8402919307e477682ca90434164413475582921122160c6270c5a2562152c8210cb102e646b895b121223a48a185d704f60c7441382c10eaa024c152806101711a4e4648927124614ec3498827101a41fc8ab892104c223824b9c6c50d6a256a325c27b0c960e9432d88090eee398c3b583c3037e452a46cc94f11b214ec4ae48a99dda07e44b980ef11513a4642688390a76215a201c6591042100a4b9ceed03f239dc207915d11533a44895416d82ee39dc20781f9115205b48ae8b9e82db39dc2078eed03f205dc0b648a982ee39dc2078eed03f205240b6c18102da006c167485f9a82066462c485d96162b840c38b4090b735040cf818b1719149e4b9852712ed14de42e88a910be14dc42d4083810635f2454c5390a7622a273bc159075a39da776c159075a103473bc443206e18344534de58d622542630c05f211530fe11388529747087c8a74a0d97562f7c5f68de517b126be6fc8b771222308a3b4cb971796062c5f3423b847609ba0c0c769135e30fc0cd8180935f1da44d74645975a129c5d143df830e067c65a437798c22f2c0cd8d7486c720f442183dd10a90cbe197888b07b621f2197c3f307be21ca132c53f097d05661d6815905ba28320acc3630c1a19141af8349075a453421a82a902b20b84523415986920eb41b1860d0c8a0d7c0ac914d086a40dc154832f05e608ec19b826500390cbe1d681f906c61834322835f229a10d481b828d1ced05661d68227065e0ddc0ac48a782920d9242ec8af114e14fc42e4e7785b63af21b1c3ad03f2))) (q (q (ReplayFast.packedGroup 6 0x41c204454f8a9e387a196c32d1e3d1f1e76d87ad8cea38aa3ccc0a30432029a3c7ca4d1e411a561bf869486af0e641ab472591e22f145db82d317611c760dd8fde8e2b45f47f482051e9519a66f5879523ad0da632383688cb7002c127455b88ee00b422b90850f120c6471d455388ee3fec84045038c620a6c3ca862489a337242f88dd68307060c0188724879b203c7e8430f906a0f341f28924837f066478a418f837e2e1c5e8859317ce0c3c5cb818f069f0f2476d430f9526196a0c7c9e513c244142c981bf170e2f445f38a8b0f1e380c3c48deb031e2f2c790830f05c60d3c5f681d7033a2f4425c8bdf0a062fcc2be84d11c9227c476545038ad63bda1a7ca8b0f1e380c0ce84b90a1e14ac2af8bde861f16842d1823d214e073a100c5ed17e1063e5e581bf170e2eac0c78bd10b262f7c5f384b9151615b4100878f090a401a100cbdf17a22a2c39387990f1e2b9409b8e03204a0d3a0dfc9e517a227842c981bf15ca009c1008bab061e2f7c22c86ed0f1a2fb43d48fe3220a2f9c8aa90490eee2ddc2468bd917e2135435085e90aa60c042bc8455978217cc5f94315832e3872187c1bf126e2f42100cbd1029206fc57280270b2608045f98937061e11645e087890f1e379c701845509662f9c5e5867f0f8e2fb47088b970ed20c5222ac2e117ce00e47828b970a2a115407d801b017a1da4884445582ee2f2c33f852d0ad62f7a187c20117e617cc5ef420184022fb40df8ae517ce2f442c98bdf0557009c23e8e70840315fc5e881bf15ca009c4f289e10b263f8c88286870d322e045e08bdf126e3a3c22c868316ed06fe4f289e1061e40945ec8be7055606fc2bd8fc517be2ddc24484550ad62fcc1008bc11c023e1a100c2e10562080222acfc516ee44e486141bf93c227941878be705563f8c8828bd117be40945ec85930a062ddc24a8bab029a00e44f289e122aa15b43d387a513ee402c3c58deb0f2a2e5c0d684551bde431c53580c90c8612cc17184c70b4e03fc75a83c719ea09840df83948a072eac334902517b214cc4f189df1bf22f045ef856d09123a1c3d387a50f5a1e2c3ca874908b21154000846108c6131c38a81ad021e156c6fb86a10b522fc2187cbd10b262fb45f382ab061e140c25984550f1a1ea438e8bab17be122c824471d9bf22f044f289e10e39140e1878df917822fb45f382ab17a227944f085a10b46140c38ec1511f0e2f7a281cdf91782013c0a6859317562f7c37680030e3a122c8248bd90f4e180439a82610a051c762c986ed0006158c01c8e870f4e1eb439a87490a06096c5e58cb7172e1c6e064801c8a07140c07e80c902ee3ff45cb430f96ee2fb40a6871b17ce2f7c0a6803917a2164c155855f061e2f648059067038611548d38b96861f180402a848110320ac45cb830f17811c6e410805509023fb2155c2ab204a04da155c47517da0aac4fd8f3916ee2f7c09b8bc10c02015440c8b97061f070c236855f093227944f084c709b2134c3028ea5220a1f4c38e8a7701322fc417186a30bd10aae5f68475029a00e45d588a704b20ac415982ab17820c3c5bb871b007a3fb2187c47513c2013c09b844705fe04646f087e90fb20c3a38dc56303761c6c7f348a78c0204da38dc71b1d5e1c521a7ca7d17d903461a780d12209222e1bf836514dd21be43791b718f521be0cd8e448f8f143c2b087c690af0a3c71085e2907f45dc297482b9afa0b5c6b24829982a042461146f38d7222aa32ec861063a21ba292c3b70a49089e1138eb88c4f0acc01b808114c60eb413540cd80a20332207c3a70de6189a052c40f081a0292313c6270cb91b6e36d853a904f15fc712421f843e3ae2412cfeb08e50de632783790f7e133a09cceef014d02c609c80b0904304dc506428f8bc60a3c2f4481380560b6404647d997562fb42b181ad1bf22f045e5910f1d5e1eac3ec8bd09023163c00e47d997be2fb42458bab0ada06b48248475026e24dc2238df9098e2f04152c2a50fa61d2438ad10f179517f6287848f010e15b42ff90a30ba2173c04c913b0a8d167e38a90168b37166c2fe859e8d8f1f6436348098cae443232fc65f1e41149614185248463077c1184805890216bc2d9446b8cae195423547db863242b23ecc7d9130e1ac44c247d98d7a1adc4c546c7931e2624363898c8c530ea41d88270873b0e7431447af84820c0c16446418c820d92392c0bf0a2a12e47bc87890f1e379c3928e03211d1dde244847b20911d561c5837d057d1ce62478095209a4552399c50f0aed01ee2bd807a8e63157c28790d28dbf05bc0c046c585aa39ba35dc2f51f2d1ad62a382e30d531a342f4469388f63e22348c30b1f291a0e01f848f004e11f48b1466f88fa45a43ca87da8cbf0a0c31582be8cb728943998a8a8cb3046467a464b85ae338231dc323108918d63fe81f48c570df4188405f80be16c423746258be21f9474e45fb80aa12046f945a587461d622cec04522ce01aa2bbc087238515ce41d8325108914fe01c891a8a770ed4725452788323d22292c4191ccd0d5e31783e506ad102631a8e2320d9099629f840904ca452c3df882a8a0703fc01c85a486cf18ec728411f8c760ebc1b34119823e046225dc107040a41b222dc4790211101e23a81088807143c2af8f5c87fb13ec27a86e88687268c4d689a68583) (ReplayFast.packedGroup 6 0x5dc28989528eef004c81d412d80ea2f9c1c2806f15ca2f44012804508f61ddc3d4870100d60a643d287951d3a169c6f5856d12f6049409689df13c612244d689bb17e2394c78387ed16ee44043a349bb93be278c253875316ed26b623b8e87006626ea4d4cde30bed2646013804508ee12243d387a50f521e2c3ca870121f611646fa917b1fb2165c8c4498f8cd21bf24c6c1ad1da50e161c28bd093172d0c33f8b6e931315e442649618be631aa39cc5f1178114b62f88d9e897f0b4c1aa867f07f50e16244807508ee1ce42e5896100de00cc5e08be7192215b474387a70f4a1e2c3cf845908ae12fc5bb804f070a253c5f643859d5a2e1c5f3856d13ca0e1409e85f317e615e477a869b1d7e2e7c5cb830d0a2a19945da852c930f17cc6e8496188ee02ec5e0806f15ca0aec241829f10cd05fe0cb817f16091ce67c38bc0897f3a1c3d287951bd611dc0258fa50e7237bc53584bf218d256623b804512f63a74035812d0b0a09f43f285f10b31254e33e852c8113022481f46eb96c617c459d410d821a1baa03ac07519e5253e287836a927f253c0464937835a0b8c79449279eae01ba28bc58f0bcd01d603a8cea8a073e8c384407580ea140c5d589370a2e249c49f89531a82335c0cf85531f262ffa4a9c477070a192c47585f30de242142c4870b0b2612cc3d38cfb180628dc68289531dca04f434d814d1d4a0a3c7be451788ee122458a864b0be2421473788eb0de22c9428b8f9315d92556027823d05be3c84550853e80eb33ac03a8bab127f258423b90810e1a1e34839493da22234da03acceb00ea2eac23b891112a9248e00c8f968eeb3ebc2b587a51379079e23b891080eb01d44ac892305a2079c3ba8ba119a63004015808d129e24f23bac2d10eea2eaa0f3c2d1124612240f3892300662eac66c82d1011a1c2c3d385f10be633ec681895315a2341203ac9230a062564670898900ea2eac675877580560234386878d091239b484288d50a2e300a03acce1130e2624244807503cf2e846698ce7005639b449e855f0ad624fc7664075931233640198489175617c473690850de217cc25985930b92079c03a877483cf1ebc0278035070a032400e82431316396c1858ee30596079c0b3901093170e1467e8a391a0e157c34486871ece340203ac1a7131601d48f3498b973e069c47a498985b20b4c5ce498789122c5458c8adb01762c7c1698477006617c473687750b122c944e2855f15da3bd45904923891233045cd8cc519863324016864b033e154c23b8bfd1cda248c2f9855f1d9a334434d8cca8eeb2e7c3ba49859d4a3cda3efc7df1f0512fe25f82e51c4e394a4bbc4b90a5525d6826916892e7205c3d24905838624124aec23d12b6184c0e7495b9e4208f455083052152149c32c495988ee33aa39bc7371e45255e287855f0a5925562818b2292a745a467f493f99de1a6c674491f804a011422787a5068a20563d2871f0f2a193474e4503927e33cc23d85031756247c60188151d42253e7d78708923f11ec681894f1805140e281891f1a062546783858f1dd51e6e3cb8e0b0f35253e4f7870b102633824a6c0250f4e1e943d4878b0e02116422b806b048e008a4a5c5391be9252623d86690f491d4e0438489089e1e9c3d287a90f1637ac3ca87011bde3a743a985dd0ed91c7e0438025008a122423d844f0f4e1e943d48deb0f2a1c046f790331d3a37d4035827f080a043c150871f0e8e1cfc3f685ad0b16121c8518515039525162af8a9e927f33ac2818cf300de2eac49bd079123e4752312c6310fc9140e67989270c4a336449b85028c4b3364679804508f62eac3128cea8a07011423d8ce7174e335c475864b1f7a1a4c281462591d6192c7de85038e123e6c281908485370a6c312493d8be233b249bc47b12161bf438087950f5217cc74e91691a0a169c67f869b0bc524d622c86690f11249e68189258be23362491cccf0be23302490c6871ef5247e2538cf2923b112c775491b816620f21a3c1a122b90d161a283470dd524360e1849903123f7a323c6471c6d23ae32590b08ff714543fd46bd8d6e1af445840e591d6352c23e8b3681c3039400180e087e3012c24a8ef900063f821f6c3f107da21f231ec3ab04c218f2148cea9016d0a2e14582910039242e23d8dfa82f705ec7324909890211b2483cf8d1ac113f61f283568203040427e80f88b3b00842ce471d832a1c722fec1bb0bf924162af900a920712244de904308c523b6246848f183d1bd614185e68c8b19145f080c517ad1a168ee8bb28c5f18bc23b847d16a118be4768da486af18bc1ab86f50d092406174802d1f9d18a6314844291fb35cc23b8d6e91e32c6c23b8b1c91db11e45ac48eb88f211dc59c48e9870243aa472c4131db51d3614189b6805f00bc3a647ff80761ffa470c4791351188e01390dc874b0e9431148db80aa11b246cc3e91321235e36089ac91ab00b422c46db8c6e1b6a3a9c4850ea5152e23c854a8e5f11dc39748d3a34a44b2468c02721c9233e24a8e008bb7158c2ed474d85b21d323ffc0af0ffd016602c8ec4919b113482b454d8a9a111a2ddc6550b7523260c890fc8a33125c28c48c79e02371a461c19714b122a60a289fc914f070c646475d88fa2d3a205c40b1c791d063a0875c906b102c410c32d08891f6620689ea8813)) (q (ReplayFast.packedGroup 6 0x37ac1a58b4b1bf2308c6f791e50912012c0ca8fdf037244947f087110f0202141718a85150211747cb82eb0b1e381c6cf40c38782117403a802b0626122404687090e1637ac3d38353184640cc0d683c3128e030c5a543c3811a1c3c7018293188236842b58e6d08ea01ec6cc81bd1ad10d4e1498df905fa251c8b48d9885d71e54025844f05d617442ea876d08ca144c28884cb0f721f043bc8747078610a41a983f4841f083c0918d38886702b41fdceeb05ee006405143f98bda374a1e0c2d91ad10ece1aa819901c1030e025802b010a113c04683b31f361c2433482a1053237ac3ca83451bde40cc5358405020e19343ac4089818602245e041b587f60fe41e083bf086504f622785cc811301bc09e80c3011211740da413d827a022402684770186122422e8a6509062cf43cd8df5098e35742548c5b0a961cbc0a491690aba14146b084b31c2246040c48c98827b030c044813d124e162209ec0c30112117409e81b580ea26e46ae413d8186022423b88291f8a35846ae84a922d2316c3d3870b0f16420c87c87a31931030e037845d027a04b404484770be2118c5f88ae51216030c0da8701098e2ddc3d485e517cd06d623b8489036a242a231c5f30be20224019847708ba04f40968bf117e63a145bb88cf17da117e833845709662f9c4828f79172e462c5c3413d827a01ba14dd0b10e1a1c04384879508ee421437886310536467209ec45f0be212240448477003e1174349913305aa1c2c73790850b121e9c2ae84b30be62db424189cb15ee2d845b78e87095245a403a8b0316ce052409e8ebf0a1a1994186445f8be20224037848908ee117489982d50e121c343858e6f0b12379c3ca878d0f4e17cc22f80750ada457c6e78c2f1ba22b446e5445f88ee42142598589091239bc2318e850aba11dc2448c2f18723de42af8bf91866462c34d8bfb08be178a231cc371b9e3f142af8dd288bf169c231845f000a131c0e081ad0ab1249e16c8d40923f0dcc64c40898112351a2e6c76d0f2a1732044c5f1011105060aa81411c5d02260448d9e8fcf1a1c37146fb8e16417a061c48912163d3c6fa40899b26351c0448c230be636840618ad11b31030e5e88d4700de44cc244845d0112308c34987091bce1c3c70185f31b42030c03a856d0f3e1bec5a540c396962a1c5418fc306ea054c7e28ea3015215fc3328ded194e36640d681770a2a07042af8f4b0a56030c41b840f1155152676685491dc50dae3cf836a8edf39a48b4473f83be411a38fcdcb0d4e32d237dc04f129d179623d916917da17cc0ef919117e50a5e14e82971f8d02266c980891a8d06f60cf8e1c81132f44244808900de44cc2f987091b4236642bc869b0b4902265e880890096122422e850f0abe01bc899802b05aa1c243878e6d1bd61e543cf8e0308ea17cc04b91e505c601d40de84c71b4215fc0a985051ad212cc0cf852a8b4b012c6f58795012e24dc81941bd88ca15042d385e48113022459e808916c206f4044845d128e1692301c57f035516962d291690be6180c01582d5127d180e3f38b2e8b4b249c3d341bd95ca022602580870b961224227847b011200840de81771cb240047a88fdf0e121c34326827d1bd61e541a28701012e37d40348405063a043c2d241bd8112024c05a85cb037a3574349806e84eb0c747bf41bd804211ec244845d069601d40de82750942157477f870b0116162e0cf8d4084eb0d2c010847b0096021c244844f0f4e1e943d4891f0e1637ac1a28701147642620dec45d069601d4010847b009612240de858b0942157477f870b06e63a8439f832104e9162e3d387a90e161c0475083211d2906f68b4855f0f4a39b46f58319012d022623d85cb0912117409681fd01122ebc5de89d313aa1c7c25091690ad627045df408997ce117409681fd0b9601bc23d804b010e12242278ac5004a0a7c48f86ff0dfa25e48b48deb0f2a1cfc04b90f71bea06f404482e50b161dbc2d6860321921faa0dac1b50df51cfe6f587950e7d28368b48d6093fb0ef416549f78ada01d23f3c8cf16691dbe6f587951bde29ac172858b0b5a1f9c3b7497392e645a24f8c31d202d27ae8228c2e8e7f40cc6f78a6b218e101413f810f039640bc39f46838f121e5474e8027008a1e4c383806b04fa42cc2448df502161a0c334906493c31c5c3cb8a74938b120c43347df80961f7a4e0c8cf1ac9209e8b98d3c8a13209c28441b5804e1a0c0da49bba22618e24d6c47708f62d223d9c07517ce04b43d98bd11d0e1e946f58f931f422dda4c8c2e30b8925ee2f086e2878f0f1c30f47b3825a091403a818f17ce2fc45e8856d0be22f043d9911f15c925862f88d4692b337e45b147b3937a1ea438087a50f2a1e9c3c58477004e1ecc87d8459096e25622f2c68d0bc915260d6868d0a91254e6fc8bc0926b258462947b5806611dc49a46ed804a011423d848912f6240c4de81270f4e1e943d489910f161e5438086ed21f637d403585970f691ece022847b0912009c4de890312f61e9c3d281270f161e5487d845908c218c43d947ed89ae33d21c2c64d0c9e117a0dad0fb08b2242c75386fc825b0e145f3812d00de2f446fc8b770096277c4f180750ada122423b8c911d0e26b4019900b1f4a404c5c387a70f4a16540d681b5172e3ab43c5879508ae11847078df71796) (ReplayFast.packedGroup 6 0x12241258477010a147c291856b0abe43e43c487930f2a04f43838df521ee46748bd810b04fa4192061c0c3026e140c0618d93026e0a6c23d84891cb21c2c3d384a10aba1c243ca8df5098e030c22e906322d215ac03a835308f612243ca8df5098e17c46068e831a890d4e6118d991b421cfc6cf429b870a030e1a980c3026e1174026845f0536350460881990326061c62c80751f1e325a14dc137001e091414d85f105ae35dc7c98c1a88bf11dc09b8489033e0f1c1f88d410642148c8ce8f1721f10d4e061845d026e079c7a9807522b6003c22f819f03122bbc57e8f8f1609030e09b908103ce003c12283530186117e5798f930dd50d4e0f3824b167a17c412581e7001e2bdc7c98b6c81870d4c0614179808a11dc09b859311aa1e4c38987071d4205e474a43f1808a04dc23b89030c9a1cba1e3d0850a4639ba1c2c1e71695030e14d80c286a704dc840870d0e0211dc0078245008a3a5419080c28497122423b813721021c243ca83850e161e9c386878d0e023f6c8c08085008a233433741eb9efe39fa0f3c00f08be11d423b835305c20ac412581e7003e04dc227845d08c6364c543814d225238643bb80750032014c0288ed9121e0fc42fe8aa1072a16846538d9903d605d47f183c688bf0d4c252845e8a07364c0cf8d6888bf003c1a982e10562092c00f8037150e08f4790911f05ea0bcc75d8aa11df60e54063911a86a7092c0f385cb003e003c1a9847508ee2a1c0a68037047a3c8476d82df12aa2a842098d211a710d4e1a9813708be17c40f3435383ce258409b845d0aa642042f8870b1aba30543d38e8722d2013c03a83531ac1129648881368497092c43781368497092c007813708c61294014850301151296633855308c5092e0f3824b12c10d4e0549054849704dc23b85f118b612a46ae41e786a6092c6cf81e7026d121e0ca818d18f9118e6fc89af08ee308a044c19501110f0e0cf819b031235e45c78c5c86a70f0c1a9801f001e367c6c98a8708c604dc0078503149d118e1998c6687870d4c09b85530786117e2c58d5c878704dc2c485530ab60b5c18c8def1bd61e944de85231ae90d4e00f845d06a601d41e18d9f026e003c23b8c371b9e2b3c254895519090f0e00f800f07862a1c0a88c22878704dc00784771d0a27cc61784a906662fe21a9c13706a6373c4dc8d9e86a7003c1a98f9318450f060fe910f085606b44c8832686a704dc00789b91f2630ba1a5c18f223d0bbe0648e9e826f04dc0fe845d0f65092e770800e826f04dc0078ee1049504de09b82ef17ce2f04125847b001e3c841718def1bd61e942f9916917e6233c5f6413797820bbc5f38137003e092c00785f313ca2b945e88bf3119e2fb48338f7906662e1a09bc45d026d0bbe1778b76866700dc17ec2df12b50bbe0078f9304950b16259850484df15ec848424b97e2092c22e8075001e0b1423d85f117820b844ef8b7717ce035c0c789e317a2009c3a9901722d217b4341823d052a3de41378039170d0b16572873902a6003c17080af0562398413fc18f1db1092e5f8800f1e121ce2124cae71bf22de20e5d035058a273a0dcc2ef0e82072a0dac19f0e6105862bf9052825b15fc84d40c592b230c2044c1931aed008e16e8ef30b1e381a007c45d0112008c09680c500de003c5f389df08f60a4c0fe848905fa2ddc0b08bf1102a12842b588cf17e5058614982fd17ce2f445bb847b091207f44f189df129219a43c4877b004a011406b806b054217b425083130f6a43ec7bc85950b2e092c12684b50a42148c5c38e11213e06d45cb410d8d321a1c5c0400f818a01bc012804508f61174011812d03fa02245f68bd1001e2ddc5f391690f521c040358295015a279414982f705ba3bac3d78333003210ec88c410582c2458206bc47b131d003e0438025008a11ec244844f20ce11640078deb0f2a0d140868def206643dc6fa89bd038e0714326827f0a7a1e9c3d484870e0217740358e5305421c82007c47b004a419c22c90fb0c62021c022844f0dfa1e948bd806b137a45a4150824713c2003c08280d7094a1ec2086cdeb0f2a252c81940c580de1174011812d0112031423b8ae5135e04345f68be703722fc4467877517e506e65728e2d015e27941498c4103b607844078c34821b022423b89af00661174011845f025903160118bd0818711dc24487090e1a1e54380878d21ee46748bd90f911aa09f41d185850c621662011c06f0112030c23b8109005a0214244844f004626e406281b9008a2b343cd88e10dda182c230870b0f16159c87c88d51eb2165c124810d0df906e604480c308ee008c488833b0112030c23b8109018a26e4488870b0f4e26f48af857116be2d8c3778b648047030c23b848908ba01d40dc80450f36118432780231026030c23b8089021235d414982fd1af201342af872e80471e6c23b8489008a1184327802d010a113c384870d0e160d14380878d0f4e46748bd90f911aa0a84123810b0cde128c2cb80230f6106e604480c308ee24440dc833b90262d0a0dcc47712220a4c084809306761c2c3d391690371030e03780c301110cee57b82fd16cd06e601589eb185e0bf46e581b905d70b646ba41b9808a11ec0428489011a39b47cd87090aca0a543ca8dd11bea0cec29a813d1b9d030e6c98d6905b200ac061905f0e12))))) (q (q (q (ReplayFast.packedGroup 6 0x17cc38782e31b6e3abc75f8db10376159c106451788562982227d1330be61c246db8deb204606b40dd8eab1b61081e2c9820684ab12e42278fd4817f00ac520825509663b72040c0bf00aa120423684d309b2201481280811ae6145c6c58aab0a062f7c28f8d2d1a6a343469782d71439147e81282d90979145e02a848108da134c26c8805204a0a4c28184ca897b36f46e48a1d1b85115665f84bd030e35f220bcc991ac20bee0c490e72105075617181ad2045020622a80bf03aa0bec28b8081185e105c00f8055204a1204402846d09b2134c2818c1d1866287461c4517817e11540ea8c2305f7007c02a82fb01024094240880508da136426985030a2e144485887091aea32d46e583df102d145e812806f092a42c43848517197e062425e4517892a17cc6a08a1d1ac112f665f88171ba90bee00f805501021204402846d09b2134c2818d470be63682040c01f00aa02bc81c815309023c74040846d03520ad426c880f05f610d42f4841d0459075622a80bf03aa12f220bc495180e0b5c60241d5803e01548128481100a206423684d909a6140c0ea8417130e357220bc02d00de21bc24a808b0e1e1c2c70187a7082e395c25c875f1af23a346ea4417990e17cc62d41d580aa120423684d908d6054c00f80af225229b415a880f05f607542f4841702e9144624a8d0f05ae345a25ec455003e02fc02a90250902201440c846d09b2134c2818d3109961c946c9808d0e1e380c49a819b1ad2366470e8da088ab12f400f80bf00aa1204402846d09b2134c22a850388d6017c2bf8e8b1242234a25ec0bf207202bc00f80550979132e16e905d1c3e3cca25ed10b09020054894846d056a136417d8f96894b0be416e833888f7125468582d71a2902fe0878da7021e008c5ec8d8300de043c6138dad1aa2043c2f98db722661c2c3d384bd0e1e380c38687230e1215fc54e801f11fa067c05f8c6f094a32ac40b847a894b290c8c58db10966129205fc19f005a12e41aa875f01c636c405f8a43195512f62bf8a9d003e12a48b48c6f08f736c423d8ebf0d360a3c74586e70cca42a224ac2d9092912962af850f0a56067c6b7449585aa3502244c10f17b1052e064814b006e08bc30481d1130911ee0ed87ec819f3bec067801c88bf12e41aa865b01c504ee01a813a889f3c0c29843f189722fda1e1c56914a90ece67c8fe71b850e8e3ef881700063dca1c5c23d05be17e42e4438583162e4a1a9c1bb114d0b9e4a389c485cb23a487442a3a26a42c4672429d886215bc106429b8ac22f8a13ec1ad013a1aa42a3427586e6417c6464271902635ca125c2e30bce163c7db415d83861cda08ac1091b15043e087845d0045043e087800f1ab1043e125804b092a021c2e5800f089e04546de8d8b005a09c403782d522663e2c7e787110e121c345ad82e305ce0b943a787811bd61e54391878d206606b408784751ae6067c14d8c75029a09f413a8cb1121a370c2bd8ebf0b4a37246ef9117059e057475b429b833e2d6c16a802d155a2aa41aa84b90766038c0918107001609d412781fd053a3f1a13ecd7300de0b540a68f2f04eb067c0498313016e33e48e08fbb059e370c1de8ebf222e3722087c02d0096003c25488d521f2431c5358c751ca612cc25a810f0fd61efc2658fbb121a33e48c58cb084e3003c0168f2105c609c47e7424b84ea11d408a800f08ba251c6de8c2b1b16013c0168f9300de0a8c899827d0e121c343878cf91bce1c8c7578e03049637241a98c75006a0c2c14d424b84fa33e40ca84310ade092a1a9c4b90e2a29f46588ef51b8509d608a800f1856362c13a800f022a36f46c584a918ea30ac22e804f006a3b341858ed30bce10742c78811059e032440042a385a20c2c28b82c885373b942f38ebf014e41ac408427d86ea3a8c4fd8cb1035a1fc463a427596b63e2c7c9806e84e30b5c6b9424b931a083211fce1f1db5078e33986d50d1505e636a9068827b04f45ad4059847e00e402c919504e203c407480ed104d04f67c68d58826f3e345e04115801e2f7a06cc1e3066d035e1c58e211c8d030e63a901f19f101a6587818910b9003e061827d00d2364c23d8093026e042409b804d0aa605dc23d804b001e05e408a80d901aa00e409e8a5b1abe28f44f780d705a21e2c8ce8ec3052a291a09ec1370be2162416b8d7681b3045409b855310be04dc2a9802108f617c42ad858918fa03643ed4115826e01340bc855302ee11ec025800f027a296c12580d5007228f4168859d1f5e0a5437e87890229092e09e885f0aa504f623d858906421672034c137018609f4034819b033e04f422e847b0912418c03a804b078629a4533855f22d243b43d284bd0f5101a623d81371cb201a413a9000827b11ec24481370042012c042844f0aa60f1c09e8deb068a37bc1f88319049509f6061809303ce04dc13e8b49135a042409b802d03ce003c59d8f2105c63f3c16b8b4084fb030c1c281370aa604f46f58def05c63c84007413d88ee04dc3c487a521f2148c4de40c386a6364c09b845f06a6030c1898069033e306414d80c280d304dc010804508f60214007824509123964384870d0e161e5438087a71bea43dc74a806922d209f41d1810b05461d443f18e170996181c288813d0b59117e1c28353818611dc09b810905373c24007424b826e) (q (ReplayFast.packedGroup 6 0x9341fa429da1562fb2055c0ab17da2fcc2bd84d50ad61d8471840ab8afe3d345f6408184962f44245855f219a1e945bb844d004a021c01f80ab068a278c040424b80462b92123c48f1bd61e7c2a540e581ca043c6d640e589120394011810f12a2092c2ad847d053a0a942b5810f048d0a960878023091203944a8824b0ab611f414e8d511b620aec241829f05ce25b42bd80ba853b00ac245855f08f639b2123c30b048d092e0878b52840f3f6c70187a702f70b7410340e58046043c0728313016a2f646d6810f00462d4c0bd8c2722661c246f5848f0be6376417182479b623afc6db417b984e44cc2af85f3053e1c246f58313203a01d415d8db70afe21aa072c10f1b5a008c0878bd901ca35440878b531956309c4e887091bd6123c1258dd881cb043c2ad824702f6303c6a68d4f01ca476c25480751c223152123c04d02b6043c0bd8b37181e3534529808082f73e44084416d807e1c72055c1c30abe38c2040c47d089a009401f80870abe45a471887a70f5225340e281c70f161c0487d8459202e12d41508299048e1bda011c29d02f602ac0118df9054a0e842278081079a34b464790950e121c3c6f38e03204a05b469743cd815636f4055817b14f20e8414e8023015605ec22783cd22661c3c70187091bce02046fc8cb102db156405e918e81030e8414e80ab02f60a9422781fd02da42043848de70a6a32b463886a7010114d6840870f1c061c3439187091bce00b46588c7509721c52227c3a1054a0a740bd80ab004637e422785350192152469690950e1e380c2ac8d191a5d15260648df922661c3c7018dbd0a92156601a88bd09661204300814d01fe017c1d582b88a6b0e8414e844f054a05ec0558023009e14d46968c4d0d0a425423a870f08da380c26a8a7d1a5d14d66de85350a9334646e14535a2661c3c7018a7d18e9113e0558023079b37e46ac43a181562f7a152c0ab1b150a7601180ab1d0a33e20bdc44f015701bc011804f1bf20a9414e83a10ab205ec812848108da131c05591330e121c3c385879f1c061e9c2a485351b96013c240846d09b2017c2d9902503fa285c00f8df90ada286c2f9917d0cf637546408ee50c020e540fa83b907620f322a4cdf9204a013c240846d098e02ac89987090f3e152465d40ab99323584868848b015505ee1d0855900460a740279025090211b4263817b22661c243cf8d99009e152624585670a9105ee14e8023009e0a941d08559090211b4263802b1bf21624245856702f6022c384879f0a8632622c4d0251a89156614e90250742008c14e82a50ab244cc384879f0b1233fc2cc8cfa8b3b18d405045998916013c240846d098e157c2a44589809e120423684d909a6201416a801f01523a8c78e8503035a17cc6ea8cbf1c9e321a2c2c47522d115660118df91d0a33621e6c97b0b890e8614e90250742008c14e82a5009e37e45f68bc1172e122c2b381b3090211b426385430fa61d2461d8bca8743008c7428baa853b043c6d68489021e008c1d083cd0b3244cc3878eaf1bf201d40ca830b021e171475f81ad053a36da1e6c3a10b3a01d21d0ce8500450a960118d190b1200cc2ac8023009e16942c282a51b962f9c245856722660f34384847507410a962b682a522661c243878eaf0b4e3b4c0d6910f1af1169e3cf856d009e122c4a742a58ada013c5f6848b090211b42638ed3035a0a922c2c04f1bf22f046ae8d610ada417c24585848b4b15642cec023021e167424491330e1e3abc76981ad0b4a36ac6b685670a2d16962b6910f1add167608785999bf235422c4c0231a321564011804f1bf22f446cc8d931a8e44cc24585670b0b143c1b5c36b0e11156e0878d828ab3008c68c837500ea013c6fc8bab19f6336467f91330916157c384848107431e7c23684c70a9102068128dba80470e846de855b01020e84011806f18562f7c019905f0e12156453c455b874234741d080231b0e02045e78c210056417c2ad90251b11156e384855989024592040c3a1010233e22a5c6b5204514d6245856722be150c23a9028884700147ef43a1804640941d0413b82760e521d0c4230742008c0408c030a6a30bc02a856d212a1c24387879f1c0630cc240848b0a1e29f42368bf9098e1a7c3008541016e0cac354453587422dda291c0551c7d108e1d08c22879b244473782d51ab90e8601190250a6a148c2e583cd17ce01340378dcb1aea2aec16c88130376159c7dd81930e1e3abc1e1820b041a3b242fb8423074245043fb43cd8a6a148c00f802300aa02042a59095032a476c384847522ca11b402f846b00de35e426c83cd016e1a7c49e81ab219632021e6c2f909963ccc16e869d0799154e01a871a8a9715b424780550b96120423684c71796277c4f18bed032e06ec8b2911d0bb61d0c0248047078608348878423074226a229ed05f20821c2423a91648a6b008c8128d930a46008c02a8535090211b42638bb1032a3d0c68f45358a46123c0118bd1032a00ac04590410e1211d48b28d988a47008c812852300dd14c63b790808a470204011852319f6123c6708bab00aa204c240870908da1e7c2638cff0abe143c69d8541188e1a3434f8f33016d148e0408cea8a4306ec503451f840622da011c023089f043c6d34023804602040878c271aa201bc03a8bd91ade44cc2158193089e) (ReplayFast.packedGroup 6 0x40e42bf869d0882084482d88d30da6142a055c3010bd21a3402d80a7035a3c1c2d785b11d3240e46de8cf920c21c243cf80ab08ea111c70484c71b86143c2b18544815733e4830870f1c063abc384879f032a2ab434681ad0526013408780c31fb646042cb8595096612d406d8dc30d4202ac80140db8a1e158c74085450416042c26687b90f9619f46b940d98376064c1e1408180de008c06c8b61026e020406c80e501b6364c01f847d029e3e746ae40db81b2364c06c8c2f01ca020406c8137029e0134011805b08fa122c015902b1aba2aec89982d522da3e747de87111cda4214091800700821d8c3a785670966093c67d83510736036c8368c7b0e521cac07e90db0eca3db41ac82e308420c9a0a7c47d091639ac02d8e9919f6159c1758e6e826f020406c8137029e11f46c9414f807e3e746c980931cd6357209bc0e50102036409b8dcb185e03940118690826f364c735805b06023a6441185e919f6372c0d681e90d362e7c6e88e590ae21c3c757820d085e35d206cc0d9029e02040728023026e02d457b8b4b005601340ea855f0a1e06e469d850f0abe272459e82bb16462c0c89985f302921c245b7857f048e21ac41b81c5038e0a5a0eacb67167a44cc2f984d50e122dbc6f58ebf03aa464209bc0d9029e02040728023026e2d2c0158af703fe157c2878d3b16060cec0a485330e12091c0d681c3161e06842658133888204ca0ffcb230373123c29e4137804603940a780d9010200ac09b81b90ad615745b38f4d16dd06e60158b4b021211d45b3857b09aa424458781890a2a0dcc69d870f1606380c0a482c50a5504de0118af71696042423a848f1646245c82f8019007a1c246f58abe81b303642af848b0102053c0728023026e06e405a82bb03fe351c14f85f310d615fc6d041ff805611f48668e6d0f520b5455c8c14837339ac61181fd062606e423a81ff102635a20ffc50f0abe122c3848deb0f3e094417185e90d1a1504263892308d906e6287855f091600ac2e5894522d243b43d287a91bd6091c3808251038a071c80b82a105321d5a09bc0d90abe122c040814f005603940dc81ff08fa33ac23e813683ff00ac736906305aa33620dcc02b1cd633ac09bc48b20be4104384847522ca308a06cc081029e039406c81b90ad615b40ff8137184600fc6a3849f1f3904de23e84a9026e00fc7ce804d14ca125451e4137905230cc5fc8c39053e1354708919117f606b409b41ff99b2300c14f82d5007e127c7cd41b9829e008c06c80b50102081c15d85cb03fe07f423e820908fa123c36281b8841320a4619829f0af621aa103c14f0046036405a80810576081c0ffcd991a8e17cc14f81ff1b41081e026847d0952081c66c8c03146a0b5451e420788fa476c4148c330be60a7c61c81ff8af221aa06cc14f0102039406c855d0ad639ac6cc8f4d1b410366072814f010203640ff82f908fa11d46cc89231c1107fe0fe83130b96042461181b98056123c01f90df21861e9c3d287a90e1637ac3808373012a025c80b8107080a0a640dc40d985f20394040814f004602cc0ff847500be0b7406c84a483ff00ac17c81090046179c2d881ff1cda0b4410441ff891e308a0bdc6c31155053e04080e5029e05ec011802b03fe143c2af848b00b62cf41b5913283ff143c2af848b00b63a640ff8b230df61f320bdc0e50102053c0bd80230616157c245802b20ea208c05d81ad03a6081c23a8447098e18143e6870b2266247a103c55f091600ac73684a105aa1e9c4eb8c9882f7143c2af848b00b63a640ff87cd0f9e1c2c3d59061219a33aa0a7c08100560394011814f02f61a445b3417b80b60c0474c85e910462d9c59185510ada417c0ca84470e1e1c2c5a58475040d053e07280810046053c0bd86910616008c83a8823017606b40e989071976127c09b417b81ca02040a780230d220394040814f061605ea108c4d309b2140a0bdc02320ea208c05d821b0422074c15d890719760624473414f80b63a640a7856d0ad633fc3778d04829f0c042f48823035a016c74c802b0b96053c37781e90aa22e7c13a84470e1e1c2c23a8eaf1c061e9c25084851eba05ec6758f3f1b4105ee0bd8fda829f0c4c0158ac719fe2b0c82f81950e1e1c2c7578e030f4e08346cc847d1fb6460412986cb0bee1fd43168fdb096a16543e5867d1af104de0c485151d3502065f3824b010211f45e84081829e143c2af848b04960394040802322d21e943cf81ff1b6645a43d487010f4e157c0128bc1026e0aec594806d000e2f44091878b0e963de422b8b8709660c2c02d907510463db48818963043203f44b48351062e093a0ffc05b06023a5c13e8822829f020407281ff029e09342b68baa83ff11d486a414f81ca020400f824b004a053c0ff824d8fba2fb20ffc02503fe0a7c5e041ff804602ec40381ad1de2285c02d8bed05762eac5e891df0a9a400c26a886b172e2e7c1cb88690a021454846870302161edc436414f942e016c00f83011e0e3a642f488230b6216bc5f68bab0d4206b4801855103d215b42238b97173e2f4423a8515141242345c384b301573f8c0a789b50cc6187a040c0e504962f440408b7701560a7401f847d004a2fcc5d5856b1caa1c9c8aa904b21be2e5c5c387a70f5206b40ff82030efa1e2c3808ab90c86116403583bd1796))) (q (ReplayFast.packedGroup 6 0xb7c3e3826c80ef044c0fb80e70782008c01b82e500ee01542368153071206ac27388471cf2213c4268849093e0d0a172c0230742044e0fb8137022638341db8755070e0be2089c02301ce044c20c83988227008c0fb8113072e270c2e3826c8227008c07381f702261a2480284168227172c0118245026e039c1e086af03ee0b9481c82930afe1ba4089840509e63182172c3890356213c76b82e50ae62cf466c8d5d1ab2316c2fb87270fee1e0c2cd41f78782039c011839903ee00dc02a83cd00f107de1cc83c101ce04dc01181f707ca113c22281a90afe1092227c6d7087e0a3c15f444583ee0f042bf8236858b431416243e583ee0e64073802307ca15fc20c80e703520f040118425868e08d21f2c1f707320f04073802307ca08dc20cce41082f0b7c13643e58afe07de35783c101ce04dc0118245071206ac149882f07ca1d5417c83b907560ec44298841108a07dc1f0840c87cb20ec1f28321081b0b7c41e43e5967a33640938c5a86ef0f941bb44058dca1ba434e8ece87cb21bc5c3819d17cd0f7e0168f5c87ab042c6b943c187820e640738023071600dc1e6c2b30c820cfa1e1c40b1db50f061c583b380460e8601b8f9e8737008c01b833e8733008c1cbc2df0b910c761cb831f063a238a1cbc8dd064a23fa1c5c023026e3e4c05a4385870a26ac367899e870b1b2c36486c313390dee36886bf134d0de66438da117e627b46e8436b868a0d7e6d0847d16dd0d6e45a86bd12622252180c47309d211ba105c20b06021b1c1f983e713350d660168a0e86af228435888a4866700e40648f250c710c2e32b891885df00e47cf40e781ce008c81c830b06920cca073c0e700460bbc18580e906760e2a1a6c8950d72226219dc317078a05d2177c023026e0cec81c830b06ba3fac1c5803905dd039602d80e505fd0d1e0b38eda86770e1c19d434597be12f46c5423ba12608ec1e983e511010cfe11e82df04e50cee1bd82bf0699039e81c802306160d2419980e685371da41ef8ca1031235d2132c9570be61f0c5f984551871078e6ae8bc11a8e105c60a40e784ca0c5c593802306160d741af8349207204dc2c8829b016a0cec06580e70c3e08b40f1833e8677099418b816f0716008a0f1c22f045a1b740f1833a853704dc1328755062e008c185835f069240e42c880bb0536032406580e7173e187c41788390d4617a420688450ae6080c66c429b82de0e2a13bc29b1ae50996011830b069240e4199827700460c2c1ae835f069240e409b85910292099405a8345018e032c1ca861f18c2017c1478697088a13a411b434586160d24011835d20723fac01c801d047a008a132d039004609940638395061a16c42f3426580723c9473e826484ef04dc05d827685f323a417c82be84ef008c185835d069240e412285cb068a031c06480ed072a2e7c42482770b62213c3128850868b0d741a48feb00723a7a1a1c4531b150cee88a85e8861f21044218855108a0c3c3368356862f107420c85e88617008c01c82eb21ad0c061388d7c85f3378437a427185f209c45f542f9833e061c65c42eb85be008a162c841109e2114319839906b61d9c3b287d11016376c42885b11cf6214c3678e5c854b2f8c6e08c791faa363a14ec29d17b606745c1429d833e0664638429b8f420e145ed4115822a2f7a14ccbdb05362f7214bc9730e62326c25c8c3c84fb2d0462f8bc9199a327a085c10b168509c60c58b9884cb00e479283951fd613647fa812084a731fc5c4819d17d507560ea898111b226541ea89968497092c7ed8d9d1b2e31ac2458944849b2fcc5b78e6b1b41092e5f78bd517d62ba40138e70848f091c1f4892b125a24cc13288ca848f23e447d88f704ca2312105c93911ea0fa4494420993460d0c46b86c31349081e10385650abe365c7ed8bea840f081c5f28fdb1b21081e2b58c8317de3f546ce41ff983630645fa8fd516e5075620f89931301071e8d48a48829f159c2af8cde826f3b84011410b88fa35a2072c4e308e5030e01f8fa48157067450840818ada3fe2011c06f0102043c0118da6806730ac40b8dc2804702046c5808117be02040118b5b0102008c055813d0576030c05a8033021e36f46ac8c2b05aa44cc01f87110e121c34387874f0f0237ac38087231d5e380c80b904f08ea04dc2998e0909aa005c434810b099e1ef43fc80e50b9617d209bc03f05aa00cc6e183b3218232c46b9819f08be20ec0d08c748187008c05582bb010204f4026810f1b7a356416a8ea10e221c3c3b18eaf026e11d46b987451b86111c87f8d591b7a2aac25e80c3042233e209bcd5905aa3a84386878d0e1e3abc38087110e9e1d8c02d803321f245b459489ed0966048c0038041008631d41278351073603f409b8dc31f2a1f7426a82e3017633e44348327084a0de209bcd731ab20b540618f8119f1030e2b183c0815702040558dbd021230ac23a80c31c1200642e08081021211d461580c321563724704801709aa3a84388870f0f023abc70180e59ae6067c33f80e519621454510852f0aba15bc25984b919f214140a48c7481cb036c1378cf881b719fc461842f035a2e941fb40c3807e00cc6e18fb5121a33e465880c30e2e1c2c13840c39b86143c24c8293012a025c0d682e30bd2030c6e48e1f0ac20d1c69d8c748187179c2d785e900be) (q (ReplayFast.packedGroup 6 0x8fc02f8856845b23f46b341d7895e075a115cbd91b5a360c7ea8c6e843f017c241821f1c3e0d0a10fc38b043e017c4a3810f044e36da10fc05f0906389402f8137021e0e2c10f8e1f0db208ec6b7421f8716008c10f805f128e04dc12285cb04560ed429d86210c221d6c34a91150b6e2274173887f04f61f9444f422b8716008c712805f128e09144518885114a223433586b709f9089e1ab88a2843f043c02f85930423369c5a98dad1b620aac6c14207816a228c45086c31b6d07de29d913d0679075e08c84de838f2f640848d82836f389429d81d4831f0e3c3098edf1db505ee712833e82f301542408c4482d30c8c6b24135826a1b2c36788b0826b2254361889682370d7c6e440f781ee15842b58d5680ef01dc32e40f79ab615946aa407381ce01ca077c8910d8222ba073c6cd0d7e22ca069cfeb20620e5203bc3210632218a039c17b1159017e03b8073026e017c3ec802300aa034c07b405f804601dc01b807301de039c02f40ef80aa45bc279890881cf008c069c0372215017e03980e7004601dc02f83890356034c8df8055006e0914240807d04be211441e884110a60f843f740d380aa008c01b8f1a80e701cc0118077006e017c09b87d9044e1204625811a80e7039c03b805f00e6008c02a85a306ca0e04133825b1492034c02a830b00460d3c06840d381a618640e7407380ee008c01b80ef00e60b7c75d4121806e3aea077c0ef01ce01dc02a830b004600dc02f85a30b221204236807f09b2134c12f8f45216a08447529105227a141c35182230bd2104c1eb8d7d0b86082208dc055061600dc03f846d04b2046475240f7806e110c75c813481df008c09b8f93016d039e03b80550616008c01b8e8905f9031e197836280ef008c02f85a30b2604dc81c807705d6031c3ec821f01de0a4c0d581a91c6e05cc1098225020205d42e18f2107923aec1829105002203dc745853b01ce136c2aa40e781ce06ac10982250fb2087c0bb81b7023611d4269850a8237134c29b81130456081c6dd8d8918e612a414c411384960a9207bc4dd024103be011807705d604dc063803910ca05cc07780e981d20402077c2eb026e008c01c8865018e1f6481c805f038e008c09b80c705d600e443281731d75039e11080ba818f031c02f80e7237e01dc0d481ab071603bc0eb913681df008c02f80e70716031c2d1836506fe0e048df836720720a4c03b81a9035605dc2c9834302ce3acc70f8279054a0d7c12540e781ce017c1c580c7004640e414980770352170c0d582eb0b2607540b38169070e0cec79083c9060a441407784db04dd03be82d84d3046a12c42bf84f709ea387c13c80ef06be0a92077c88507de228a073c02300be40e409b80c7052601dc0d485c300c6180c372869701de034407340ef87fa234a073c02320721b9434b8fad2209031e1c582eb00ee008c09b803910ca031c07b80e901de008c1ae903900be29247f58e47062e0cec2338469034e142411a40c780be170c1758137004600e4432838b00ee017c06381d5070e039c0d08ddf1e423aec20982f907721b8c13c882b031d039e17580c703aa04dc011803910ca01dc81c805f034e032419d83c91d76441417c83b7098203fa063c2eb026e008c01c886500c60d0c089802300722194064833b1e423aec17c83b9076e1ba437180ff0bc213d4270407780be170c01182eb00ee017c2d180c71c6e04dc14981730716039c088c11107da221c1f988708223210441e83ef10a9039e6a0837701cd04060098ca281cf20f4190883a818f017c2e1807700be031c8df802304c2168c1b28367026e0e2c175834301ce0dac1c48237045a37b4129854f04f1039e6a080630ae61ba42bf8388818f04dc1c5807705d6017c2e1811b1a820ddc31d883c80ef0bac81c805f026e008c01c886500ee0d7407387d91fd6292479080c72151039e011805f00ee0984175813700722194073838b022241c4080817903ee0f9c1ed888883ef21cc1e8887482f3210c41e83cf1089044602f802300ee096c130835d05d604dc01c886501ce0e2c81c81791bbe3c8414784132152149c7f580c702223d6a0bcc101065e210c42283d310a904066a0829b0ae501de1758137004600e4432807702e609ac00d80192362040479e8f4682e71d541d882f880ef017c2e182eb026e0e2c03b806302370f8c1c3884507c2210203bc13705d60e2c011805f0072219407382450d5e01dc089cddf1e423aec2f186e3082623a41dc8de081cf00e481c8e0f019205cc79289bb1f2608f47d5811b220a3f8c1ff407785360c3a02fc05f00aa008c1e080e700ee044c3208396822700dc15983ad00f101de1cd805f822604dc01180e705261d5417c83ab073201dc02f875b07820b140d581a9068e0bc416f8f2120f605e40fb8279869a1b3c36088b283ef04dc08987550732008c073829305f20f0416281ab00ee06a41a382f107563b6c1e4863f03fa0edc3ad82451aca15ec0fb888f10b220cc204888283ef0c8c0fb417982f2178413c42c5822604dc01180e705261d5417c83ab076e0e6403b875b078209141a186750c7e0ddc162429d853a35ca1c3c8750f0a21f202fce7b18c213bc02f43799afa094c1b5c84510aa0fa441e43439db6008a031cd7300c63502172c2531af907de6be836b06f1044e1cc80770046) (ReplayFast.packedGroup 6 0x104c690831106fe3b6c33a80cb1c72031a065cedb0cea0b7c71c864104d9031e01c821e80ef0b840088077047a3b6c33a8e2b1c7209b4139911f052a00e408d82e5049a2f8c616900116b901de170802300221a9476d8f210cea01dc0678e2b1c7209b203bcedb0cea3c84715868b1c7218dc785832b04f101ce2da830b122a11ca031c5ed17e2367c7358b6c8023018c0088695004626dc79040118046018c85f801105c217242d1853b00ee01cc6e4800f1b6d01ce06382b1225211d403940c7928e120c1134077815e01da041c5f30bda358a031c2df0022020c01180631e4202c64728d2080c7008c2e485a300c63dac7d940638022020c0b4803700c6008c2e485a3041235f46b280b104b63b6c790841306220e441c9837f00a6222c3b98553002603a4076827103f6091c6e48dd504ca3742058c083024205a2041d10700ef251c039c1c7001e0452031c5c90b46164c0118e25227a392c1be807300c607da039c0230b92168c725837d06fe05ca031c6ab0202441c4a384831d7600e404180630446086c36f821080c7043c4cc401185be004401b802300c6172488580af0d2a1fa4843401185be008c03180ef00e611ac18584750022006403b878f0706184c01190bf04d63ec40588edb20ee3cbc782821d0966039c4f48ac1156a2b240da8d7c80ef0e0c1c7882080e717242d08063004601cc3ad8435023101ce011806301de42fc0658695016a26dc03b8d651a8201cc063840b0221032e031843b086a3fac2e485a30b42008c85f80f704d238dc0588a4901da032c074861f104e19e441a8e9281ef018c21d84351fd617242d08593004603bc85f8101065a0cdc83e8825060211bc26c8475051200e4073808281df389429d86110b46172417080ef0d2a1d6c2da8ff703ad018e03186510ca60824569406385be018a077c0f70cce12043088ddd0b65020e172811280c7008c2e485a100c603dc6ee908680c7020c011865f0b92020c05a80630b4616840118147026a06dc33b80ee828f172404180b500c6164c0118d65023601dc472822106220dac1bc8391066609c2077ce4b01de0dfc31540838b92168c2d085930046441c0a38259055e3774333863d02320e340bc82091c363dac20e833903aa35cc6bc808307aa0e141118301045205c400b8f4703fe060414b827c82f335f40ea84131f2d051e19a82f5004617242d0833520fa106c88385a30b26081c1048d7d023608840bc803905e63aec0a389bb06ba209c10584e3104908860bb8113007203a411e8ebb23520072103ce4b075e3aec00881d788e613bc23740738442089403941698b92008c2c685a3128e120c05a822b114605a4446853b217e081c2e9800f1b8d05a6365816882f30934152417386223c8207bc03702f103be05a80771aca082407b8e4b01de0dfc27585012029046612c82af1bba0aa413181191049055e479851f1189039e07386f3115d054650b9196826f292c4aa40898112284a009c01303ad043e364837a80bb01747ad40cf86521d32047c5a11ffd01f6018871480e3193c6fb405f82ae067c11f40599b461d746c04023811e033c087805f02f601c403e86d7026e008c772903910ae178c2c78059006e0544314405980be033c087817b00e201f436b828f0bc616dc011885720723b9409b894702e601646c18dad17b212a4637408f8046043c02f80cf02f601c409b807d0db61b7411d808f04a60eca047c947090602d4450889b0c92369c54b8d831aa2309c6d68d6f16a62f6424e84a90ada234416b83c7011d01f6011810f00be05ec038807d0496094e01b823d05be3c842fc8309019a40e4752424b80463e4c087805f026e251c05a8483111a369c54b8a9b1b0635446138bd91b5a2d4c2548323147901f6011823b074201f211fc18b172101f6087805f004604dc7c9807c8477043c02f817b0b8601c2065c0cb0982292407f414f9af2053c6b9422b928e120c05a8876843f3b6c3d6833e80fb251c241807c819f017c0878137019d084649486c1127505ee00f8a8c82af2f1c64e81891ad9050e0ef8f2c80e3008c1cb802300e240e402f88570d4244142c9810f1fc608aa06bc07519e1033e6db817b1aa101c601182df00e101f605a888d10ce0c946a8407180e2017c01185c910ae40e406b8697220a04dc1088037019e01f40a1844307523aea0a1c8570d2e441406785a3087e048477d8e370196292203ec02300e2172481c805f01ae215c34b91050422033c2c9810f028601f41fe81570dd213a47d3822a82af033c10f84ef020212c20a1c02300e2172481c805f01ae215c34b91050422033c090821f1ee9033e01b82b304b2033c752407d8046084401b813700e240e42e4805f10ae1a5c88280d700fa02dc027807f04761ba427c84ed02ae050a11dc0b7004644141dd84ff09e6050e258814301a20c340fa829080fb00dc03e86271df5084602f85c90b26043c108421f86ce0ebc0658efb149105ee2f98da680e3008c16f807081e72ee42c58d4c80e308ec10f8137004601c411f8023006e03cc1e1833e81e7043c02f8023006e36dc0bd835a80e3008c11f821f004600dc11d80f30496017c03886110b6e17ac184860f0c1a00dc752823d019a073a038c07100460acc01b823d067e00741b280c912b905ee0bd802284973e7c011423b8046)))) (q (q (ReplayFast.packedGroup 6 0x8c68141cb804630da0e3c05b09b213542ce41b78a1e37c209ac91d1f95018e5e88b4b036e018c0e381cb03b2077440987091bd617b4246800f19d6308c6c1824d026a38d40eb8d9883bb12340078d6719ba30640ca85ed026a45246be81d71af10766246800f1a3630246898cc5033e17b409a91491a4a347c0ebc1ad2399072e0378d6910261c246f585ed0395075616e82ca8397172c0078c231b06093412884410afe0b741718f97066a006412082431c260af41dc90211edd071e03181c7091a003c67590631b0611d42e591231dd5071e00787f31b0506de5e88b4b1e1235a40cf8e590e1237ac6118251047a3e620d9c04f03d2072c2a9418183d227fc16189ce81a308f476d8037079203340688ea51f3d052e01b8ea500f1051628a81891a22420a03bc48d182d00ee245803a8067008c03b80328107003c6da40338106003c0a280cb0065051601990250106003c01180c6819740946a84003831225fc00184228153409408c40839ab22f7c04180a90065020e6b982d7006640940118fc501963ddc04140cb819640947e28c2b1202369a08bc44b003902a613b8e110539020e6c681451afd00ee2478abc806700cc6b2802309a100ce01d8083178200cc0118f86810700ec0418d47006602a40da8d60815312044fd81b2810700ec0198481004602a401d80230a5a008c04185f11ba6373c8788c84810720642f8802d142a022c38480831ba500ce6ac803317bd02a64fd80a88067362c0118d7300660a7408b80a9890201540549075100e0bfc22381d30ffa0c0c30a8331035237b208bc0231b8e36f4026845d00c20b5c01680910e1e380c3848deb089a02146e18aad18ea30ac28c850f201212a44bb84b91bfe29dc2de847f0a5e001429c879d0d02114437c40339ae60b5c016848113f6206413b808d0e1200cc658403b8076045c0f38d50822f008c0f380c78be236d201dcdc90afe054c01d80c71ae606040d481171a862f3c6c48ca5036e319416b80a91dfa393a08bc1a91ae6008c08b822f035a071c0a58d58838f2adc5ed8b9303062e0a0a5cd7305ae466a063c03b018e362a0a2cd4310363082063c02306ea0a740638d72822f0a746b980a9018f2f7c6ac82d71b4e42043848deb022e0d640a2881b018d05161f88c28822f231c40d8c2a807715fc0a98145022e00ec6e1411793b2286453f8aa314ae42844048189096611d46b982d706b100ee0e38145004600ec0a5804f022e084c0504117806a013c7448ee70afe054c11a81dd03b23dbc752866505720a0c051403b806a15fc0a9803b045e08dc6f684391df63cdc08b8e8b03f60a0c3cc4117806a0e4408b82570571071e0a280a90046052e6b98277029606de6a18bcf1afe329461082d70745052e13b8c2b17be42043848deb102e3254654881b1965051655781450192068401a857f02a606dc0a58ded1f7106de0a2857f02a618248c580c9006a37a40118f2f043207447b783af09f63bec1ca828100fd06d66ae850f0abe34ec62d41b39032078a0c2c65508e105e609185670a4105ce57681b315d505c60078d8282db1ba420886e0828f15fc0a34169893204d20a3c1a1045d04d6010816c82430dfc1884119801e2f6208ac44722fe208a089cd2d06aa31c2088c50f032a158c87741038246040a087c6ad0dc9004e00d801282033d140c284c481df367423e8b6a819f3c8403740118022033c6e140d9832a42547028254819f004407740c5804601da008c101018a004435780230b0235cc06c80cf0892043c6df85ef1aa9043e21785690d5e143c33f899f0d4a2684347810f17c1033e06c8101018a35cc0088dbd0222125c34785690046143c0cb8e1d0f861f243cf87130a8e06b40dd8113019e474432240cf9bf2065c70e87c90e26033c8308f091659044e0cb908116e904462b480231b7e2f8428781970cfe0f7a06cc101018a35cc01181111b0e065c5e78e1d0f921c4c3a48f1501b234747848c208223350c2f78d8c821f00b487a4101802233e4062c5f30022031401185ed0202043c5e185ed012609242b2848b175a43343d38ead17d20c545e6410f8bda2f4a080c5ed175a17b45f48b79179a06ec0cb8101118503162f68011021e008c6cf8077005a024c2458565004637e40448113022242044e380c4822702242b28cfd19c6143c33f8f5c822300b4245904108fa2db2087c0110046043c04490810e1e3abc7018111022630c406c8d7682271abc0de8a7a822333f40de8ce2821f02246768c251ad6365406c81018f8a3872041cc37102e32f2008c0830bde00446ac85ed010503de6fc8d468107032c2f98082802310cc00840838022008c2198d6280c7008c6cf40118046018c04180111b8a17bc6ab401181ee17bc03180830d5e0a4c0088d0d1776350c6aa80cf1ae503de04180ca81df008c1fc408380c6008c04140cb8046371a031c0630d5e0a4c0088d730d5e032a031c0230402018c35782930022008c1fc85ed015e03bc6e78565001e143c69d80f7019e35c42918c6281ef34ac2918c5081df36546918d6b01db204c70281bc81d3126c6f585290aed039e0428deb0eda17446ec40cf85b22872031c6af05260044067802300c5033e6b980cb868a01bc16c8bde80ef020c03b8d58818f36fc25c8c7680ef17bc6e3401180ee008c0088edb1e42) (q (ReplayFast.packedGroup 6 0x2c5c5a08b0515de23b409540ad84122cca053c2dd151221544c58b60813f127c4c4405985ba01a423b8475173e0bdc1a08eeb0f5e377c00c80a7035a07bc0f683cb2102186c3878eaf013e382447880591e22230c59f409f887a19943f34069973e01a40c3810915c22b548098ada80d30b7401182f706823bac3d780190486029c7e4800f00d2408456f406994623f6a001c06300be01dc0568293000601a40118b6d013e008c07980ab85ba11042bf91a506720bcc17a905b01d23c3411a40698006018c149805f00ee02b40f3809e8007018c149805f00ee02b40558ae516c20fec0018d79160a0bec5774003804601a41fd803b01862c445b4800315f1030e04f806907f603bc16e857f021a030c0d440ef804600ec2f680ef15f6000c58940c3888246b406140ab80be2b9402f829300c601dc056809f0216017c0118b6d00be018c1498077015a027c16e857b015606a4079810d888241440b091a50672149411940ab88ea052405580f38bda046a055c57b05ba04340b090b7214a0b6476d806e813f008c079810f013e04245708add15ce2b8c2af850f01562b5c0d0814902c2076a04fc09f01e5043e07991c70269030e0a484410afe0cf411a8339050639cc06182bc81e703cc1fd821c81e7008c0798ae715b205ac08781db8bda2ba2087cfe3029215ec4d88441021a058411a90a503c2076c16e81d5039e414417982431c9a187c26190d881e7471c08440ad80be2b9410f806300be01dc05680f316c2008c02f8221021e2db2110c19f0215043e031807700be043c58190f116cd043e2f6802d00460684064814916ce046c20184410afe04cc7d5867b021d087e031805f00ee02b407981e792fa251a09ac00f021225f456f40ad80be2c3c02f8ae500be04d40318077004602b40f3803b21021c2410f8af71686000c5b3421f96be205c579421d830e04d40848ae115aa25cc57141e780be079c58742098bda2cd20f3c05f00c601dc079894700be04d4031807701e62b94031847500ee02b4011805f21021c246f58e0915ee075e891803d04ba3e5a0e8d0810e1e380c51f8f030a5d062e007810915bd061e0848ad882d72b8456e818315ad04d642e818903162b72079c0ad02122b9203bcb3d00bf017c03b806317823574011847d19b24274831407780be03cc6b2801100be2f0402f8d5d00be03cc6b2856b00c6017c011813500ee43343d3870b0b16420209ac05f0af6077c00785ed1c92354a08cc0231ac503ce02f80f3178103ee01c8f21067e0d7429f40f380be350403180f31aba11f40cf90810e161e9c50640f380be2f046ae805f01e6003c01180fb091a04146a940fb80c6017c6a0819f21021c2c3d3847d1fb6460425a86310e1212a402680850a6603cc049800f004607f422690cd0a3a1db42c3810514a6354c62a85bf0ee21be43e587290e7a03ec7088c9281f7067c84087091bce03ea082c57d03be392207dc0fb000a01040e08f63077e073207dc51521021c343c687010e12379c23e8e9521660a8408240f380be018c07d802300ee003c0fe847d1a8204d408c8d4d1772294c5288d4f01e6438a09acc1116e2304c0cf8530823335040fe847d0232013409a84a9033e420438588d10f4e45a452f4135809a00fc2bf8d41004e0a4c52e8a5b1ab604d464b81b501aa05247978a3d0c1207441998510826b070c0c38fde823311f45de8bbf0abe143c1048e3101562e340d68f2f16fd03ee00781fd08fa03ec6a68bb9181e294c52884a918aa234470889d1192503ee2be847d01f620a45b840fb92fa13546a0802300ee00fc08c885b01f62f0208ccbbd192e061c07dd081219e1c22041c7b90fc101ce0118bf080bf008c039806308fa0a4c08c81d70952017c0b58c85010604d4072c05b23a20d04775841520d60054225912301ca11cc2788fbf01f505ae0f3805f88fa12a4013848d20c6017c10e821f00ea0bdc8e883411dd60b743d7815102ce05ac00a844b01ca1e44623421f80ea09d417b81f719fd087623e848d20c604d403a405f801e11f405687f3239208743d3870b2102027c02f421d801e45a46d841d79b9e003c6d6813500b6003c54a91d106823bac16e87af082a112c891847309b213bc27485ab13f10466039806317ce04645f8800f17b2016c2468135175243343d2879f17da474477581ad0896449c0f1411980e6003c3f98bd881d30dfc1c0857f0cca16aa061c039029208d411e852680e7018c23e810917e2018c23e807302120462039c06308fa04245bb806317ce01cc23e80c300c62f9c039847d0bda2eac12681d7209501ce149807316ee11f4226803f17da143c8b480e90f4901ce5bb897d0bda2fcc0868441004e11f416e821d0f1611642c985c9039e1a2400c8241048601ca10ec03f0dfe1c5c80b91af215d086e2458b6881872ddc5f680c31755018e0318d92842717b46db41858cae0612108c01117e505560aa8eb280c7018c6a3420b832e2e2a104c975218101de2478076813f074c04f4207801e2d52100cdeb16462d9c0dd8201036d05ce1a9817282bb06c43fd4003a1c2070c38487c30006022c4ab800107ba0572100c5d1204507fe12182c883f7008c04141f78abe122c384870b0f3e1e9c2c28114813f0bdc7758019013d079e00787f31b69078e245855f0c0907760118db483b3) (ReplayFast.packedGroup 6 0xb84001804703fa020c02a81851fda007c0018f2105ea04ba041c00f03fa27d44fb80d918dd01de034800900060ac4023800f1b06364c81286011b32319c01481b880d3000c1a58008808f000c004809300d201d402a804709023fb40a6902500ee33fc62390f119f501de6758069800600cc057800905c20ac4828800f006e442c10940478006011c0198baa808f000c02380af1755011e0048003006e0ac417085fb00ea09fc7b24009810e024c05581fd001201dc02380b70046000c03791330e121c3c6f58eaf0106409429180690ace06ec811831f090e0832041c00f0105021e03b80090231020e01180a680ef002405580230626011c041808700ee00442fb87f70f76374c24790950e1237ac892879f001e06ec50581e3096a1332043c0470156020c0118009001e000c6c28d23204a00ac0dc8d9a810700240118dce80ef0024069404780e6002605585f1008e01dc0418009089a02fa004c083010e01dc02385f10156123c6848d45005617f4004871c817f17f46b040838be2011c6ae40778be2032c023c093010e01dc084849f08ea113404180030156003c2478023008e065484a85fd0e121c3c6d88deb1bce380c02a82dd0256095465d8c812246154a023c0870156123c037809300ee042424f802d009a1134041800f1b962aec0238d7480ef020c04380ab00de364c03b8d98810702ac05f8087001e000c247806f204a36b484a87091bce37ac095870f1d5e06540498109093e11d401685ed003e2a746db8cab0af20b7411680d905b231bc01a814d1a7e2304054880f1c32020c01e898304063f7a054c4d703ca33d2043cbd1089a021c0558bed0bfa2f9a043c0a90005011e0dd80870326204c7ef87090e1e011c0248deb0f3e3abc04c8a6105da17442eb842907d50386011856d0ace3732069c003204a07ea065c00f0196000a055c0ab01a624940ec40d381d2024c07080ab000601d402a8023021211d424f902519fe33ec2878d3b188e386489180d281df10dc17a833481d333ac055c0ab01c103960cc800a8157000c01980af001e008c07280ab1b6a373c2919025190a43c46e940ab800600cc05780e5001e024c00f810908ea054c03d9129238202ac06982128157024c05540e58046367c0078093000617b46c18da1204a02aa070cbab0126038410880ab800600cc2bf8441234a04b462080af003e008c16e80ab20a20ce473982ad05ea3bec1ca8f6f227e06a475884fb14e503860118bf10bda000c01982dd015e007c4f2813f17e5037689491c101a7000c15682b500aa12040c2801f1f2e0bd4069400b86aa00b407080dd08a6002c01740c783fa000c02a8093204a12043008d9b1fda05e463440c38fd211ca05fc003204a05c2056c2b1006e447c16d91bf1d75029e0638d52813f11d403d4083883e10dc21e820e80ef00ac37d85fe80c708f479080b111ca04847d840038006018c011852c80b3005c01e8ff302dd000e011805916da17c4001405980b201dc039405f853e2ca4081806c80b3017c007802300b2031a040c2df1db63c847cf833f0f5e104c72640778be2017a02cc05f004601642f8807705ae307c013847d091e0c64190859f1bb101de23e8ea1004e1c246f5870d0e02072c4f8825080b3017c189802708fa008c02c80bb100e06b404085f101123964387870b1d5e1e9c041814f05ae01dc6e94083a19a122c5028d79221e3402040c05f0626016405d8807035a41d402d804d001e11f4011853323be2e7c0d38fdb230218c42f884d508e6212c225907d0c9e128c2c186170992073c1e587b905be210c3e58f8d0ce23a6c65e405980be009c23e802300b217c4034807705ae35ea03bc48b1cda157c6e740698046374a02cc4d5028500ee3cf803a8007017c0018b608077143c8c6900880070164001807700be018c149806900762c5c56e8aef0216476a01dc02300d2003c2268b23010200ec1038af10bfa2d4201dcb2300762b9c57c8b69005a06e201dcb23089a00ec57185fd15a900ee01d804d212a1c2410090950e1e380c384879f005a065c042856d001e113457a89b30a1e100c7b090090a321a0425a85bd0b9e1f2c2a380830a8102060348b230102251c0c5408195ca01a484a81090e1211d46f58af703ae406a034c02300d2003c04f8add168a2cfc7a9848d0101027e17b8eeb00322cc404f848d0435027e17b8eeb00322cc400a823900360d041e282dd0f5e3c2403481970ada003c0408adf16a226fc595802d212a143c16c90410e2234ec877874f15fe114c7fa80be81030bdc7758019166201a40408475224502062b688c909421e9c385908101ca2b5a034c2f715b62c5c03a819f23a207a4056405980be000c03b806300b201a40d38081016607cc41c817316422c340d88af4810301a40118341077a003c0538081163e2c2c0618b62810311d41de809f0f9a003c17b8081015a03a45b4820709160452074c08108ea0bdc24680c3161a045458340c388ea030c317800d15bd030e8e88447082a13640fa40ad95b601d459081f72101029e04f87a7014e2c7c8af8b5e814f02048b491530941027e385873521022b64571816315b501a60348b41163e05f45854069841605fc58b4059800601dc02f806315ca0b740118069173e069c02c80b3123642043848deb1bce027c05380ad05b2))) (q (q (ReplayFast.packedGroup 6 0x12604980151cfe08340cc812906aa0b6424d87091bd64494388874f009a01940149033012a0264103800700920bb43b582a7049d01fe0d682031daa0b3400d81748097063400580d50126068c16e88ef06c244ac0f883a902ad005624d8293001600a406a81dd015a020c00a818b033a00a47f081210096002c06a87091bd637bc04a82e3035a3e5c00d81ab02dd0056056808300ca06d40b8818d0936002c0148055090240940c381bb05ba08e4067871701323f9c17180071f2e075400a8e7f0e221c243a7881702420f14106900d05b20d54807807e819f00a406a870b033902b67aa80ad03d6062a056c065036a002c06a809300aa12040568fec813f19343278465040d01960328103007e027c3848deb004603b204fc06500163a8473f824880cb05f400580f10126042401181271cfe1c243868deb0e460834072821b0936376417180ce80bb158c28781bb036e177c81e400b82fa059c05c82e905c60174049815302061c340848f210e4601bc0eb819b041a027c032800a82cf008c10d805d0936376438b870b02a705f4565820c81db37fc10d40df833620fa02ec05d02f902e6011821a80bb03dc02e803280e7422440d405d812603b402e829500e6027e06a820d04560b64388870d03ae1d3c391803080e70ac4149811900a602e42208073041a004404f81828173014c08c8153052602bc06a80df08ea01ec03b80b90aba06a411b40ed880e44a202ec153052602bc076848100aa44a48e08a6d030a0ad4787805d045903b61068911052611d479d91291e7201ec7878d29188203bc0eb80ed01e5033601a80c905ba3b6c11e8f21078a0334550877282a3032417b82dd06823bac8e887af02a2059c00a8790823b285c1a08eeb23a210540fa8381023a112c4124263886210ac1ce4261885603ec19385d913cd097e14f82d501f717441934081807203ec02b808084bb134c879421d843a083212dc71f029d096684a88ea84af00b40788fe102550956241850c84a706840a480af0ffe22a478c918a84a307c4293424d889a3c9a125c03301e106fe81381be8493192c0974247a12e058a11fc511120108ee063806f103600ac7b842279036089c53b419d841a302c85e4063856204ea02fc03705be018a012c02500bd00c60ce8030845b39d41164235885a08d211cc2411f99036e0cb80da806300c422f4235833a12fa03ec4b900f908ce01a839e845b0b741648fcd1e5508ae1bb8f150419072e084817c837f0d4c0e54199833204240df8fd3001508a621582d3064d089e0d8810a844b154c1638efa827708f416d8aa11e3e0bd4179813a8447200c089cedb078a0342001c003022504f6001813c8443000c1b8421f80060a8a10ec003145d086e0018dc68427000c556421180062862107c003154508360018d728417000c5f0420980062a92103c003151d08060018a2683f7000c52241f7800628aa0f9c003156107be0018ab283db000c63a41e780062ad20f2c003154d078e0018a2c83c3000c2ba41dd8006350a0edc0031aa907660018bda83af000c6de41cf800636ea0e5c00319ed06e60018b58836b000c5a3418b800635fa0c3c0031b1105fe0018d8e82fb000c6c54179800633920b9c00318c905c60018a7e82d7000c5014163800631ca0b0c00318ed053e0018c708297000c58041438006310a09fc003140104d60018c56825f000c66a412b800632c2090c003194904660018c8e822b000c657410f800632b2086c0031611042e0018ca88207000c6ac40f780062d6a079c0031b8503c60018cf881df000c6e440e980062aba070c0031b5103760018da481b3000c63640d380062d32065c0031a4d031e0018da6817f000c5eb40b180062a42055c00316ad029e0018b1c810f000c59c40838006347203bc0031a5d01d60018d0c80e7000c69a40698006331a029c0031a5901460018c4c808f000c5d9403b800634ca00fc003179d003e0018bba801b000c5ef40099856000e0048023000600346cf8c37009e37e40198d03001e36d45f8802d1b9e417c2b687090e1e1e7c70190250902374c2239123091629f42638c850a86154c65e400d8be2007c011800300a200ec0278df9006633640078d51204a12046b09123001a32642a981b48077014400f80090006018460a882908c611d461389eb008e002400190251866157c00f802d089a02142468c0320be1c2401d84c711b5011e004800308c6011c61340518012000c07b8c22808f02bc0a980dc803f17c4001895316ee0026001809300120c4c01980b700a50026023801f0012024c011800300a207f40348055204a12047f68123029a01cc070848721021c3c7578ff11ba501ce023801f0012008c0018d490562031a034c00f003e0772028c01f0012008c001806900aa1204039802300a2000a039d1bd1a0501a6023800f003e000c0048037091e008c6c28d531e0201d401682b105c202bc8288f651b5e36e476c856b13b901460198cda808f01cc00fc051008e07f40048093016e007a029c009003f0b7c0348003001200dc049801f00463c8411e80b111ca09ac18883910726014c078814a80d3000c00480370126008c031405180d2002417080030562003c049801f00ee042423a80830c02386454e801900a60144550839501de084a041c077012601a408484750012) (ReplayFast.packedGroup 6 0xb547c580d901c200bc10680050856098412f810b0bb2093400a80dc805f1ebc43082b707560ec41dc887110ea098c43d402b8006040a014c00301ee00340f681030176016c05182e304b21c44384870f0ec6379c757802901e200141064029804600a403480230052016c05182e300560b44106842b1f1a0c9a015c19500b602840d6802b23be083403b85630a2d00ae02d80a1035a071c08c84731e46112c760402980b6028c1818a1705be08f401c90b50e3602040e380c2800700a40f6805b142e0a4c17b80231dd60d0416e824104864084001811c8053008c0638017894e086a00ac1e913b640d2001c03d02a20f242618002800f10ac1064005853e08a2001c1ff0c3d000600681d7000607b400280b9093600ac01490610e1237ac6ec82e31e42024c00080150172001c015802920c21c246f5849b1bb20b8c2e5801705ba08e47cb801904864084065845b0105005e05c849b007e00840158029032a3f7c0498001002a001c00b90610e1237ac6ec82e302560834064870f1d5e1c443c080b30526172c16c80db005e05c40bf82dd047234fc7fa85791062081443c402f82120b7411c8f970032090c8108a708057005c00080151c2204aa014c20103ee001c01080b90936172c000801505ba08e4106819f01161c243858deb009237641718f9702f2006412184792042035a00bc0b9093600841b987091bd637641718de70e3200fc0c48fdf03621e5438580070b96000400a82dd04723e5c00c82432042027c4a38048800f040c05c849b05d2002c160400581ee000605c800100de075c00b802b000a00a4078802f029a001c074804a8053001c0498028802f005c000806e802f005c003829300aa11d403d80f280ab001c04981ca809702bc149823323821aea00bc017204a03ca00bc0070126005c014c4750395005e01780070526031c00b817d01d203cc12b80a91a7e203a00bc0071c3200647cb82e31bde1c5c38588130419000600181ed0006001c00b800100520ac479c80af052608340cf804b042204ea025c2530342462c30986510ca604b427a863f0d66079a014c14f021e083c1294001802e001c0018001029e043c10782930199000600b80070526000c16d823d0002050c0f18c8d15420892000c0070002005c24d829300c20654014807f0e2e1c2c8408171019a0482014c195000e000424d829300c2000c014871700fd00a6385908102e5000600382b10006024c02a8481204a18047f681631892050c091800500023fba00bc00303da001c16d8037047a056c14980931542005c0318f1f015e08e412882f50cb20e5200bc15b031d001e0038017006605f4011800302c2050c09a805105aa44cc480870901b237ac8128246800f005c019817d012602dc29180c70046040c10d800700e6008c0ca823f0111001e01180071a05005e00b80230126017a00bc14d0066024c05b82df006e008c0498029047a005c7eb80788093008401f80030dfe1c5c519403d89820972014cf21047a239400e828d062100560798029002a02e424d803d03860a6c627403d825600a601480f2805f000c0f6402983ae00540b4820d01e200540b4819f0042022c3878e03037a00a40f981ef02fe046c87140298126000c00a81690172126c0cf8c4f035a008404587091bd63cd43878e03037a00a47d481c50a1e00bc0d081ec805f1104010808b0e1a1c04384849b189e06b401f80030266048c0a4806702d604fc18d882d01cd00a605a8135025e35940a48146802b06e405c8015014e06d40168005015500560da820d03720054055844d037202e424d819f21021c246f587330ba2026200ac003029606b40e18f2f0219002e16b820c800b417c0028708800f192c48040058f3e37ac24d805c8007002c00180b9002a00bc16a8005000e063411d400782f2240406b4005800600bc16a80150172002c0498313016e019401480d50092029c0bc803d09021c44384870d0e9e37ac3918dff000e0014605820d127a3c4c1aa89cd11090126001802f05aa02e4032800b0052063404887091bd6012c0da90250091012e00180b9005e0b54014818d01221c246f5909709360164079402f802a02e424d80030016020c0348e7f031a1c240398deb0196425c02c8076802b002c00180150e2e1c2c017803d91d605e2017ca1f002b08f400180b900ca37fc40d803d002a00bc0bd80d3016200dc089801c805f005405c80031bfe00f4032800b010e00bc025408783c628a411180a68097425c10481e5044606e2024c179212e061a00ac0b9000629dc6ff803d1036019400581bf002a00be81280870369005611380d68007008c10d8003001603c2001c49b002a39fc3878e030092083402c804b000629f407940039cfe1c3439187091bd6063414980650052035404981db039e02ac1078fe70446001c002800300a600bc07184530211012e73f87091bce0354025825a80b339fc3848deb00ca002c06a90250356021c0558059009739fc3878e0300ca057453e804a810f40947048a990155012e086902502290126024829300ca008c06a8093009639fc3848deb09360194037807f9e423b6c11e82e305ea0ef404b8def02be00f406980b1021600dc068801c8097021c02f80748093040c00a82451cfe1c443c0818d0126083416c83550096066402482dd00fd)) (q (ReplayFast.packedGroup 6 0x3d4075801b017e062c4a39180803700c408b801a802b005400640218b26017200dc031226100560098009004612cc01e8293002a15fc00b80f70292000404280210016023438887130ec6075c10d80f302fa125c0fc824d0b26017402d801b1e8203ea00dc017006e00cc10c803505360c7200ac03d0afe05241178ded052600d414d820d002e004c0048049002a0b5c2068028802b02fc01f80508027004c001c0f1001e018406a817d0006075a009c17d00c60524000845d00461e1c00b80f708f2009c02f8039008a15fc01584830a1a141433284c70026005423087970f16006c22c402b802e03dc23c84b300560a6c8c0800c80c70004008405f82fa005c07b803d00de3e2c0064015850a00ea004c0150011000e001800880bb02040044005800a031202dc00502790166052800880af001475c405585fe0022029c4470011014683a8008809f0854004404b9eda0022024ce7d0011011e00280ba807f0c0c004403d800a040a01dc005057d00de00282ba806b074c0044033813a0022018c05b001100be77480088053001415d802901ed00b611081cf0a36043a002c00908660012015cf8f0011001600481d7000a03c2014cf8d1075007e00480011911007654981648037164c1774001801200048e481028003008c10d80010bde03ba000cfc5003e007426a853303fa077c357857d09ce138c272801b239204f415d894712de257c45f896d074e041c0f087d70faa2034396873b103e085c098800112ca25c406a84011c82259a00fd1c9003a135400d857d0d5e3f140ef81fd0a66007c09e82bb0906251c4b7895f12da25ac0f087d70faa203439d90b906da0dbc000401fa392007426a801b03be15f43578fc503fa14cc27784f3027a0aec4a3895f117e25b44b5810703c21f5c3ea872d0e7612ec000896506da38a408f401b803e006c00e810509ce12ac0ef857d228e008c26b84c5112600e401486870c3e023c015823101d60a2c2dc402b887210fc2dd81388053008c082801d003612ac00f84e51126135c0ef857d228e1b84374816d0d3210fc30f81390b76023a00fc01b020a130c1bb8fc5128e12cc006918102f9006e00f81df0afa451c44980571e423ba404d801a803f0a4c0ef857d228e155c00e84d709aa3f148c381411dd2199412a401d83be15f42aa401b87020dfc0aa4017802e00ca00cc4790951005e6fc8008801f083400780f6802b285c058400f801e005c0298047001237e403a801509660b5c89a81110e1a01dc3c6902502fa34a487c4017802e0024027823d0aa6063c09b4017801e006401b8009009e005400d82d1047a005a00dc00d001237e408181fd0356006c0078019006e0054259842b05be23cc323817d1482164c19f4019802a12cc0048df900a201d4029804705ae044403b9025001237e403a804705ae014c0be8d2913d9003e0eb80f7002a12cc004804f048a07f40cb8019006a130c0a6817d001e0b44006861d06b21c2438784751bce380c70c8fc1003a06cc0d380f9017a04ac0cb8515028a07047b1852f040a0f6445c401d801e0b4400a84b3022203ca007c00d001237e400a817d001e013c0cb84b314820d642c984751c320a54081861d0e221e043b18197085608a417185c90cf627f41fb401981ee005425980091bf2003c006811102fa003430e870f1c061c3439187091bce07f40d580091bf2003c0cb801903da01f4095818101e50066122801506d20064477401b8326065c0ec401986aa07b2007c49505a6003a00bc01d095a0402000c001039900560048df9006603c400480151bf200cc0d581a70366083400b800d05ae032401a814d01fe0d440eb81770856087c388870f0f023abc1fa80f3077a158c28b81ad1445004600880ee802b003400c8245002e083416b817d005a00540048df90066302c048870d0f1a1c8c38887810e9e01340eb801b06aa08d401884b91516038c48985970b2a0304798913f1286250433e86491ed20e9200dc01503d9006600b820d05ae05f40168015001237e40198c0b01221c3c701870d0e461c246f3801900d201440eb84b914fa01f447b80770302046200cc00902fa005c10682d7002a37e40198c0b05be07b447b84b903ad00560be800d103a04ac03081d7041a005c16b802d001237e400a8091029a03f47f2801b017a1c246f380190856035401981c1035e0b5c016835103920ef476d82cf227e0c1c76388bb1256103c4974019801237e41254017801237e40814015801237e4019821c8013000400440059bf203dc0fe80051e120b7406a81270322005410681ab002e02fc065835505b23e1200bcdf903fa001406a80230356083477580f705ba3c2400c8191024e112c891847308ea13c480f88b7003e0b640414015804607f400b400582fa000e001802901ee03c4002817b01b202fc05880cb032a02044a39144800b003423c8023089a0214026819520c246047ed87090e1a12d425b85930f2a1c048ce8623052a049400a82ef02d600140b040158f2a12dc25a8479089a07ec01d80058ee2124c890877f0eda12442d4851300e1000e0788029000603dc00287090dfa41840818dfd017d0016014800301ee005408187950046083410580bf08f244846fe87050ec617540024015848a00a4001802301ee021483080bb0e221c4c3b1802b053e) (ReplayFast.packedGroup 4 0x1c000800b000e00040018015003e069414d8005001e049c0784005800a0024003c017001a001401e80850046075c00780f3043605f40cd8a4f0a1e113425c81d10e221c2416882df0ec640247c680fa800b0014003803c800b0034078841f03ae0044002857f007a03a400080f30526003c0be850f097212a400c80df08ea031c33d805300aa1364374857f00221994009802f1e423e3401888df0096056200bc0110015001600280ee80270a1c1dc80128013000441780091089005603080468027018401d4011802e03da007c00303d9002602c805680070024001400b801e03c2004c00d0026031c00b80f7002205f40268027029207f400980090062002c0bb804f00960834171803d05ae022c388870d0ec61c043c681d7002a016c1938421085a109c00d806b00da010c02091610e52084c3b5401b88ea046c029850d05261364332802e802b002c00081a1005a05dc0be801b017a005200dc03900623a7a00ac01701ee009c04587091bce0074095400b807a052400880fd0692004c00480630afe002c23a80530a1a13643328661005e41ba005c01102fa0054005801701ee009c04687110e1a1d3c380802500dd00560a4801101fa0d240be8013001200e4782829b00423f6a008c0170002008c00d80150021006e259801302ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26167 : (runProg 6 (evenMask 217) (s26167,get4 s26167 0) p26167).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [51] [24, 58] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h56 h85 h94 h102 h104 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u98 := (R u118 (R u102 (R u101 Z1937 101) 102) 118)
  have u110 := (R u118 (R u102 (R u101 Z1939 101) 102) 118)
  have u70 := (R u118 (R u102 (R u101 Z1941 101) 102) 118)
  have u44 := (R u108 Z2223 108)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26167 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3837,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z781,(R Z6201 u104 104),Z781,Z781⟩,⟨(R u27 Z1559 27),(R Z7072 u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u57 Z2921 57)⟩,⟨⟨Z192,(R Z4826 u8 8),Z192,Z192⟩,⟨(R u91 Z964 91),(R (R (R Z6553 u52 52) u98 98) u116 116),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 Z1853 108),(R (R Z7283 u52 52) u116 116),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z3177⟩,⟨⟨Z510,Z5106,Z510,Z510⟩,⟨Z1184,(R Z6756 u104 104),Z1184,Z1184⟩,⟨(R u108 Z2266 108),Z7481,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3353⟩,⟨⟨Z676,Z5452,Z676,Z676⟩,⟨(R u91 Z1381 91),(R (R Z6906 u70 70) u94 94),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2485 u104 104) u110 110),(R (R Z7735 u98 98) u110 110),(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z817,Z6301,Z817,Z817⟩,⟨Z1608,(R (R Z7129 u98 98) u104 104),Z1608,Z1608⟩,Z2946⟩,⟨⟨(R (R Z348 u69 69) u103 103),(R Z4865 u8 8),(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1003,(R (R Z6605 u104 104) u110 110),Z1003,Z1003⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R (R Z7349 u52 52) u94 94) u116 116),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3251⟩,⟨⟨Z560,Z5132,Z560,Z560⟩,⟨(R u56 Z1214 56),Z6788,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2341,(R (R (R Z7527 u52 52) u98 98) u116 116),Z2341,Z2341⟩,Z3410⟩,⟨⟨Z698,Z5737,Z698,Z698⟩,⟨(R u27 Z1400 27),(R (R Z6936 u70 70) u98 98),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u118 Z2574 118),(R (R (R Z7765 u52 52) u98 98) u116 116),(R u118 Z2574 118),(R u118 Z2574 118)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4755 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z6366,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1652,Z7188,Z1652,Z1652⟩,(R u121 Z2979 121)⟩,⟨⟨(R u1 Z415 1),Z4959,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1041 u116 116),(R Z6672 u110 110),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u108 Z2147 108),Z7399,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u56 Z3273 56)⟩,⟨⟨(R u108 Z598 108),Z5162,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6833 u94 94) u110 110),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2403,(R (R (R Z7639 u52 52) u94 94) u116 116),Z2403,Z2403⟩,Z3465⟩,⟨⟨Z738,(R Z5997 u104 104),Z738,Z738⟩,⟨Z1457,(R (R (R Z6978 u52 52) u70 70) u116 116),Z1457,Z1457⟩,⟨(R (R Z2722 u21 21) u54 54),(R (R Z7807 u104 104) u110 110),(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩,Z3724⟩⟩,⟨⟨⟨Z141,(R Z4784 u8 8),Z141,Z141⟩,⟨Z924,(R (R Z6477 u52 52) u116 116),Z924,Z924⟩,⟨Z1787,(R (R (R Z7244 u52 52) u94 94) u116 116),Z1787,Z1787⟩,(R u108 Z3090 108)⟩,⟨⟨Z482,Z5076,Z482,Z482⟩,⟨(R u118 Z1134 118),(R (R Z6725 u70 70) u110 110),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u108 Z2250 108),(R (R (R Z7440 u52 52) u94 94) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R Z3311 u120 120)⟩,⟨⟨Z640,Z5209,Z640,Z640⟩,⟨(R Z1354 u94 94),(R (R (R Z6870 u52 52) u110 110) u116 116),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2438,(R (R Z7678 u52 52) u116 116),Z2438,Z2438⟩,Z3546⟩,⟨⟨Z760,(R (R (R Z6086 u52 52) u70 70) u116 116),Z760,Z760⟩,⟨Z1511,(R (R Z7014 u70 70) u104 104),Z1511,Z1511⟩,Z2850,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3858,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z796,(R (R Z6217 u52 52) u116 116),Z796,Z796⟩,⟨(R u27 Z1572 27),(R Z7085 u98 98),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4838 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z973 91),(R Z6562 u98 98),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1959 37),(R Z7296 u94 94),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u118 Z3195 118)⟩,⟨⟨(R u27 Z520 27),Z5112,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u85 Z1189 85),(R Z6771 u104 104),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2273 108),(R Z7502 u98 98),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3372⟩,⟨⟨Z680,Z5463,Z680,Z680⟩,⟨(R u91 Z1385 91),(R Z6916 u70 70),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u57 Z2497 57),(R (R Z7743 u98 98) u104 104),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z821,(R Z6318 u104 104),Z821,Z821⟩,⟨Z1618,(R (R Z7146 u104 104) u110 110),Z1618,Z1618⟩,(R u57 Z2950 57)⟩,⟨⟨Z384,(R Z4882 u8 8),Z384,Z384⟩,⟨Z1016,(R (R (R Z6613 u52 52) u104 104) u116 116),Z1016,Z1016⟩,⟨Z2086,(R Z7362 u104 104),Z2086,Z2086⟩,Z3260⟩,⟨⟨Z577,Z5138,Z577,Z577⟩,⟨Z1232,(R Z6796 u98 98),Z1232,Z1232⟩,⟨(R Z2350 u38 38),(R (R Z7535 u52 52) u116 116),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3432⟩,⟨⟨(R (R (R Z722 u70 70) u94 94) u110 110),Z5772,(R (R (R Z722 u70 70) u94 94) u110 110),(R (R (R Z722 u70 70) u94 94) u110 110)⟩,⟨(R u91 Z1421 91),(R Z6941 u70 70),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2606,(R Z7774 u104 104),Z2606,Z2606⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4759 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z890,Z6381,Z890,Z890⟩,⟨(R Z1656 u94 94),(R Z7204 u94 94),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u65 Z437 65),Z5061,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z6688,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R Z2191 u44 44),(R Z7405 u110 110),(R Z2191 u44 44),(R Z2191 u44 44)⟩,(R u56 Z3278 56)⟩,⟨⟨(R u108 Z604 108),Z5171,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6842 u98 98) u110 110),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2407,(R Z7650 u98 98),Z2407,Z2407⟩,Z3475⟩,⟨⟨Z745,(R (R Z6015 u52 52) u116 116),Z745,Z745⟩,⟨(R u85 Z1493 85),(R (R (R Z6986 u70 70) u94 94) u110 110),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R (R u118 (R Z2801 u117 117) 118) u120 120),(R (R (R Z7814 u52 52) u104 104) u116 116),(R (R u118 (R Z2801 u117 117) 118) u120 120),(R (R u118 (R Z2801 u117 117) 118) u120 120)⟩,Z3749⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4791 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z929,(R (R Z6495 u94 94) u98 98),Z929,Z929⟩,⟨Z1811,(R Z7255 u98 98),Z1811,Z1811⟩,Z3105⟩,⟨⟨Z491,Z5085,Z491,Z491⟩,⟨Z1158,(R Z6730 u70 70),Z1158,Z1158⟩,⟨(R u108 Z2254 108),(R Z7448 u98 98),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R Z3316 u120 120)⟩,⟨⟨Z650,Z5366,Z650,Z650⟩,⟨(R Z1358 u94 94),Z6876,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2445,(R (R (R (R Z7693 u52 52) u94 94) u98 98) u116 116),Z2445,Z2445⟩,Z3570⟩,⟨⟨Z765,(R Z6100 u70 70),Z765,Z765⟩,⟨Z1515,(R (R Z7025 u70 70) u110 110),Z1515,Z1515⟩,(R (R (R Z2856 u103 103) u117 117) u120 120),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z805,Z6245,Z805,Z805⟩,⟨(R u91 Z1586 91),(R Z7112 u110 110),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z272 u38 38),(R Z4852 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z982 91),(R Z6572 u104 104),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1969 37),(R (R Z7316 u52 52) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3233⟩,⟨⟨(R u91 Z541 91),Z5116,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1199,Z6777,Z1199,Z1199⟩,⟨(R u37 Z2281 37),(R (R Z7508 u52 52) u116 116),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3378⟩,⟨⟨Z684,Z5587,Z684,Z684⟩,⟨(R u91 Z1390 91),(R Z6923 u70 70),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7754 u98 98) u110 110),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4736 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z826,(R (R Z6333 u52 52) u116 116),Z826,Z826⟩,⟨Z1626,(R Z7161 u110 110),Z1626,Z1626⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z400 u70 70),(R Z4901 u8 8),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1027,(R Z6625 u104 104),Z1027,Z1027⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R (R Z7373 u52 52) u104 104) u116 116),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3265⟩,⟨⟨(R Z588 u44 44),Z5146,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1244,(R (R Z6802 u52 52) u116 116),Z1244,Z1244⟩,⟨(R Z2355 u38 38),(R (R (R Z7542 u52 52) u104 104) u116 116),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3437⟩,⟨⟨Z726,(R Z5956 u70 70),Z726,Z726⟩,⟨(R u91 Z1425 91),(R (R Z6949 u70 70) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2639,(R (R Z7787 u52 52) u116 116),Z2639,Z2639⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4763 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z906,Z6457,Z906,Z906⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7213,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u65 Z450 65),Z5065,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1095,(R (R Z6697 u52 52) u116 116),Z1095,Z1095⟩,⟨(R u108 Z2197 108),Z7410,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u56 Z3284 56)⟩,⟨⟨Z608,Z5177,Z608,Z608⟩,⟨Z1307,Z6851,Z1307,Z1307⟩,⟨Z2427,(R (R Z7656 u52 52) u116 116),Z2427,Z2427⟩,Z3508⟩,⟨⟨Z751,(R Z6046 u70 70),Z751,Z751⟩,⟨Z1503,(R (R (R (R Z6997 u52 52) u70 70) u98 98) u116 116),Z1503,Z1503⟩,⟨(R u56 Z2810 56),(R (R (R Z7839 u52 52) u110 110) u116 116),(R u56 Z2810 56),(R u56 Z2810 56)⟩,Z3756⟩⟩,⟨⟨⟨Z173,(R Z4800 u8 8),Z173,Z173⟩,⟨Z933,(R (R Z6509 u94 94) u110 110),Z933,Z933⟩,⟨(R Z1815 u97 97),(R (R Z7266 u104 104) u110 110),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u57 Z3124 57)⟩,⟨⟨Z499,Z5090,Z499,Z499⟩,⟨Z1173,Z6739,Z1173,Z1173⟩,⟨(R u108 Z2258 108),(R Z7453 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3322⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5380,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u27 Z1367 27),(R Z6889 u70 70),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2455,(R Z7703 u94 94),Z2455,Z2455⟩,Z3577⟩,⟨⟨Z771,(R (R Z6155 u52 52) u116 116),Z771,Z771⟩,⟨Z1519,(R (R (R Z7032 u52 52) u70 70) u116 116),Z1519,Z1519⟩,(R u56 Z2869 56),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,(R Z6264 u104 104),Z811,Z811⟩,⟨(R u91 Z1596 91),(R (R Z7118 u94 94) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z324 u8 8),(R Z4858 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z992,(R (R Z6586 u52 52) u116 116),Z992,Z992⟩,⟨(R u37 Z1973 37),(R (R Z7339 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3240⟩,⟨⟨(R u91 Z554 91),Z5125,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u56 Z1205 56),(R Z6783 u98 98),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u37 Z2290 37),(R (R (R Z7518 u52 52) u94 94) u116 116),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3385⟩,⟨⟨Z688,Z5710,Z688,Z688⟩,⟨(R u27 Z1395 27),(R Z6931 u70 70),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2563 u52 52) u54 54),(R (R (R Z7759 u52 52) u98 98) u116 116),(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4751 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z830,Z6344,Z830,Z830⟩,⟨Z1642,(R (R Z7169 u52 52) u116 116),Z1642,Z1642⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z404 u104 104),Z4908,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R Z1037 u116 116),(R (R (R Z6658 u52 52) u110 110) u116 116),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z2135,(R Z7387 u110 110),Z2135,Z2135⟩,(R u56 Z3269 56)⟩,⟨⟨Z592,Z5155,Z592,Z592⟩,⟨(R Z1251 u120 120),(R Z6821 u104 104),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2389,(R (R Z7557 u52 52) u116 116),Z2389,Z2389⟩,Z3449⟩,⟨⟨Z732,Z5969,Z732,Z732⟩,⟨(R u91 Z1429 91),(R Z6973 u70 70),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2645 u116 116),Z7796,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4773 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z913,(R Z6469 u110 110),Z913,Z913⟩,⟨(R Z1735 u38 38),(R Z7232 u110 110),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨Z472,Z5071,Z472,Z472⟩,⟨Z1112,(R Z6715 u70 70),Z1112,Z1112⟩,⟨(R u108 Z2205 108),(R (R Z7430 u52 52) u116 116),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3297⟩,⟨⟨Z612,Z5190,Z612,Z612⟩,⟨Z1330,(R Z6858 u104 104),Z1330,Z1330⟩,⟨(R Z2433 u103 103),(R (R (R Z7663 u52 52) u104 104) u116 116),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3539⟩,⟨⟨Z755,(R (R Z6072 u70 70) u104 104),Z755,Z755⟩,⟨Z1507,(R (R (R Z7005 u52 52) u70 70) u116 116),Z1507,Z1507⟩,(R u56 Z2816 56),Z3762⟩⟩,⟨⟨⟨Z188,(R Z4806 u8 8),Z188,Z188⟩,⟨(R u27 Z938 27),(R (R (R Z6519 u52 52) u94 94) u116 116),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1822,(R Z7271 u104 104),Z1822,Z1822⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨Z506,Z5094,Z506,Z506⟩,⟨(R u85 Z1178 85),Z6746,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2262 108),(R (R (R Z7464 u52 52) u104 104) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3341⟩,⟨⟨Z672,Z5431,Z672,Z672⟩,⟨(R u27 Z1377 27),(R Z6899 u70 70),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2467 108),(R (R (R Z7723 u52 52) u94 94) u116 116),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3591⟩,⟨⟨Z775,Z6185,Z775,Z775⟩,⟨Z1525,(R (R Z7049 u52 52) u116 116),Z1525,Z1525⟩,(R u56 (R (R Z2882 u52 52) u54 54) 56),Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3839,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z783,(R Z6203 u104 104),Z783,Z783⟩,⟨(R u27 Z1566 27),(R (R Z7078 u52 52) u116 116),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u57 Z2924 57)⟩,⟨⟨Z193,(R Z4827 u8 8),Z193,Z193⟩,⟨(R u91 Z967 91),(R (R (R Z6554 u52 52) u98 98) u116 116),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z7286,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,(R Z3179 u54 54)⟩,⟨⟨Z511,Z5107,Z511,Z511⟩,⟨(R u85 Z1186 85),(R (R Z6760 u52 52) u116 116),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2269 108),(R (R Z7484 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3355⟩,⟨⟨Z677,Z5457,Z677,Z677⟩,⟨(R u91 Z1382 91),(R (R Z6909 u70 70) u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2488,(R (R (R Z7737 u52 52) u98 98) u116 116),Z2488,Z2488⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z818,(R Z6305 u94 94),Z818,Z818⟩,⟨Z1609,(R (R (R Z7133 u52 52) u98 98) u116 116),Z1609,Z1609⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R Z4866 u8 8),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨(R Z1011 u52 52),(R (R Z6608 u104 104) u110 110),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u57 Z2067 57),(R Z7351 u94 94),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3252⟩,⟨⟨Z565,Z5135,Z565,Z565⟩,⟨(R u56 Z1216 56),(R (R Z6789 u52 52) u116 116),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2342,(R Z7529 u98 98),Z2342,Z2342⟩,Z3415⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5750,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u27 Z1402 27),(R Z6937 u70 70),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u118 Z2585 118),(R (R Z7770 u104 104) u110 110),(R u118 Z2585 118),(R u118 Z2585 118)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4756 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z6369 u104 104),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1653 u94 94),(R Z7194 u104 104),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u1 Z417 1),Z5057,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1070 85),(R (R Z6673 u52 52) u116 116),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u108 Z2159 108),(R Z7400 u94 94),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u56 Z3275 56)⟩,⟨⟨(R u108 Z600 108),Z5163,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z6835 u52 52) u94 94) u116 116),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2404,(R (R Z7644 u98 98) u104 104),Z2404,Z2404⟩,Z3469⟩,⟨⟨Z739,Z6009,Z739,Z739⟩,⟨(R Z1473 u21 21),(R Z6980 u70 70),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u118 (R u102 Z2796 102) 118),(R (R (R Z7808 u52 52) u104 104) u116 116),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,Z3742⟩⟩,⟨⟨⟨Z150,(R Z4785 u8 8),Z150,Z150⟩,⟨Z925,(R (R Z6478 u52 52) u116 116),Z925,Z925⟩,⟨Z1788,(R Z7246 u94 94),Z1788,Z1788⟩,(R u108 Z3094 108)⟩,⟨⟨Z484,Z5077,Z484,Z484⟩,⟨Z1148,(R Z6726 u70 70),Z1148,Z1148⟩,⟨(R u108 Z2251 108),(R Z7442 u94 94),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R Z3312 u120 120)⟩,⟨⟨Z642,Z5333,Z642,Z642⟩,⟨(R Z1355 u94 94),(R Z6872 u110 110),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2439,(R (R Z7683 u52 52) u116 116),Z2439,Z2439⟩,Z3550⟩,⟨⟨Z761,(R (R (R Z6087 u52 52) u70 70) u116 116),Z761,Z761⟩,⟨Z1512,(R (R Z7015 u70 70) u104 104),Z1512,Z1512⟩,(R (R (R Z2853 u103 103) u117 117) u120 120),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z799 u8 8),(R (R Z6218 u52 52) u116 116),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1580 91),(R (R Z7091 u52 52) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4847 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z977 91),(R Z6569 u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1960 37),(R Z7301 u110 110),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R (R Z3207 u94 94) u110 110)⟩,⟨⟨(R u27 Z522 27),Z5113,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1190 85),(R Z6773 u110 110),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2274 108),Z7503,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3373⟩,⟨⟨Z681,Z5506,Z681,Z681⟩,⟨(R u91 Z1387 91),(R Z6917 u70 70),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 Z2499 57),(R (R (R (R Z7744 u52 52) u98 98) u104 104) u116 116),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z822,(R Z6319 u104 104),Z822,Z822⟩,⟨Z1620,(R (R (R Z7148 u52 52) u104 104) u116 116),Z1620,Z1620⟩,(R u57 Z2951 57)⟩,⟨⟨Z385,(R Z4886 u8 8),Z385,Z385⟩,⟨Z1018,(R (R (R Z6614 u52 52) u104 104) u116 116),Z1018,Z1018⟩,⟨(R u121 Z2093 121),(R (R Z7366 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3262⟩,⟨⟨Z579,Z5139,Z579,Z579⟩,⟨Z1233,Z6797,Z1233,Z1233⟩,⟨(R Z2351 u38 38),Z7537,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3433⟩,⟨⟨(R (R (R Z723 u70 70) u94 94) u110 110),Z5850,(R (R (R Z723 u70 70) u94 94) u110 110),(R (R (R Z723 u70 70) u94 94) u110 110)⟩,⟨(R u91 Z1422 91),(R (R (R Z6942 u52 52) u70 70) u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2613,(R Z7782 u110 110),Z2613,Z2613⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4760 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z896,(R (R Z6385 u52 52) u116 116),Z896,Z896⟩,⟨(R Z1658 u94 94),(R Z7205 u98 98),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u65 Z441 65),Z5062,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R Z6693 u52 52) u116 116),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R Z2193 u44 44),Z7406,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u56 Z3279 56)⟩,⟨⟨Z605,Z5172,Z605,Z605⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z6844 u52 52) u98 98) u116 116),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2414,(R Z7652 u104 104),Z2414,Z2414⟩,Z3489⟩,⟨⟨Z747,(R (R Z6016 u52 52) u116 116),Z747,Z747⟩,⟨(R Z1496 u94 94),(R (R (R (R Z6988 u52 52) u70 70) u94 94) u116 116),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2806,(R (R (R Z7833 u52 52) u110 110) u116 116),Z2806,Z2806⟩,Z3750⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4792 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z930,(R Z6497 u94 94),Z930,Z930⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z7256 u98 98),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u57 Z3106 57)⟩,⟨⟨Z492,Z5086,Z492,Z492⟩,⟨Z1167,Z6732,Z1167,Z1167⟩,⟨(R u108 Z2255 108),(R (R (R Z7449 u52 52) u98 98) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3317⟩,⟨⟨Z656,Z5373,Z656,Z656⟩,⟨(R u27 Z1362 27),Z6877,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2449,(R (R Z7695 u94 94) u98 98),Z2449,Z2449⟩,Z3572⟩,⟨⟨Z766,Z6114,Z766,Z766⟩,⟨Z1516,(R (R Z7026 u70 70) u110 110),Z1516,Z1516⟩,(R (R Z2858 u103 103) u117 117),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z806,(R Z6249 u94 94),Z806,Z806⟩,⟨(R u91 Z1590 91),Z7113,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2935 121)⟩,⟨⟨Z300,(R Z4853 u8 8),Z300,Z300⟩,⟨Z985,(R Z6578 u110 110),Z985,Z985⟩,⟨(R u37 Z1970 37),Z7334,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3234⟩,⟨⟨(R u91 Z544 91),Z5118,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1201,Z6778,Z1201,Z1201⟩,⟨(R u37 Z2284 37),(R (R Z7512 u94 94) u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3380⟩,⟨⟨Z685,Z5596,Z685,Z685⟩,⟨(R u91 Z1391 91),(R (R Z6924 u70 70) u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2541,(R (R (R (R Z7755 u52 52) u98 98) u110 110) u116 116),Z2541,Z2541⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4740 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z827,(R (R Z6334 u52 52) u116 116),Z827,Z827⟩,⟨Z1631,(R (R Z7163 u52 52) u116 116),Z1631,Z1631⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4902 u8 8),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1029,(R Z6627 u104 104),Z1029,Z1029⟩,⟨Z2117,(R Z7375 u104 104),Z2117,Z2117⟩,(R u56 Z3266 56)⟩,⟨⟨(R Z589 u44 44),Z5147,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1248,Z6804,Z1248,Z1248⟩,⟨Z2382,(R Z7544 u104 104),Z2382,Z2382⟩,Z3441⟩,⟨⟨Z728,Z5959,Z728,Z728⟩,⟨(R u91 Z1426 91),(R (R Z6951 u70 70) u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2641 u116 116),Z7789,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4765 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z907,Z6459,Z907,Z907⟩,⟨Z1726,(R Z7228 u98 98),Z1726,Z1726⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z455,Z5066,Z455,Z455⟩,⟨Z1106,(R (R Z6700 u52 52) u116 116),Z1106,Z1106⟩,⟨(R u108 Z2198 108),(R Z7424 u98 98),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3291⟩,⟨⟨(R u108 Z609 108),Z5180,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1318,(R (R Z6852 u52 52) u116 116),Z1318,Z1318⟩,⟨(R (R Z2429 u103 103) u109 109),Z7658,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3509⟩,⟨⟨Z752,(R Z6053 u70 70),Z752,Z752⟩,⟨Z1504,(R (R Z6999 u70 70) u98 98),Z1504,Z1504⟩,⟨(R u56 Z2811 56),(R (R Z7844 u52 52) u116 116),(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3757⟩⟩,⟨⟨⟨Z184,(R Z4801 u8 8),Z184,Z184⟩,⟨Z934,(R Z6513 u94 94),Z934,Z934⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7267 u104 104),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u121 Z3132 121)⟩,⟨⟨Z501,Z5091,Z501,Z501⟩,⟨(R u85 Z1175 85),(R Z6742 u110 110),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2259 108),(R (R Z7457 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3337⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5383,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u27 Z1368 27),(R (R Z6890 u70 70) u94 94),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2458 u44 44),(R (R (R (R Z7708 u52 52) u94 94) u104 104) u116 116),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3578⟩,⟨⟨Z772,(R (R Z6156 u52 52) u116 116),Z772,Z772⟩,⟨Z1520,(R (R (R Z7033 u52 52) u70 70) u116 116),Z1520,Z1520⟩,(R u56 Z2879 56),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z812,(R Z6269 u110 110),Z812,Z812⟩,⟨(R u91 Z1597 91),(R (R Z7122 u94 94) u110 110),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2941 121)⟩,⟨⟨Z332,(R Z4861 u8 8),Z332,Z332⟩,⟨Z995,(R (R Z6587 u52 52) u116 116),Z995,Z995⟩,⟨(R u37 Z1974 37),(R (R Z7343 u94 94) u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3245⟩,⟨⟨(R u91 Z555 91),Z5127,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1206,Z6784,Z1206,Z1206⟩,⟨(R u37 Z2291 37),(R Z7522 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3386⟩,⟨⟨Z689,Z5715,Z689,Z689⟩,⟨(R u27 Z1397 27),(R Z6932 u70 70),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2564 u52 52) u54 54),(R Z7761 u98 98),(R (R Z2564 u52 52) u54 54),(R (R Z2564 u52 52) u54 54)⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),(R Z4752 u8 8),(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨(R u65 Z859 65),Z6355,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1649,Z7173,Z1649,Z1649⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z4910,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R Z1038 u116 116),(R (R (R Z6659 u52 52) u110 110) u116 116),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z2138 u44 44),(R (R Z7388 u52 52) u116 116),(R Z2138 u44 44),(R Z2138 u44 44)⟩,Z3270⟩,⟨⟨Z593,Z5156,Z593,Z593⟩,⟨(R Z1252 u120 120),(R Z6823 u110 110),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2392,(R (R Z7562 u52 52) u116 116),Z2392,Z2392⟩,Z3460⟩,⟨⟨Z733,(R Z5985 u94 94),Z733,Z733⟩,⟨(R u91 Z1430 91),(R (R Z6974 u70 70) u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2646,(R (R Z7803 u104 104) u110 110),Z2646,Z2646⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4776 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z918,(R Z6471 u110 110),Z918,Z918⟩,⟨(R Z1737 u38 38),(R (R Z7234 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z3074 u52 52)⟩,⟨⟨Z475,Z5072,Z475,Z475⟩,⟨(R u85 Z1122 85),(R Z6716 u70 70),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2207,Z7432,Z2207,Z2207⟩,Z3303⟩,⟨⟨Z618,Z5191,Z618,Z618⟩,⟨Z1331,(R (R (R Z6859 u52 52) u104 104) u116 116),Z1331,Z1331⟩,⟨(R (R Z2434 u103 103) u109 109),(R Z7673 u110 110),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3540⟩,⟨⟨Z757,(R (R Z6078 u70 70) u110 110),Z757,Z757⟩,⟨Z1508,(R (R (R Z7010 u70 70) u104 104) u110 110),Z1508,Z1508⟩,Z2817,Z3763⟩⟩,⟨⟨⟨Z189,(R Z4810 u8 8),Z189,Z189⟩,⟨(R u27 Z941 27),(R (R (R Z6520 u52 52) u94 94) u116 116),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1825,(R (R (R Z7279 u52 52) u110 110) u116 116),Z1825,Z1825⟩,Z3158⟩,⟨⟨Z507,Z5101,Z507,Z507⟩,⟨Z1181,Z6747,Z1181,Z1181⟩,⟨(R u108 Z2263 108),(R (R (R Z7475 u52 52) u110 110) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3343⟩,⟨⟨Z673,Z5432,Z673,Z673⟩,⟨(R u91 Z1378 91),(R Z6901 u70 70),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2468 108),(R (R (R Z7728 u52 52) u94 94) u116 116),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3598⟩,⟨⟨Z776,(R Z6189 u94 94),Z776,Z776⟩,⟨Z1526,(R (R Z7064 u52 52) u116 116),Z1526,Z1526⟩,(R u57 Z2915 57),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3841,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z784,(R Z6209 u110 110),Z784,Z784⟩,⟨(R u27 Z1570 27),Z7083,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u57 Z2925 57)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4828 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z970 91),(R (R (R Z6555 u52 52) u98 98) u116 116),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1879 37),(R (R Z7288 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z3180 u54 54)⟩,⟨⟨(R u27 Z515 27),Z5108,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u85 Z1187 85),(R Z6768 u94 94),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2271 108),(R (R Z7485 u52 52) u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3357⟩,⟨⟨Z678,Z5461,Z678,Z678⟩,⟨(R u91 Z1383 91),(R (R Z6911 u70 70) u110 110),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u57 Z2490 57),(R Z7739 u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z819,Z6313,Z819,Z819⟩,⟨Z1614,(R Z7135 u98 98),Z1614,Z1614⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R Z4867 u8 8),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨(R Z1012 u52 52),(R Z6610 u104 104),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u57 Z2074 57),(R (R Z7354 u98 98) u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3258⟩,⟨⟨Z570,Z5136,Z570,Z570⟩,⟨(R u56 Z1219 56),Z6791,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2345,(R Z7530 u98 98),Z2345,Z2345⟩,Z3417⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z5751,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u27 Z1403 27),(R (R Z6938 u70 70) u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2591 u98 98) u116 116),(R Z7771 u104 104),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4757 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z883,(R Z6371 u104 104),Z883,Z883⟩,⟨(R Z1654 u94 94),(R Z7196 u110 110),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u121 Z2981 121)⟩,⟨⟨Z429,Z5058,Z429,Z429⟩,⟨(R u85 Z1079 85),(R (R Z6674 u52 52) u116 116),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R (R Z2168 u98 98) u110 110),(R Z7401 u98 98),(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,Z3276⟩,⟨⟨Z602,Z5164,Z602,Z602⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6837 u94 94),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2405,(R Z7647 u98 98),Z2405,Z2405⟩,Z3470⟩,⟨⟨Z742,(R (R Z6013 u52 52) u116 116),Z742,Z742⟩,⟨(R u85 Z1487 85),(R (R (R Z6982 u70 70) u94 94) u98 98),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u118 Z2797 118),(R Z7810 u104 104),(R u118 Z2797 118),(R u118 Z2797 118)⟩,Z3743⟩⟩,⟨⟨⟨Z161,(R Z4788 u8 8),Z161,Z161⟩,⟨Z926,(R (R Z6479 u52 52) u116 116),Z926,Z926⟩,⟨Z1791,(R (R Z7249 u98 98) u104 104),Z1791,Z1791⟩,(R u108 Z3097 108)⟩,⟨⟨Z485,Z5079,Z485,Z485⟩,⟨Z1154,(R (R (R Z6727 u52 52) u70 70) u116 116),Z1154,Z1154⟩,⟨(R u108 Z2252 108),(R (R Z7445 u98 98) u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3314 u120 120)⟩,⟨⟨Z643,Z5342,Z643,Z643⟩,⟨(R Z1356 u94 94),(R Z6873 u110 110),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2443,(R (R Z7684 u52 52) u116 116),Z2443,Z2443⟩,Z3564⟩,⟨⟨Z763,(R (R (R Z6088 u52 52) u70 70) u116 116),Z763,Z763⟩,⟨Z1513,(R (R Z7022 u70 70) u110 110),Z1513,Z1513⟩,(R (R Z2854 u117 117) u120 120),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z801 u8 8),(R (R Z6219 u52 52) u116 116),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1584 91),(R Z7108 u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z2930 121)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4849 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z979 91),(R Z6570 u104 104),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1961 37),(R (R Z7303 u52 52) u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z3211⟩,⟨⟨(R u27 Z528 27),Z5114,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1193,Z6774,Z1193,Z1193⟩,⟨(R u108 Z2275 108),(R Z7504 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3375⟩,⟨⟨Z682,Z5507,Z682,Z682⟩,⟨(R u91 Z1388 91),(R Z6920 u70 70),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2516 121),(R (R Z7746 u98 98) u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4147,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z824,(R Z6320 u104 104),Z824,Z824⟩,⟨Z1621,(R Z7151 u104 104),Z1621,Z1621⟩,(R u57 Z2952 57)⟩,⟨⟨Z387,(R Z4887 u8 8),Z387,Z387⟩,⟨Z1021,(R (R (R Z6615 u52 52) u104 104) u116 116),Z1021,Z1021⟩,⟨(R u121 Z2100 121),(R (R Z7371 u104 104) u110 110),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3263⟩,⟨⟨Z582,Z5140,Z582,Z582⟩,⟨Z1235,(R Z6798 u104 104),Z1235,Z1235⟩,⟨(R Z2353 u38 38),(R (R Z7540 u104 104) u110 110),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3434⟩,⟨⟨Z724,Z5872,Z724,Z724⟩,⟨(R u91 Z1423 91),(R Z6944 u70 70),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2616 u52 52),(R (R (R Z7783 u52 52) u110 110) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3696⟩⟩,⟨⟨⟨Z113,(R Z4761 u8 8),Z113,Z113⟩,⟨Z898,(R (R Z6386 u52 52) u116 116),Z898,Z898⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7207 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u65 Z443 65),Z5063,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R Z6694 u52 52) u116 116),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R Z2194 u44 44),(R (R Z7407 u52 52) u116 116),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u56 Z3281 56)⟩,⟨⟨(R u108 Z606 108),Z5175,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6848 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2415,(R Z7654 u110 110),Z2415,Z2415⟩,Z3491⟩,⟨⟨Z749,(R Z6030 u70 70),Z749,Z749⟩,⟨Z1501,(R (R Z6990 u70 70) u94 94),Z1501,Z1501⟩,⟨(R u56 Z2807 56),(R Z7835 u110 110),(R u56 Z2807 56),(R u56 Z2807 56)⟩,Z3752⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4796 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z931,(R Z6498 u94 94),Z931,Z931⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z7257 u104 104),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u57 Z3112 57)⟩,⟨⟨Z495,Z5087,Z495,Z495⟩,⟨Z1168,Z6733,Z1168,Z1168⟩,⟨(R u108 Z2256 108),(R Z7451 u98 98),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3319⟩,⟨⟨(R Z665 u69 69),Z5375,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1363 27),(R (R Z6879 u52 52) u116 116),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2450,(R (R Z7699 u94 94) u110 110),Z2450,Z2450⟩,Z3574⟩,⟨⟨Z768,(R (R Z6153 u52 52) u116 116),Z768,Z768⟩,⟨Z1517,(R (R (R Z7027 u52 52) u70 70) u116 116),Z1517,Z1517⟩,(R u56 Z2867 56),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z807,Z6257,Z807,Z807⟩,⟨(R u91 Z1591 91),(R (R Z7114 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z322 u8 8),(R Z4856 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z989,(R Z6580 u110 110),Z989,Z989⟩,⟨(R u37 Z1971 37),(R Z7335 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3236⟩,⟨⟨(R u91 Z546 91),Z5121,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1202,Z6781,Z1202,Z1202⟩,⟨(R u37 Z2285 37),(R Z7513 u94 94),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3382⟩,⟨⟨Z686,Z5606,Z686,Z686⟩,⟨(R u91 Z1393 91),(R (R Z6926 u70 70) u110 110),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2551,(R (R Z7757 u98 98) u110 110),Z2551,Z2551⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4741 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z828,(R (R Z6335 u52 52) u116 116),Z828,Z828⟩,⟨Z1640,Z7165,Z1640,Z1640⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R Z402 u70 70) u104 104),(R Z4903 u8 8),(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨Z1032,(R Z6628 u104 104),Z1032,Z1032⟩,⟨Z2122,(R (R (R Z7384 u52 52) u110 110) u116 116),Z2122,Z2122⟩,Z3267⟩,⟨⟨(R Z590 u44 44),Z5148,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1249 u120 120),Z6805,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2383,(R Z7545 u104 104),Z2383,Z2383⟩,Z3443⟩,⟨⟨Z729,Z5961,Z729,Z729⟩,⟨(R u91 Z1427 91),(R (R (R Z6955 u52 52) u70 70) u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2642 u116 116),(R (R Z7792 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4766 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z908,(R Z6461 u104 104),Z908,Z908⟩,⟨(R Z1733 u38 38),Z7229,(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z459,Z5067,Z459,Z459⟩,⟨Z1107,(R Z6713 u70 70),Z1107,Z1107⟩,⟨(R u108 Z2201 108),(R Z7426 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3293⟩,⟨⟨(R u108 Z610 108),Z5181,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1324,Z6854,Z1324,Z1324⟩,⟨(R (R Z2430 u103 103) u109 109),(R (R Z7661 u104 104) u110 110),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3510⟩,⟨⟨Z753,(R Z6055 u70 70),Z753,Z753⟩,⟨Z1505,(R (R Z7000 u70 70) u98 98),Z1505,Z1505⟩,⟨(R u56 Z2813 56),(R (R Z7845 u52 52) u116 116),(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3758⟩⟩,⟨⟨⟨Z185,(R Z4802 u8 8),Z185,Z185⟩,⟨Z935,(R (R (R Z6517 u52 52) u94 94) u116 116),Z935,Z935⟩,⟨Z1818,(R (R (R Z7268 u52 52) u104 104) u116 116),Z1818,Z1818⟩,(R u121 Z3138 121)⟩,⟨⟨Z503,Z5092,Z503,Z503⟩,⟨(R u85 Z1176 85),Z6743,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2260 108),(R (R Z7462 u104 104) u110 110),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3339⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5388,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u27 Z1369 27),(R (R Z6893 u70 70) u104 104),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2460 u44 44),(R (R (R (R Z7719 u52 52) u94 94) u110 110) u116 116),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3579⟩,⟨⟨Z773,Z6177,Z773,Z773⟩,⟨Z1521,(R Z7042 u94 94),Z1521,Z1521⟩,(R u56 (R (R Z2880 u52 52) u54 54) 56),Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3875,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z813,(R (R Z6277 u52 52) u116 116),Z813,Z813⟩,⟨(R u91 Z1598 91),(R (R (R Z7124 u52 52) u94 94) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2943 121)⟩,⟨⟨Z334,(R Z4862 u8 8),Z334,Z334⟩,⟨Z1000,(R (R Z6588 u52 52) u116 116),Z1000,Z1000⟩,⟨(R u56 Z2019 56),(R Z7344 u94 94),(R u56 Z2019 56),(R u56 Z2019 56)⟩,Z3246⟩,⟨⟨(R u91 Z557 91),Z5129,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u56 Z1208 56),(R Z6785 u104 104),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2330,(R (R Z7523 u98 98) u104 104),Z2330,Z2330⟩,Z3390⟩,⟨⟨Z690,Z5735,Z690,Z690⟩,⟨(R u27 Z1398 27),(R Z6934 u70 70),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2565 u52 52),(R Z7762 u98 98),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3652⟩⟩,⟨⟨⟨Z88,(R Z4753 u8 8),Z88,Z88⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z6357 u94 94),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1650,(R Z7177 u94 94),Z1650,Z1650⟩,(R u121 Z2977 121)⟩,⟨⟨Z406,Z4922,Z406,Z406⟩,⟨(R Z1039 u116 116),(R (R (R Z6660 u52 52) u110 110) u116 116),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z2140 u44 44),(R (R Z7393 u52 52) u116 116),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3271⟩,⟨⟨(R u108 Z595 108),Z5158,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1253 u120 120),(R (R Z6825 u52 52) u116 116),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2395,(R (R Z7563 u52 52) u116 116),Z2395,Z2395⟩,Z3462⟩,⟨⟨Z735,Z5993,Z735,Z735⟩,⟨Z1447,(R (R Z6976 u70 70) u110 110),Z1447,Z1447⟩,⟨(R u37 Z2712 37),(R (R (R (R Z7804 u52 52) u104 104) u110 110) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4777 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z920,(R Z6472 u110 110),Z920,Z920⟩,⟨Z1765,(R (R Z7238 u94 94) u98 98),Z1765,Z1765⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z480,Z5074,Z480,Z480⟩,⟨(R u118 (R u85 Z1125 85) 118),(R (R Z6720 u70 70) u94 94),(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z2211,(R (R Z7434 u94 94) u98 98),Z2211,Z2211⟩,Z3306⟩,⟨⟨Z630,Z5192,Z630,Z630⟩,⟨Z1347,(R Z6862 u104 104),Z1347,Z1347⟩,⟨Z2435,(R (R (R Z7674 u52 52) u110 110) u116 116),Z2435,Z2435⟩,Z3542⟩,⟨⟨Z758,(R (R Z6080 u70 70) u110 110),Z758,Z758⟩,⟨Z1509,(R (R Z7011 u70 70) u104 104),Z1509,Z1509⟩,Z2819,Z3776⟩⟩,⟨⟨⟨Z190,(R Z4811 u8 8),Z190,Z190⟩,⟨(R u27 Z945 27),(R Z6525 u94 94),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1831,(R Z7281 u110 110),Z1831,Z1831⟩,Z3168⟩,⟨⟨Z508,Z5103,Z508,Z508⟩,⟨Z1182,(R Z6753 u94 94),Z1182,Z1182⟩,⟨(R u108 Z2264 108),(R Z7477 u110 110),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3351⟩,⟨⟨Z674,Z5441,Z674,Z674⟩,⟨(R u91 Z1379 91),(R Z6902 u70 70),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2471,(R (R (R Z7729 u52 52) u94 94) u116 116),Z2471,Z2471⟩,Z3599⟩,⟨⟨Z777,Z6197,Z777,Z777⟩,⟨Z1553,Z7068,Z1553,Z1553⟩,(R u57 Z2916 57),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z790,Z6214,Z790,Z790⟩,⟨(R u27 Z1571 27),(R Z7084 u94 94),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4836 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z971 91),(R (R (R Z6556 u52 52) u98 98) u116 116),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7289 u52 52) u116 116),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u118 Z3186 118)⟩,⟨⟨(R u27 Z518 27),Z5109,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1188 85),Z6770,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2272 108),Z7488,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3359⟩,⟨⟨Z679,Z5462,Z679,Z679⟩,⟨(R u91 Z1384 91),(R (R (R Z6913 u52 52) u70 70) u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 Z2493 57),(R (R (R Z7742 u98 98) u104 104) u110 110),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z820,(R Z6317 u104 104),Z820,Z820⟩,⟨Z1617,(R (R Z7141 u52 52) u116 116),Z1617,Z1617⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z4876 u8 8),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R Z1014 u52 52),(R Z6612 u104 104),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u57 Z2076 57),(R (R (R Z7358 u52 52) u98 98) u116 116),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3259⟩,⟨⟨Z576,Z5137,Z576,Z576⟩,⟨(R Z1222 u8 8),Z6792,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2348,(R Z7531 u104 104),Z2348,Z2348⟩,Z3420⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),Z5752,(R (R (R Z721 u70 70) u94 94) u110 110),(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨(R u27 Z1404 27),(R (R Z6940 u70 70) u110 110),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2594,(R (R (R Z7772 u52 52) u104 104) u116 116),Z2594,Z2594⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4758 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z887,(R Z6377 u110 110),Z887,Z887⟩,⟨(R Z1655 u94 94),(R (R Z7198 u52 52) u116 116),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z434 65),Z5059,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z6675 u52 52) u116 116),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z2170,(R Z7403 u104 104),Z2170,Z2170⟩,Z3277⟩,⟨⟨Z603,Z5165,Z603,Z603⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6840 u98 98) u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2406,(R (R (R Z7648 u52 52) u98 98) u116 116),Z2406,Z2406⟩,Z3472⟩,⟨⟨Z744,(R (R Z6014 u52 52) u116 116),Z744,Z744⟩,⟨Z1489,(R (R Z6983 u70 70) u94 94),Z1489,Z1489⟩,⟨(R u118 (R u102 Z2799 102) 118),(R (R (R Z7813 u52 52) u104 104) u116 116),(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩,Z3746⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4789 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z927,(R (R Z6493 u94 94) u98 98),Z927,Z927⟩,⟨Z1801,(R (R (R Z7253 u52 52) u98 98) u116 116),Z1801,Z1801⟩,(R Z3100 u116 116)⟩,⟨⟨Z488,Z5081,Z488,Z488⟩,⟨Z1156,(R Z6729 u70 70),Z1156,Z1156⟩,⟨(R u108 Z2253 108),(R (R Z7447 u98 98) u110 110),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3315 u120 120)⟩,⟨⟨Z647,Z5363,Z647,Z647⟩,⟨Z1357,(R (R Z6874 u52 52) u116 116),Z1357,Z1357⟩,⟨Z2444,(R (R Z7688 u94 94) u98 98),Z2444,Z2444⟩,Z3568⟩,⟨⟨Z764,(R Z6094 u70 70),Z764,Z764⟩,⟨Z1514,(R (R (R (R Z7023 u52 52) u70 70) u110 110) u116 116),Z1514,Z1514⟩,(R (R (R Z2855 u103 103) u117 117) u120 120),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z803 u8 8),Z6237,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1585 91),Z7109,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4850 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z980 91),(R Z6571 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1962 37),(R Z7312 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z3219⟩,⟨⟨(R u27 Z531 27),Z5115,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1194,(R (R Z6775 u52 52) u116 116),Z1194,Z1194⟩,⟨(R u37 Z2278 37),(R Z7506 u110 110),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3376⟩,⟨⟨Z683,Z5508,Z683,Z683⟩,⟨(R u91 Z1389 91),(R (R Z6921 u70 70) u94 94),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2529 121),(R (R Z7747 u98 98) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4733 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z825,(R Z6325 u110 110),Z825,Z825⟩,⟨Z1622,(R (R (R Z7159 u52 52) u110 110) u116 116),Z1622,Z1622⟩,(R u57 Z2953 57)⟩,⟨⟨Z396,(R Z4888 u8 8),Z396,Z396⟩,⟨Z1026,(R (R (R Z6616 u52 52) u104 104) u116 116),Z1026,Z1026⟩,⟨(R u121 Z2106 121),(R Z7372 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3264⟩,⟨⟨(R Z587 u44 44),Z5145,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1241,Z6801,Z1241,Z1241⟩,⟨(R Z2354 u38 38),(R Z7541 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3436⟩,⟨⟨Z725,(R (R Z5939 u52 52) u116 116),Z725,Z725⟩,⟨(R u91 Z1424 91),(R Z6947 u70 70),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2632,(R Z7785 u110 110),Z2632,Z2632⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4762 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z904,(R (R Z6387 u52 52) u116 116),Z904,Z904⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7211 u52 52) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u65 Z447 65),Z5064,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R Z6696 u52 52) u116 116),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R Z2195 u44 44),Z7409,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u56 Z3282 56)⟩,⟨⟨(R u108 Z607 108),Z5176,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6850 u110 110),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2418,Z7655,Z2418,Z2418⟩,Z3495⟩,⟨⟨Z750,(R Z6038 u70 70),Z750,Z750⟩,⟨Z1502,(R (R (R Z6993 u70 70) u98 98) u104 104),Z1502,Z1502⟩,⟨(R u56 Z2808 56),(R (R (R Z7838 u52 52) u110 110) u116 116),(R u56 Z2808 56),(R u56 Z2808 56)⟩,Z3754⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4799 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z932,(R (R Z6501 u94 94) u104 104),Z932,Z932⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7261 u52 52) u116 116),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u57 Z3118 57)⟩,⟨⟨Z497,Z5089,Z497,Z497⟩,⟨(R Z1170 u21 21),(R Z6737 u94 94),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2257 108),(R Z7452 u98 98),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3321⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5379,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u27 Z1365 27),(R (R Z6880 u52 52) u116 116),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2451,(R (R (R Z7701 u52 52) u94 94) u116 116),Z2451,Z2451⟩,Z3575⟩,⟨⟨Z770,(R (R Z6154 u52 52) u116 116),Z770,Z770⟩,⟨Z1518,(R Z7030 u70 70),Z1518,Z1518⟩,(R u56 Z2868 56),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z809,(R Z6261 u104 104),Z809,Z809⟩,⟨(R u91 Z1592 91),Z7116,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z323 u8 8),(R Z4857 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z990,(R (R Z6585 u52 52) u116 116),Z990,Z990⟩,⟨(R u37 Z1972 37),(R Z7337 u110 110),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3239⟩,⟨⟨(R u91 Z550 91),Z5124,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1203,(R Z6782 u94 94),Z1203,Z1203⟩,⟨(R u37 Z2287 37),(R (R Z7516 u94 94) u110 110),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3384⟩,⟨⟨Z687,Z5661,Z687,Z687⟩,⟨Z1394,(R (R (R Z6928 u52 52) u70 70) u116 116),Z1394,Z1394⟩,⟨Z2561,(R (R Z7758 u98 98) u110 110),Z2561,Z2561⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4744 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z829,(R (R Z6336 u52 52) u116 116),Z829,Z829⟩,⟨Z1641,(R (R Z7168 u52 52) u116 116),Z1641,Z1641⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z4906,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨Z1036,(R (R (R Z6657 u52 52) u110 110) u116 116),Z1036,Z1036⟩,⟨Z2134,(R Z7386 u110 110),Z2134,Z2134⟩,Z3268⟩,⟨⟨(R Z591 u44 44),Z5150,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1250 u120 120),Z6820,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2388,(R (R (R Z7553 u52 52) u110 110) u116 116),Z2388,Z2388⟩,Z3446⟩,⟨⟨Z731,Z5965,Z731,Z731⟩,⟨(R u91 Z1428 91),(R (R Z6972 u70 70) u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2644 u116 116),(R (R Z7793 u52 52) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4767 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z911,(R Z6464 u104 104),Z911,Z911⟩,⟨(R Z1734 u38 38),(R Z7230 u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z463,Z5070,Z463,Z463⟩,⟨Z1109,(R Z6714 u70 70),Z1109,Z1109⟩,⟨(R u108 Z2203 108),(R Z7428 u110 110),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3294⟩,⟨⟨(R u108 Z611 108),Z5182,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1329,(R (R Z6857 u104 104) u110 110),Z1329,Z1329⟩,⟨(R (R Z2432 u103 103) u109 109),(R Z7662 u104 104),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3536⟩,⟨⟨Z754,(R Z6066 u70 70),Z754,Z754⟩,⟨Z1506,(R (R Z7001 u70 70) u104 104),Z1506,Z1506⟩,⟨(R u56 Z2815 56),(R (R Z7851 u52 52) u116 116),(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3760⟩⟩,⟨⟨⟨Z187,(R Z4803 u8 8),Z187,Z187⟩,⟨Z936,(R (R (R Z6518 u52 52) u94 94) u116 116),Z936,Z936⟩,⟨Z1819,(R Z7270 u104 104),Z1819,Z1819⟩,(R u121 Z3144 121)⟩,⟨⟨Z504,Z5093,Z504,Z504⟩,⟨(R u85 Z1177 85),(R (R Z6744 u52 52) u116 116),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2261 108),(R Z7463 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3340⟩,⟨⟨Z671,Z5401,Z671,Z671⟩,⟨(R u27 Z1376 27),(R (R (R Z6897 u52 52) u70 70) u116 116),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R Z2461 u44 44),(R (R Z7721 u94 94) u110 110),(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3589⟩,⟨⟨Z774,Z6178,Z774,Z774⟩,⟨Z1524,(R Z7045 u104 104),Z1524,Z1524⟩,(R u56 (R (R Z2881 u52 52) u54 54) 56),Z3828⟩⟩⟩,⟨⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨Z815,(R (R Z6278 u52 52) u116 116),Z815,Z815⟩,⟨Z1606,(R Z7126 u94 94),Z1606,Z1606⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z347 u69 69),(R Z4863 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1001,Z6594,Z1001,Z1001⟩,⟨(R u56 Z2028 56),(R (R Z7347 u94 94) u110 110),(R u56 Z2028 56),(R u56 Z2028 56)⟩,Z3247⟩,⟨⟨(R u91 Z558 91),Z5131,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u56 Z1210 56),(R Z6787 u110 110),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2333,(R Z7526 u98 98),Z2333,Z2333⟩,Z3403⟩,⟨⟨Z691,Z5736,Z691,Z691⟩,⟨(R u27 Z1399 27),(R (R Z6935 u70 70) u94 94),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2567 u52 52) u54 54),(R (R (R Z7764 u52 52) u98 98) u116 116),(R (R Z2567 u52 52) u54 54),(R (R Z2567 u52 52) u54 54)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4754 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u65 Z866 65),(R Z6358 u94 94),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1651,(R Z7182 u110 110),Z1651,Z1651⟩,(R u121 Z2978 121)⟩,⟨⟨(R u1 Z411 1),Z4942,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1040 u116 116),(R Z6666 u110 110),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z2143 u44 44),(R (R Z7394 u52 52) u116 116),(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u56 Z3272 56)⟩,⟨⟨Z596,Z5159,Z596,Z596⟩,⟨Z1254,(R Z6830 u94 94),Z1254,Z1254⟩,⟨Z2401,(R (R Z7633 u94 94) u98 98),Z2401,Z2401⟩,Z3463⟩,⟨⟨Z737,Z5996,Z737,Z737⟩,⟨Z1450,(R Z6977 u70 70),Z1450,Z1450⟩,⟨(R u37 Z2714 37),(R (R Z7806 u104 104) u110 110),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4783 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z922,Z6475,Z922,Z922⟩,⟨Z1786,(R (R Z7242 u94 94) u110 110),Z1786,Z1786⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z481,Z5075,Z481,Z481⟩,⟨(R u118 (R u85 Z1128 85) 118),(R Z6722 u70 70),(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z2222,(R (R Z7438 u94 94) u110 110),Z2222,Z2222⟩,Z3309⟩,⟨⟨Z639,Z5198,Z639,Z639⟩,⟨Z1353,(R Z6869 u110 110),Z1353,Z1353⟩,⟨Z2437,(R Z7676 u110 110),Z2437,Z2437⟩,Z3545⟩,⟨⟨Z759,(R (R (R Z6085 u52 52) u70 70) u116 116),Z759,Z759⟩,⟨Z1510,(R (R (R (R Z7012 u52 52) u70 70) u104 104) u116 116),Z1510,Z1510⟩,Z2821,Z3778⟩⟩,⟨⟨⟨Z191,(R Z4816 u8 8),Z191,Z191⟩,⟨(R u27 Z954 27),(R (R Z6540 u98 98) u104 104),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z7282 u110 110),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,Z3174⟩,⟨⟨Z509,Z5104,Z509,Z509⟩,⟨Z1183,Z6755,Z1183,Z1183⟩,⟨(R u108 Z2265 108),(R (R Z7479 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3352⟩,⟨⟨Z675,Z5443,Z675,Z675⟩,⟨(R u91 Z1380 91),(R Z6905 u70 70),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2480 108),(R (R Z7733 u98 98) u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3602⟩,⟨⟨Z778,Z6198,Z778,Z778⟩,⟨(R u27 Z1558 27),Z7070,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u57 Z2918 57),Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26167 ok26167)
